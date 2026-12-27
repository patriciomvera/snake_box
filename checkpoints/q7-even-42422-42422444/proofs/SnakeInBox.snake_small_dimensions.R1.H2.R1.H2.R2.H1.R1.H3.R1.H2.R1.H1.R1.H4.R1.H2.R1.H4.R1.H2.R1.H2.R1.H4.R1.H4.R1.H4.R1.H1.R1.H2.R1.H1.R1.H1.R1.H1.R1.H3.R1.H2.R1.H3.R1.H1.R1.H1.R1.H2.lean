import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s27502 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008911878976176192) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 918828889097732140) (lf 1351717) (lf 1351717)) (node (lf 936861435992506508) (lf 1117009263874359380) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260681) (lf 7010456379322219577356) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 6346436651858344083484) (lf 1269899) (lf 1269899)) (node (lf 11476942986) (lf 954862083760619572) (lf 11476942986) (lf 11476942986)) (node (lf 52232775721031) (lf 1103463281961631756) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375425) (lf 8781541973183208931348) (lf 3375425) (lf 3375425))) (node (node (lf 46731190509587) (lf 10469687324) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 8486511180285328752694) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 127556503167044) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 1071984264998666266) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 8265096200508301541416) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 116561118134336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974947) (lf 8191093033839028895752) (lf 974947) (lf 974947)) (node (lf 11543863340) (lf 1044949474168406058) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1597575) (lf 1035944471588290644) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 11543543852) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027448519) (lf 131948912394326) (lf 14027448519) (lf 14027448519)) (node (lf 3162391) (lf 6272640659568023879692) (lf 3162391) (lf 3162391))) (node (node (lf 7527046280383705464964) (lf 774704904525938716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1035926877187637300) (lf 7449468971) (lf 7449468971)) (node (lf 8120901717) (lf 855766400827375638) (lf 8120901717) (lf 8120901717)) (node (lf 3342667) (lf 7305649325995941199894) (lf 3342667) (lf 3342667))) (node (node (lf 14295670933) (lf 7084324435803647606824) (lf 14295670933) (lf 14295670933)) (node (lf 8120606761) (lf 954868679756480570) (lf 8120606761) (lf 8120606761)) (node (lf 9076870068535266394278) (lf 127557845344344) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 85771235573788) (lf 1044953871543894048) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 6375596055) (lf 8855473075661373751336) (lf 6375596055) (lf 6375596055)) (node (lf 116561924366468) (lf 12885721152) (lf 116561924366468) (lf 116561924366468)) (node (lf 2023603) (lf 7969849198544423469064) (lf 2023603) (lf 2023603)) (node (lf 98965107015732) (lf 8781587032269226901566) (lf 98965107015732) (lf 98965107015732)))) (node (node (node (lf 4630683653) (lf 136348770959446) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 8855256909476329340980) (lf 127005875314855) (lf 127005875314855)) (node (lf 101553901350691461298487312) (lf 126450951569508) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195173) (lf 7010438369321756573716) (lf 3195173) (lf 3195173))) (node (node (lf 927828394321723526) (lf 819740897981153308) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 131954281644176) (lf 100062269489206) (lf 131954281644176) (lf 131954281644176)) (node (lf 53332690001951) (lf 134705744969760) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408225) (lf 7969876227838769135638) (lf 3408225) (lf 3408225))) (node (node (lf 10805764245) (lf 819747495050919976) (lf 10805764245) (lf 10805764245)) (node (lf 4362575917) (lf 1117009263874179130) (lf 4362575917) (lf 4362575917)) (node (lf 13355992209000575549482) (lf 1044912088490803208) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 92368305340456) (lf 7969930278730879074340) (lf 92368305340456) (lf 92368305340456))) (node (node (lf 10625756950164884652048) (lf 9150395803058917769260) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973352517) (lf 112156897624140) (lf 5973352517) (lf 5973352517)) (node (lf 8121147447) (lf 8191291192222633558024) (lf 8121147447) (lf 8121147447)) (node (lf 1008906381149601846) (lf 1071984267817238596) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 581639) (lf 1106020) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 8265006135112823734324) (lf 15637749927) (lf 15637749927)) (node (lf 1728707) (lf 134704670924888) (lf 1728707) (lf 1728707)) (node (lf 3473717) (lf 1044925283435839508) (lf 3473717) (lf 3473717))) (node (node (lf 14027071633) (lf 7527136358968959959068) (lf 14027071633) (lf 14027071633)) (node (lf 4094074901) (lf 8486421108292781178934) (lf 4094074901) (lf 4094074901)) (node (lf 123709958062240) (lf 855777395541000234) (lf 123709958062240) (lf 123709958062240)) (node (lf 3441003) (lf 6051252716781923729434) (lf 3441003) (lf 3441003))) (node (node (lf 1269787) (lf 7527136365566029725736) (lf 1269787) (lf 1269787)) (node (lf 4362592289) (lf 16107044922) (lf 4362592289) (lf 4362592289)) (node (lf 202317723713616) (lf 5903651732698609958920) (lf 202317723713616) (lf 202317723713616)) (node (lf 11275395112) (lf 7674737338654227218470) (lf 11275395112) (lf 11275395112))) (node (node (lf 15101075617) (lf 1080958476085575724) (lf 15101075617) (lf 15101075617)) (node (lf 1679437) (lf 116555346788436) (lf 1679437) (lf 1679437)) (node (lf 1007723) (lf 7453151215494289850380) (lf 1007723) (lf 1007723)) (node (lf 123154362794042) (lf 1071984269159415896) (lf 123154362794042) (lf 123154362794042))))) (node (node (node (node (lf 548875) (lf 1116998270033264704) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 954857685714108460) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 3244301) (lf 6272613637970259607564) (lf 3244301) (lf 3244301))) (node (node (lf 42334217805837) (lf 7084306414808068325404) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351112876580225060) (lf 116560312827956) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 103367511432038939215151174) (lf 1103489670241091596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 1071984264596013076) (lf 3547567) (lf 3547567))) (node (node (lf 10182981046450943836164) (lf 85769021325340) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 100062672486454) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 131407277777123) (lf 972886379015635014) (lf 131407277777123) (lf 131407277777123)) (node (lf 3219847) (lf 6272640670563140157472) (lf 3219847) (lf 3219847))) (node (node (lf 87971467575436) (lf 116559507521576) (lf 87971467575436) (lf 87971467575436)) (node (lf 5704884293) (lf 105560230510656) (lf 5704884293) (lf 5704884293)) (node (lf 1007699) (lf 7231871349203642138632) (lf 1007699) (lf 1007699)) (node (lf 98965375107124) (lf 7674728344649111994430) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 1335443) (lf 1117009264881107028) (lf 1335443) (lf 1335443)) (node (lf 810740302977712260) (lf 1080958476085968940) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14966972619) (lf 16643981398) (lf 14966972619) (lf 14966972619)) (node (lf 3326231) (lf 1044926382410612748) (lf 3326231) (lf 3326231))) (node (node (lf 385041) (lf 6715425576528734748700) (lf 385041) (lf 385041)) (node (lf 12953428137) (lf 8855473082258443518004) (lf 12953428137) (lf 12953428137)) (node (lf 16711885013) (lf 134705744887830) (lf 16711885013) (lf 16711885013)) (node (lf 3342673) (lf 7231871356900223533078) (lf 3342673) (lf 3342673))) (node (node (lf 117110136283269) (lf 6715425583125804515368) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405189058061565992) (lf 1035933474257109050) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 9076870067985174806694) (lf 134706148212846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85770967367708) (lf 7674593222366639472676) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 12819112095) (lf 11275157544) (lf 12819112095) (lf 12819112095)) (node (lf 127007486173379) (lf 1080969471202246720) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108019663920054450) (lf 7674728314962298044424) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 1116991672963498036) (lf 1071984267414585406) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 11074084997) (lf 123154631262304) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 918833285130829876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123709085556881) (lf 136347495776356) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211559) (lf 1044917586854330388) (lf 3211559) (lf 3211559))) (node (node (lf 5435957261) (lf 819740899860201500) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 7822284278442500816950) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 1103490771363348516) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 7674737329858134196246) (lf 3514795) (lf 3514795))) (node (node (lf 14563942551) (lf 819747496929968168) (lf 14563942551) (lf 14563942551)) (node (lf 4094009373) (lf 136347495612474) (lf 4094009373) (lf 4094009373)) (node (lf 15906480301) (lf 7305577260705321746440) (lf 15906480301) (lf 15906480301)) (node (lf 92368305569832) (lf 1044928583178731558) (lf 92368305569832) (lf 92368305569832))) (node (node (lf 10625756967207516209168) (lf 819749695953223724) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1477229061658427460) (lf 1035940071327170636) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16712130791) (lf 8781623031379431981064) (lf 16712130791) (lf 16712130791)) (node (lf 1035927979182309430) (lf 1044949476047454278) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 1630343) (lf 1080990363735162982) (lf 1630343) (lf 1630343)) (node (lf 128104447385737) (lf 8855301945472603127860) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734814781461) (lf 1103472077786349576) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227961) (lf 7010528441314304147476) (lf 3227961) (lf 3227961))) (node (node (lf 1812111379) (lf 864776897073512476) (lf 1812111379) (lf 1812111379)) (node (lf 134152566751396) (lf 8265096208204882935862) (lf 134152566751396) (lf 134152566751396)) (node (lf 6913040483) (lf 1103500667370799146) (lf 6913040483) (lf 6913040483)) (node (lf 3408241) (lf 7969714100451206758426) (lf 3408241) (lf 3408241))) (node (node (lf 10537361555) (lf 864783494143279144) (lf 10537361555) (lf 10537361555)) (node (lf 12953567392) (lf 918839883811356736) (lf 12953567392) (lf 12953567392)) (node (lf 24696987728) (lf 7969687068957837836296) (lf 24696987728) (lf 24696987728)) (node (lf 94567328596012) (lf 1044946175365038118) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 2885984291) (lf 7822284272944942678060) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 1008922871877861460) (lf 44535388872717) (lf 44535388872717)) (node (lf 1999084) (lf 1044916486805815308) (lf 1999084) (lf 1999084)) (lf 9329000506)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918476045942860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1116987273641639980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7449747535) (lf 1117015860944044118) (lf 7449747535) (lf 7449747535)) (node (lf 3211535) (lf 7674566187574735667212) (lf 3211535) (lf 3211535))) (node (node (lf 95118293082253) (lf 756690506419077148) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218155) (lf 1080962874132316212) (lf 15906218155) (lf 15906218155)) (node (lf 53332287348821) (lf 134705744805900) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260743) (lf 1044919786011836438) (lf 3260743) (lf 3260743))) (node (node (lf 14295408787) (lf 1035913683316555804) (lf 14295408787) (lf 14295408787)) (node (lf 4362526773) (lf 1035927976967716918) (lf 4362526773) (lf 4362526773)) (node (lf 131407277777063) (lf 127556637384774) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441021) (lf 7969741125347505913888) (lf 3441021) (lf 3441021))) (node (node (lf 2214846491) (lf 1116985074618384424) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1008911876358930496) (lf 55531042086981) (lf 55531042086981)) (node (lf 679987) (lf 8191102041038283653128) (lf 679987) (lf 679987)) (node (lf 864790093830291508) (lf 7674737351848366751806) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 872488965) (lf 123154362794070) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 136350985551916) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040845519) (lf 15033204832) (lf 16040845519) (lf 16040845519)) (node (lf 3391773) (lf 7969849200743446724620) (lf 3391773) (lf 3391773))) (node (node (lf 1187975) (lf 7822230220953321111580) (lf 1187975) (lf 1187975)) (node (lf 16174817453) (lf 12080463924) (lf 16174817453) (lf 16174817453)) (node (lf 14966939803) (lf 1103472079396962336) (lf 14966939803) (lf 14966939803)) (node (lf 3473749) (lf 7305766419586253045782) (lf 3473749) (lf 3473749))) (node (node (lf 10256777031044682629126) (lf 810740297675210792) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 94905178124558541550665770) (lf 12885426234) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136905372803241) (lf 5903588682303826657288) (lf 136905372803241) (lf 136905372803241)) (node (lf 1116978478823964700) (lf 7969849213937586257956) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 14966579355) (lf 6715425585324827770924) (lf 14966579355) (lf 14966579355)) (node (lf 126457663250566) (lf 131954281152576) (lf 126457663250566) (lf 126457663250566)) (node (lf 958549) (lf 8781532959386884407304) (lf 958549) (lf 958549)) (node (lf 12080734260) (lf 8781541999571487998020) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 13221601413) (lf 1080987064931844192) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 98962757861428) (lf 2751782949) (lf 2751782949)) (node (lf 1080978823360118928) (lf 1080990361923174502) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3326247) (lf 7010456383720266088468) (lf 3326247) (lf 3326247))) (node (node (lf 9731940489) (lf 864776894657544220) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 8486367065097252634678) (lf 12148170915) (lf 12148170915)) (node (lf 1585320401457315920) (lf 127554355683364) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457381) (lf 7969930271034297679894) (lf 3457381) (lf 3457381))) (node (node (lf 14563844233) (lf 9150404808059149271080) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893667069982) (lf 1117015860944044090) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13503521126143398363182) (lf 6051207670890045292552) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1035920282600914984) (lf 7969849215037097885734) (lf 1035920282600914984) (lf 1035920282600914984))) (node (node (lf 15100813471) (lf 8855256905078282829868) (lf 15100813471) (lf 15100813471)) (node (lf 12175202411205714526218) (lf 13691027532) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929)) (node (lf 1116992772475125814) (lf 1044957172628963398) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 11342520453) (lf 131950724382826) (lf 11342520453) (lf 11342520453)) (node (lf 58826892337187) (lf 918833285802065972) (lf 58826892337187) (lf 58826892337187)) (node (lf 12544308434414017740820) (lf 1103489669972656136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3440955) (lf 8781505944386189901844) (lf 3440955) (lf 3440955))) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 7181492323) (lf 1103500668712976446) (lf 7181492323) (lf 7181492323)) (node (lf 3506545) (lf 7969741122048971030554) (lf 3506545) (lf 3506545))) (node (node (lf 18143888236557) (lf 105564391079976) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 112163071557696) (lf 5033746499) (lf 5033746499)) (node (lf 16175194321) (lf 7674566185375712411656) (lf 16175194321) (lf 16175194321)) (node (lf 94567060389932) (lf 1044953871946547238) (lf 94567060389932) (lf 94567060389932))) (node (node (lf 12013838499) (lf 8486367059599694495788) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 1080980466318475348) (lf 114912724082829) (lf 114912724082829)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163)) (lf 1105978)))) (node (node (node (node (lf 1335429) (lf 1008922873824018516) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 9150593961442522431532) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989319) (lf 136347495727190) (lf 6375989319) (lf 6375989319)) (node (lf 3326223) (lf 7231862344203410636812) (lf 3326223) (lf 3326223))) (node (node (lf 112711552835717) (lf 774704901707366428) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 8486511179185817124916) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 1103469879702585366) (lf 66526963769431) (lf 66526963769431)) (node (lf 3424585) (lf 7231844335302459260950) (lf 3424585) (lf 3424585))) (node (node (lf 12147990677) (lf 131951865233436) (lf 12147990677) (lf 12147990677)) (node (lf 8120705079) (lf 12214681654) (lf 8120705079) (lf 8120705079)) (node (lf 135805726941383) (lf 134705745363024) (lf 135805726941383) (lf 135805726941383)) (node (lf 3383707) (lf 7969849211738563002400) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 9150593959243499175976) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 9150593972437638709312) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007251) (lf 1044928581165465608) (lf 2007251) (lf 2007251)) (node (lf 98965106901044) (lf 8781541996272953114686) (lf 98965106901044) (lf 98965106901044)))) (node (node (node (lf 1409392645) (lf 9329000534) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 819754093999734836) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7583965261) (lf 1117015860944126048) (lf 7583965261) (lf 7583965261)) (node (lf 3211553) (lf 1044949472155140108) (lf 3211553) (lf 3211553))) (node (node (lf 1695883) (lf 8486313007608072929308) (lf 1695883) (lf 1695883)) (node (lf 16174817425) (lf 864791188308705334) (lf 16174817425) (lf 16174817425)) (node (lf 14094516378) (lf 1103496268653133856) (lf 14094516378) (lf 14094516378)) (node (lf 3408215) (lf 8781505945485701529622) (lf 3408215) (lf 3408215))) (node (node (lf 12282159251) (lf 810740299017388072) (lf 12282159251) (lf 12282159251)) (node (lf 4094124085) (lf 116554004594746) (lf 4094124085) (lf 4094124085)) (node (lf 136355080093864) (lf 7305541231908302716936) (lf 136355080093864) (lf 136355080093864)) (node (lf 810740300963545128) (lf 8191237164420267802660) (lf 810740300963545128) (lf 810740300963545128))) (node (node (lf 1318945) (lf 810742496698466348) (lf 1318945) (lf 1318945)) (node (lf 4765294601) (lf 954875278302806092) (lf 4765294601) (lf 4765294601)) (node (lf 2007221) (lf 1044943974328483848) (lf 2007221) (lf 2007221)) (node (lf 918834388870463542) (lf 1044949475913236548) (lf 918834388870463542) (lf 918834388870463542)))) (node (node (node (lf 7231862348606289805445) (lf 15033524320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333088032240467976) (lf 12080070708) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5839167571) (lf 136354877866086) (lf 5839167571) (lf 5839167571)) (node (lf 3457325) (lf 6272613642368306118676) (lf 3457325) (lf 3457325))) (node (node (lf 10805715081) (lf 85768618328092) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 7822338321638029361206) (lf 1482805) (lf 1482805)) (node (lf 123710025179297) (lf 1103490771497566246) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408231) (lf 1044953870872805398) (lf 3408231) (lf 3408231))) (node (node (lf 118757994446996) (lf 92365688094760) (lf 118757994446996) (lf 118757994446996)) (node (lf 12886466718) (lf 15435874362) (lf 12886466718) (lf 12886466718)) (node (lf 16108085454) (lf 7305586267904576503816) (lf 16108085454) (lf 16108085454)) (node (lf 1116985074618007559) (lf 7305793449980110340134) (lf 1116985074618007559) (lf 1116985074618007559))) (node (node (lf 106113677893777) (lf 954857684640153644) (lf 106113677893777) (lf 106113677893777)) (node (lf 13893214411) (lf 9150666036628746534988) (lf 13893214411) (lf 13893214411)) (node (lf 136905708437736) (lf 6272559594774731063308) (lf 136905708437736) (lf 136905708437736)) (node (lf 112159514787898) (lf 1071984268219891786) (lf 112159514787898) (lf 112159514787898)))) (node (node (node (lf 221195) (lf 16107233392) (lf 221195) (lf 221195)) (node (lf 94569476931722) (lf 9150503893848021368884) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098997070630109332) (lf 1103500665089097736) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244351) (lf 8191237155624174780436) (lf 3244351) (lf 3244351))) (node (node (lf 12013756563) (lf 9150539909450900865052) (lf 12013756563) (lf 12013756563)) (node (lf 7986405415) (lf 1080963973643943990) (lf 7986405415) (lf 7986405415)) (node (lf 1603345245797105732) (lf 936856482887630916) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3252619) (lf 8191210137324945391642) (lf 3252619) (lf 3252619))) (node (node (lf 10478020867438799962132) (lf 918826689671823400) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15235326147) (lf 8486457142587358347328) (lf 15235326147) (lf 15235326147)) (node (lf 16175145169) (lf 7305649318299359805448) (lf 16175145169) (lf 16175145169)) (node (lf 1080958477629521964) (lf 7969849217236121141290) (lf 1080958477629521964) (lf 1080958477629521964))) (node (node (lf 15235080355) (lf 105564659515436) (lf 15235080355) (lf 15235080355)) (node (lf 114912724033677) (lf 8855473099850629562452) (lf 114912724033677) (lf 114912724033677)) (node (lf 3383707) (lf 1044917586317459468) (lf 3383707) (lf 3383707)) (lf 954868683447631936))))) (node (node (node (node (node (lf 286725) (lf 105562176782400) (lf 286725) (lf 286725)) (node (lf 55528357404707) (lf 9150503889449974857772) (lf 55528357404707) (lf 55528357404707)) (node (lf 1062963875027697804) (lf 14227947604) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3293449) (lf 7969687071156861091852) (lf 3293449) (lf 3293449))) (node (node (lf 1400971) (lf 6641584557038233780252) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 8486457135990288580660) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 666609718919331852) (lf 52232775720983) (lf 52232775720983)) (node (lf 3408193) (lf 1044949472692011028) (lf 3408193) (lf 3408193))) (node (node (lf 46732801122323) (lf 9150593952646429409308) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 9150593966940080570422) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029808136231) (lf 1103512763743715396) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473785) (lf 6125057710773940551712) (lf 3473785) (lf 3473785))) (node (node (lf 88521223348365) (lf 954855486690852904) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1008911876090413120) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 1044925282630533128) (lf 974931) (lf 974931)) (node (lf 819754097288069172) (lf 1044953872214982698) (lf 819754097288069172) (lf 819754097288069172)))) (node (node (node (lf 1204363) (lf 1035944471856726100) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 8855473077860397006892) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966989007) (lf 136347495776342) (lf 14966989007) (lf 14966989007)) (node (lf 3227927) (lf 7010510422517748121612) (lf 3227927) (lf 3227927))) (node (node (lf 7527046286980976582794) (lf 8486276978811053899804) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 1080962874132430900) (lf 4228243495) (lf 4228243495)) (node (lf 8120967257) (lf 882787998591647766) (lf 8120967257) (lf 8120967257)) (node (lf 3457357) (lf 7674584207470803320854) (lf 3457357) (lf 3457357))) (node (node (lf 99516339626117) (lf 774711500656181288) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705065) (lf 105558888153146) (lf 8120705065) (lf 8120705065)) (node (lf 8781695141208057757862) (lf 1103512765085892696) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 918820095219302428) (lf 1071984265401319456) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 6375858207) (lf 126455112319016) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1035933474525855808) (lf 1630279) (lf 1630279)) (node (lf 1859795) (lf 1044939576281907208) (lf 1859795) (lf 1859795)) (node (lf 1035926879402246196) (lf 8191327250706466537534) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 4630814725) (lf 1106006) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 9150404814656219037748) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085573325) (lf 1117019159478976612) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260709) (lf 7231799298206673846292) (lf 3260709) (lf 3260709))) (node (node (lf 1187857) (lf 7084369465202851627036) (lf 1187857) (lf 1187857)) (node (lf 131954281611408) (lf 100062672142390) (lf 131954281611408) (lf 131954281611408)) (node (lf 15101321423) (lf 1103473179177041956) (lf 15101321423) (lf 15101321423)) (node (lf 3440993) (lf 8191237156723686408214) (lf 3440993) (lf 3440993))) (node (node (lf 10134659209) (lf 7084369471799921393704) (lf 10134659209) (lf 10134659209)) (node (lf 4362575901) (lf 14227767354) (lf 4362575901) (lf 4362575901)) (node (lf 13355992207350703931434) (lf 5534689829625983565832) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 954855489039663144) (lf 1044949473765752868) (lf 954855489039663144) (lf 954855489039663144))) (node (node (lf 10625756967207516225564) (lf 98967589650476) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5436383241) (lf 1008918473428697164) (lf 5436383241) (lf 5436383241)) (node (lf 7986798679) (lf 1044949471886704648) (lf 7986798679) (lf 7986798679)) (node (lf 100064618643510) (lf 1044946177512521798) (lf 100064618643510) (lf 100064618643510)))) (node (node (node (lf 1122439) (lf 1138788) (lf 1122439) (lf 1122439)) (node (lf 128104447402121) (lf 864790091213045812) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728659) (lf 1103458883646619656) (lf 1728659) (lf 1728659)) (node (lf 3522869) (lf 7010510426915794632724) (lf 3522869) (lf 3522869))) (node (node (lf 1712273) (lf 7822284264148849655836) (lf 1712273) (lf 1712273)) (node (lf 3557072917) (lf 9150503894947532996662) (lf 3557072917) (lf 3557072917)) (node (lf 123709957996704) (lf 1103489672254357546) (lf 123709957996704) (lf 123709957996704)) (node (lf 3285391) (lf 6125039693076896153626) (lf 3285391) (lf 3285391))) (node (node (lf 10404098780955983101962) (lf 7822284270745919422504) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362575905) (lf 16643981370) (lf 4362575905) (lf 4362575905)) (node (lf 24696987758) (lf 6051225685288554807304) (lf 24696987758) (lf 24696987758)) (node (lf 11274616843) (lf 7969885243834116915238) (lf 11274616843) (lf 11274616843))) (node (node (lf 8265006124671624773776) (lf 1116987273641410604) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535388921925) (lf 1117009263874195540) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007675) (lf 7674512144379207122956) (lf 1007675) (lf 1007675)) (node (lf 123154631229498) (lf 1071984269562069086) (lf 123154631229498) (lf 123154631229498))))) (node (node (node (node (lf 286739) (lf 12886007872) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 9150539918246993887276) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 123152013983830) (lf 5436465227) (lf 5436465227)) (node (lf 3260685) (lf 7010483400919983849484) (lf 3260685) (lf 3260685))) (node (node (lf 80999653353768227677749252) (lf 756690505076899868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351112876580175884) (lf 1008905279020646452) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 103367511432038939215151126) (lf 1103490769752735756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162439) (lf 6125012669280108625942) (lf 3162439) (lf 3162439))) (node (node (lf 10182981059645553156100) (lf 1080949679992897564) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1107989974220161174) (lf 1080963973644058678) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 128108608643239) (lf 1103500669249847366) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375485) (lf 7010510433512864399392) (lf 3375485) (lf 3375485))) (node (node (lf 86321998758028) (lf 1008898681950879784) (lf 86321998758028) (lf 86321998758028)) (node (lf 6778626117) (lf 1080969471202082880) (lf 6778626117) (lf 6778626117)) (node (lf 1007667) (lf 7305658325498614562824) (lf 1007667) (lf 1007667)) (node (lf 864790088797028359) (lf 7969876249829001691198) (lf 864790088797028359) (lf 864790088797028359)))) (node (node (node (lf 1597587) (lf 1117009265149542484) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 1116987273641803820) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16040714443) (lf 123152416669792) (lf 16040714443) (lf 16040714443)) (node (lf 3162395) (lf 7231889365801174908940) (lf 3162395) (lf 3162395))) (node (node (lf 385055) (lf 810733698726395932) (lf 385055) (lf 385055)) (node (lf 11611218065) (lf 9150620987438333214772) (lf 11611218065) (lf 11611218065)) (node (lf 16711950553) (lf 1103469879971020826) (lf 16711950553) (lf 16711950553)) (node (lf 3375445) (lf 7969741119849947774998) (lf 3375445) (lf 3375445))) (node (node (lf 7822230220957683957892) (lf 7084360464600666636328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405189058732671016) (lf 105560230330426) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 136905372803303) (lf 5460866824533992112136) (lf 136905372803303) (lf 136905372803303)) (node (lf 1080949681536499740) (lf 7969741127546529169444) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 14966595743) (lf 9150666016837537234984) (lf 14966595743) (lf 14966595743)) (node (lf 113263053914246) (lf 1116998268758081600) (lf 113263053914246) (lf 113263053914246)) (node (lf 2007157) (lf 7969876220142187741192) (lf 2007157) (lf 2007157)) (node (lf 12080021511) (lf 7674737355146901635140) (lf 12080021511) (lf 12080021511)))) (node (node (node (lf 13221568645) (lf 1035951068658057312) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981128999046) (lf 954862082686664756) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132506252353681) (lf 868452) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227943) (lf 6051225691885624573972) (lf 3227943) (lf 3227943))) (node (node (lf 2214731785) (lf 819740900799725596) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 864791189785149494) (lf 3959873587) (lf 3959873587)) (node (lf 53332690018385) (lf 1103496268921569316) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375461) (lf 7969885235038023893014) (lf 3375461) (lf 3375461))) (node (node (lf 14563860617) (lf 8264961092519480180776) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 704570) (lf 1564735) (lf 1564735)) (node (lf 131957301805228) (lf 8191020976244990836744) (lf 131957301805228) (lf 131957301805228)) (node (lf 1008898684568207400) (lf 8781415882289246978086) (lf 1008898684568207400) (lf 1008898684568207400))) (node (node (lf 10805829789) (lf 8264961094718503436332) (lf 10805829789) (lf 10805829789)) (node (lf 1477229060987322376) (lf 112157300392012) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16712130743) (lf 1044957168468213768) (lf 16712130743) (lf 16712130743)) (node (lf 100064887128118) (lf 8191327255104513048646) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 1122313) (lf 1117019160754192486) (lf 1122313) (lf 1122313)) (node (lf 15637749897) (lf 9150449850652492824628) (lf 15637749897) (lf 15637749897)) (node (lf 12544308436063486623812) (lf 1103473177297993736) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3277113) (lf 7231979442191768993812) (lf 3277113) (lf 3277113))) (node (node (lf 1812127763) (lf 8486367050803601473564) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751380) (lf 954863183272247350) (lf 134152566751380) (lf 134152566751380)) (node (lf 7181475939) (lf 134705745051690) (lf 7181475939) (lf 7181475939)) (node (lf 3441009) (lf 6125057707475405668378) (lf 3441009) (lf 3441009))) (node (node (lf 711654513434574986) (lf 8486367057400671240232) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 8486421113790339317824) (lf 1597507) (lf 1597507)) (node (lf 16175194349) (lf 8781343808202534502408) (lf 16175194349) (lf 16175194349)) (node (lf 918828891312324652) (lf 7969930279830390702118) (lf 918828891312324652) (lf 918828891312324652))) (node (node (lf 2886000675) (lf 864785692227010604) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920055308) (lf 9150593983432754987092) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3195139) (lf 8781316788803793485836) (lf 3195139) (lf 3195139)) (lf 131950724382778)))) (node (node (node (node (lf 1106053) (lf 1080976069815566412) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608580) (lf 11543429164) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5302214727) (lf 15033172054) (lf 5302214727) (lf 5302214727)) (node (lf 3244303) (lf 7969714092754625363980) (lf 3244303) (lf 3244303))) (node (node (lf 112710479126669) (lf 9150341751067296202780) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185293) (lf 1116991671688151092) (lf 11611185293) (lf 11611185293)) (node (lf 5973401685) (lf 1103490770289606676) (lf 5973401685) (lf 5973401685)) (node (lf 3293511) (lf 6125039690877872898070) (lf 3293511) (lf 3293511))) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421737) (lf 9150620988537844842550) (lf 3691421737) (lf 3691421737)) (node (lf 135805324288167) (lf 1103512763877933126) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473789) (lf 1044926383752790048) (lf 3473789) (lf 3473789))) (node (node (lf 2214846487) (lf 11274993704) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 8486511185782886891584) (lf 117111747289283) (lf 117111747289283)) (node (lf 111830139851395718072385586) (lf 1044926382142177288) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 918833289358835764) (lf 7969885257028256448574) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 1409359877) (lf 123154631229526) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 7084369478396991160372) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 1035951066711900256) (lf 1712209) (lf 1712209)) (node (lf 3440925) (lf 8781505939988143390732) (lf 3440925) (lf 3440925))) (node (node (lf 1302673) (lf 810733700605444124) (lf 1302673) (lf 1302673)) (node (lf 12953395345) (lf 9150666023434607001652) (lf 12953395345) (lf 12953395345)) (node (lf 14899888330) (lf 1103473178908606496) (lf 14899888330) (lf 14899888330)) (node (lf 3490133) (lf 7969849206241004863510) (lf 3490133) (lf 3490133))) (node (node (lf 10256777044238822162438) (lf 8264952085320225423400) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124558541550665754) (lf 954875276826345530) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136355549880550) (lf 6051162634893771505672) (lf 136355549880550) (lf 136355549880550)) (node (lf 10470088732) (lf 7305793448880598712356) (lf 10470088732) (lf 10470088732))) (node (node (lf 12819095703) (lf 7084360466799689891884) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 136352327729216) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958517) (lf 7674737322161552801800) (lf 958517) (lf 958517)) (node (lf 100064618299446) (lf 1044946177378304068) (lf 100064618299446) (lf 100064618299446)))) (node (node (node (lf 11074183301) (lf 1117015861950873696) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 98963160514612) (lf 22542605918217) (lf 22542605918217)) (node (lf 1080987069898670224) (lf 1117019159479009382) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3408169) (lf 7969687075554907602964) (lf 3408169) (lf 3408169))) (node (node (lf 10805715085) (lf 954848888547131420) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 8855301946572114755638) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401457315872) (lf 1103486373450989606) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506533) (lf 8191291199919214952470) (lf 3506533) (lf 3506533))) (node (node (lf 14563942537) (lf 100066832859176) (lf 14563942537) (lf 14563942537)) (node (lf 11732412989545260630046) (lf 131948912345146) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 132507192058063) (lf 6124994647185017716744) (lf 132507192058063) (lf 132507192058063)) (node (lf 92368305733672) (lf 8191210143922015158310) (lf 92368305733672) (lf 92368305733672))) (node (node (lf 10805813393) (lf 9150404810258172526636) (lf 10805813393) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 1035940071595622476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147481) (lf 5903624713299868942348) (lf 8121147481) (lf 8121147481)) (node (lf 12214919222) (lf 1071984267951456326) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 11342585993) (lf 1138794) (lf 11342585993) (lf 11342585993)) (node (lf 58827831877675) (lf 918833286741590068) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308436063486509076) (lf 1103490769484300296) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3473723) (lf 7305793440084505690132) (lf 3473723) (lf 3473723))) (node (node (lf 10403111059) (lf 918820093004709916) (lf 10403111059) (lf 10403111059)) (node (lf 4228309031) (lf 1008906378532274230) (lf 4228309031) (lf 4228309031)) (node (lf 15504007363) (lf 134705745215550) (lf 15504007363) (lf 15504007363)) (node (lf 3359091) (lf 1044926383350136858) (lf 3359091) (lf 3359091))) (node (node (lf 15944730714125) (lf 7822338313941447966760) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 954868679890862144) (lf 13356277955) (lf 13356277955)) (node (lf 132507057856721) (lf 7969714090555602108424) (lf 132507057856721) (lf 132507057856721)) (node (lf 1008900883859898412) (lf 8781623047872106397734) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 15235063971) (lf 864785693569187884) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 1117009263874310228) (lf 112713566560397) (lf 112713566560397)) (node (lf 3416479) (lf 7231799293808627335180) (lf 3416479) (lf 3416479)) (lf 475147)))) (node (node (node (node (lf 1597573) (lf 1008922874092453972) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 123156845821996) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449731143) (lf 819286) (lf 7449731143) (lf 7449731143)) (node (lf 3195157) (lf 7305649320498383061004) (lf 3195157) (lf 3195157))) (node (node (lf 112711552966797) (lf 7084324429206577840156) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 8855446060660679245876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901719) (lf 1103472078725873686) (lf 8120901719) (lf 8120901719)) (node (lf 3457353) (lf 7305631311597431685142) (lf 3457353) (lf 3457353))) (node (node (lf 14295474325) (lf 136349911810076) (lf 14295474325) (lf 14295474325)) (node (lf 8120623145) (lf 9150666024534118629430) (lf 8120623145) (lf 8120623145)) (node (lf 131407143297191) (lf 127557308473424) (lf 131407143297191) (lf 131407143297191)) (node (lf 756690508365234204) (lf 7305793446681575456800) (lf 756690508365234204) (lf 756690508365234204))) (node (node (lf 4228112411) (lf 123156577386536) (lf 4228112411) (lf 4228112411)) (node (lf 112163408068740) (lf 123158187999296) (lf 112163408068740) (lf 112163408068740)) (node (lf 2007219) (lf 7231979435594699227144) (lf 2007219) (lf 2007219)) (node (lf 98965375336500) (lf 7969903271426765963326) (lf 98965375336500) (lf 98965375336500)))) (node (node (node (lf 2483134469) (lf 131950455947350) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8264961099116549947444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192781) (lf 15033253984) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244321) (lf 1044953870201716748) (lf 3244321) (lf 3244321))) (node (node (lf 1302663) (lf 810733701947621404) (lf 1302663) (lf 1302663)) (node (lf 105564660367504) (lf 918834384642457654) (lf 105564660367504) (lf 105564660367504)) (node (lf 122059885199514) (lf 936836691678330912) (lf 122059885199514) (lf 122059885199514)) (node (lf 3490135) (lf 7305793441184017317910) (lf 3490135) (lf 3490135))) (node (node (lf 12282224791) (lf 8855247895680004816936) (lf 12282224791) (lf 12282224791)) (node (lf 4094124077) (lf 116554944118842) (lf 4094124077) (lf 4094124077)) (node (lf 136355549880488) (lf 7674476113383164837896) (lf 136355549880488) (lf 136355549880488)) (node (lf 819747500218302504) (lf 1044942876695887908) (lf 819747500218302504) (lf 819747500218302504))) (node (node (lf 53328528777233) (lf 810742497637990444) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973352519) (lf 8855392030659290234956) (lf 5973352519) (lf 5973352519)) (node (lf 2023543) (lf 8781541966586139164680) (lf 2023543) (lf 2023543)) (node (lf 954863185621057590) (lf 8191327254005001420868) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 73735) (lf 126452897726564) (lf 73735) (lf 73735)) (node (lf 11342766245) (lf 7527136372163099492404) (lf 11342766245) (lf 11342766245)) (node (lf 1745107) (lf 16107044970) (lf 1745107) (lf 1745107)) (node (lf 3522861) (lf 7010483405318030360596) (lf 3522861) (lf 3522861))) (node (node (lf 1187977) (lf 85769020981276) (lf 1187977) (lf 1187977)) (node (lf 3557187621) (lf 918834385313693750) (lf 3557187621) (lf 3557187621)) (node (lf 123710025113761) (lf 1103496269055787046) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424615) (lf 8781623039076013375510) (lf 3424615) (lf 3424615))) (node (node (lf 118757323341960) (lf 92366090747944) (lf 118757323341960) (lf 118757323341960)) (node (lf 105565935550622) (lf 136347495776314) (lf 105565935550622) (lf 105565935550622)) (node (lf 131957436235982) (lf 7674521149379438624776) (lf 131957436235982) (lf 131957436235982)) (node (lf 1116985075625295912) (lf 7674728331454972461094) (lf 1116985075625295912) (lf 1116985075625295912))) (node (node (lf 123708011454621) (lf 94564711350316) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758980291) (lf 136353133035596) (lf 13758980291) (lf 13758980291)) (node (lf 136905708437720) (lf 7010429357724455305228) (lf 136905708437720) (lf 136905708437720)) (node (lf 116557292929082) (lf 1044953874765119568) (lf 116557292929082) (lf 116557292929082)))) (node (node (node (lf 352267) (lf 16107266160) (lf 352267) (lf 352267)) (node (lf 94569476931722) (lf 112162266251316) (lf 94569476931722) (lf 94569476931722)) (node (lf 9002984002601856041108) (lf 134705744773128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277119) (lf 1044942875622146068) (lf 3277119) (lf 3277119))) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1116992771199778870) (lf 34638307581975) (lf 34638307581975)) (node (lf 1603345245797105700) (lf 1103500669115629636) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3375481) (lf 1044942876024799258) (lf 3375481) (lf 3375481))) (node (node (lf 10478020867438799912972) (lf 9150503887250951602216) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13624729795) (lf 954868681233039424) (lf 13624729795) (lf 13624729795)) (node (lf 1085498367919587536) (lf 7453223270889304653832) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 1080958477897957420) (lf 8781505956480817807402) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 12013887651) (lf 7822338316140471222316) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 9150621005030519259220) (lf 130306155323533) (lf 130306155323533)) (node (lf 3178761) (lf 6051225687487578062860) (lf 3178761) (lf 3178761)) (lf 105562176667712))))) (node (node (node (node (node (lf 155659) (lf 1035933476472012864) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 112161729380396) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062962225558880396) (lf 9150666041026793046100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3178765) (lf 6051252709085342334988) (lf 3178765) (lf 3178765))) (node (node (lf 1663115) (lf 6715371533333206204444) (lf 1663115) (lf 1663115)) (node (lf 33538124898341) (lf 8855392017465150701620) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106488855) (lf 1103472078054785036) (lf 48934106488855) (lf 48934106488855)) (node (lf 3506497) (lf 1044953870738587668) (lf 3506497) (lf 3506497))) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 123157516910646) (lf 135802505322647) (lf 135802505322647)) (node (lf 13208400242012121219142) (lf 1103496271203270726) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506553) (lf 7674584212968361459744) (lf 3506553) (lf 3506553))) (node (node (lf 720662262378037388) (lf 954855487093506088) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6778560579) (lf 105559827857472) (lf 6778560579) (lf 6778560579)) (node (lf 974899) (lf 6272640657369000624136) (lf 974899) (lf 974899)) (node (lf 819754097556504628) (lf 1044957170749915178) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1335435) (lf 1080980467862077524) (lf 1335435) (lf 1335435)) (node (lf 810742502202319010) (lf 9150620983040286703660) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 16040730831) (lf 868438) (lf 16040730831) (lf 16040730831)) (node (lf 3277079) (lf 7231871351402665394188) (lf 3277079) (lf 3277079))) (node (node (lf 7527046286980775231620) (lf 774704904928591900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1116991671688265780) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 1103490770423824406) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490125) (lf 1044925283570057238) (lf 3490125) (lf 3490125))) (node (node (lf 117108525670533) (lf 9150359772062875484200) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405158271735988264) (lf 1008911876090232890) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 9076843046387410583718) (lf 134705745477726) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 954848891969896476) (lf 7231871364596804927524) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 10805829787) (lf 1080956277062713384) (lf 10805829787) (lf 10805829787)) (node (lf 6912925767) (lf 9150620994035402981440) (lf 6912925767) (lf 6912925767)) (node (lf 1859763) (lf 8781505937789120135176) (lf 1859763) (lf 1859763)) (node (lf 1080962875676033076) (lf 1044953873557159998) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 9463472261) (lf 1138774) (lf 9463472261) (lf 9463472261)) (node (lf 819747502366670982) (lf 100067638165556) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 132506252353743) (lf 15435874404) (lf 132506252353743) (lf 132506252353743)) (node (lf 3309861) (lf 7305586274501646270484) (lf 3309861) (lf 3309861))) (node (node (lf 1140957193) (lf 7527091322972686172188) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1116992771199549494) (lf 1466419) (lf 1466419)) (node (lf 15101321375) (lf 1103486373316771876) (lf 15101321375) (lf 15101321375)) (node (lf 3473761) (lf 1044942875756363798) (lf 3473761) (lf 3473761))) (node (node (lf 14563860629) (lf 7527091329569755938856) (lf 14563860629) (lf 14563860629)) (node (lf 4094074925) (lf 123151745466426) (lf 4094074925) (lf 4094074925)) (node (lf 16175177933) (lf 7010429355525432049672) (lf 16175177933) (lf 16175177933)) (node (lf 954855489308098600) (lf 1044953871812329508) (lf 954855489308098600) (lf 954855489308098600))) (node (node (lf 87046201075363972919820304) (lf 819749694074175532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973254153) (lf 9150593979034708475980) (lf 5973254153) (lf 5973254153)) (node (lf 7986798647) (lf 8191327221019652587528) (lf 7986798647) (lf 7986798647)) (node (lf 100064887078966) (lf 7969930297422576746566) (lf 100064887078966) (lf 100064887078966)))) (node (node (node (lf 1237127) (lf 126452897759334) (lf 1237127) (lf 1237127)) (node (lf 11342749833) (lf 8486367063997741006900) (lf 11342749833) (lf 11342749833)) (node (lf 1744981) (lf 666607519896076296) (lf 1744981) (lf 1744981)) (node (lf 3178809) (lf 7305658332095684329492) (lf 3178809) (lf 3178809))) (node (node (lf 1204243) (lf 864776896133988380) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 112162400469046) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1013431976446263456) (lf 1103490771766001706) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309935) (lf 6272613645666841002010) (lf 3309935) (lf 3309935))) (node (node (lf 10404224882845061103626) (lf 864783493203755048) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1441187619047702560) (lf 7822338327135587500096) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 202317723713616) (lf 6125012661583527231496) (lf 202317723713616) (lf 202317723713616)) (node (lf 11275427880) (lf 8191246172719034187814) (lf 11275427880) (lf 11275427880))) (node (node (lf 1335331) (lf 11543199788) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 14227783764) (lf 44535388921869) (lf 44535388921869)) (node (lf 208915397509180) (lf 7969660049559096819724) (lf 208915397509180) (lf 208915397509180)) (lf 9060515898)))) (node (node (node (node (lf 548883) (lf 12885426187) (lf 548883) (lf 548883)) (node (lf 55528357404677) (lf 116559775957036) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436465223) (lf 1035951066443415638) (lf 5436465223) (lf 5436465223)) (node (lf 3326221) (lf 7231844329804901122060) (lf 3326221) (lf 3326221))) (node (node (lf 81000833945388945089052676) (lf 8264898035527627112476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234469) (lf 98962758090804) (lf 11611234469) (lf 11611234469)) (node (lf 103367511405016791359471638) (lf 1103496267310956556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211591) (lf 7010456384819777716246) (lf 3211591) (lf 3211591))) (node (node (lf 10537312403) (lf 1116978477548732444) (lf 10537312403) (lf 10537312403)) (node (lf 1107986125593821334) (lf 1116992771199893558) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135805726957799) (lf 972886379418288198) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391869) (lf 7231871362397781671968) (lf 3391869) (lf 3391869))) (node (node (lf 87971467526284) (lf 92365688324136) (lf 87971467526284) (lf 87971467526284)) (node (lf 6778691653) (lf 1116998268757917760) (lf 6778691653) (lf 6778691653)) (node (lf 811091) (lf 7674593206973476683784) (lf 811091) (lf 811091)) (node (lf 864790093561856052) (lf 1044942878440718398) (lf 864790093561856052) (lf 864790093561856052)))) (node (node (node (lf 1597603) (lf 14228185172) (lf 1597603) (lf 1597603)) (node (lf 810742502202318980) (lf 11543593004) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14966972615) (lf 1080987063388242016) (lf 14966972615) (lf 14966972615)) (node (lf 3244315) (lf 7674611223571009454092) (lf 3244315) (lf 3244315))) (node (node (lf 81605370723245044590002182) (lf 7084360458003596869660) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174653609) (lf 126455917625396) (lf 16174653609) (lf 16174653609)) (node (lf 136354476007636) (lf 765696606900404250) (lf 136354476007636) (lf 136354476007636)) (node (lf 3391829) (lf 8191102048734865047574) (lf 3391829) (lf 3391829))) (node (node (lf 1237015) (lf 7527082322370501181480) (lf 1237015) (lf 1237015)) (node (lf 1405189058732654632) (lf 1080969471201902650) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 132506789404841) (lf 5534653800828964536328) (lf 132506789404841) (lf 132506789404841)) (node (lf 1080949681804935196) (lf 1044926384021225508) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 10671579287) (lf 131952670539816) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 12885770304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991349) (lf 8191237149027105013768) (lf 991349) (lf 991349)) (node (lf 12080701492) (lf 7969885260326791331908) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 10000375941) (lf 1035951068926492768) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 98961818337332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1080987069898670284) (lf 16107044964) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3260711) (lf 6125012668180596998164) (lf 3260711) (lf 3260711))) (node (node (lf 5435957257) (lf 9150404801462079504412) (lf 5435957257) (lf 5435957257)) (node (lf 3691405331) (lf 8265006136212335362102) (lf 3691405331) (lf 3691405331)) (node (lf 53332689952801) (lf 1103500666968145956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391845) (lf 8191246163922941165590) (lf 3391845) (lf 3391845))) (node (node (lf 10805747849) (lf 819747497869492264) (lf 10805747849) (lf 10805747849)) (node (lf 35738356244535) (lf 123152013983802) (lf 35738356244535) (lf 35738356244535)) (node (lf 1957999) (lf 5682272789415183171592) (lf 1957999) (lf 1957999)) (node (lf 92368037249064) (lf 7231979452087373643814) (lf 92368037249064) (lf 92368037249064))) (node (node (lf 106113677910173) (lf 819749696892747820) (lf 106113677910173) (lf 106113677910173)) (node (lf 1477229061658411016) (lf 1080976068271964236) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16577781943) (lf 1071984263790706696) (lf 16577781943) (lf 16577781943)) (node (lf 1080963975187660854) (lf 1044953874094030918) (lf 1080963975187660854) (lf 1080963975187660854)))) (node (node (node (lf 2751602697) (lf 15436144742) (lf 2751602697) (lf 2751602697)) (node (lf 1044928033423917192) (lf 105565196386356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12544308436063486623764) (lf 1103475376321282056) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3309881) (lf 7305766418486741418004) (lf 3309881) (lf 3309881))) (node (node (lf 5570256915) (lf 864776897476165660) (lf 5570256915) (lf 5570256915)) (node (lf 1098977826827436180) (lf 8486457137089800208438) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6778806339) (lf 1103490773108179006) (lf 6778806339) (lf 6778806339)) (node (lf 3457393) (lf 6272640667264605274138) (lf 3457393) (lf 3457393))) (node (node (lf 1286173) (lf 864783494545932328) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 918839884214009920) (lf 4765294659) (lf 4765294659)) (node (lf 132507192074449) (lf 6125039683181291503624) (lf 132507192074449) (lf 132507192074449)) (node (lf 954857688062918700) (lf 8191291208715307974694) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 11208532131) (lf 8265006130714777223212) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082885) (lf 123159530176596) (lf 114912724082885) (lf 114912724082885)) (node (lf 3260675) (lf 5903633720499123699724) (lf 3260675) (lf 3260675)) (lf 136348502523962)))) (node (node (node (node (lf 1138821) (lf 116557292945492) (lf 1138821) (lf 1138821)) (node (lf 95119098552483) (lf 8486511174787770613804) (lf 95119098552483) (lf 95119098552483)) (node (lf 6375989323) (lf 7114358870) (lf 6375989323) (lf 6375989323)) (node (lf 3260687) (lf 1044923083875680268) (lf 3260687) (lf 3260687))) (node (node (lf 95118293049477) (lf 92369446043676) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218149) (lf 12080300084) (lf 15906218149) (lf 15906218149)) (node (lf 66526426882133) (lf 1103496267847827476) (lf 66526426882133) (lf 66526426882133)) (node (lf 3342663) (lf 6272613643467817746454) (lf 3342663) (lf 3342663))) (node (node (lf 117110136283283) (lf 1116978477548781596) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623157) (lf 126456051843126) (lf 8120623157) (lf 8120623157)) (node (lf 128108608413863) (lf 134705745313866) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506557) (lf 8781397864592202580000) (lf 3506557) (lf 3506557))) (node (node (lf 4228128799) (lf 8486511172588747358248) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 1008911876761583680) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023669) (lf 7674611221371986198536) (lf 2023669) (lf 2023669)) (node (lf 954862086109429812) (lf 8191246185913173721150) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 2483101701) (lf 9060515926) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 7527091336166825705524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223439) (lf 9150621011627589025888) (lf 6510223439) (lf 6510223439)) (node (lf 3522845) (lf 7674728317161321299980) (lf 3522845) (lf 3522845))) (node (node (lf 1695889) (lf 8264952078723155656732) (lf 1695889) (lf 1695889)) (node (lf 16174817449) (lf 131953475846196) (lf 16174817449) (lf 16174817449)) (node (lf 14899888282) (lf 1103475377931894816) (lf 14899888282) (lf 14899888282)) (node (lf 3539285) (lf 8191210135125922136086) (lf 3539285) (lf 3539285))) (node (node (lf 10256777044239291965446) (lf 810740298614734888) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 94905178115550791936065562) (lf 1117004865827602490) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117024664621465768) (lf 6124949611188743929864) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 10470121500) (lf 7674728330355460833316) (lf 10470121500) (lf 10470121500))) (node (node (lf 14966579351) (lf 7527082324569524437036) (lf 14966579351) (lf 14966579351)) (node (lf 5436399685) (lf 954875277900152908) (lf 5436399685) (lf 5436399685)) (node (lf 2040053) (lf 7969885227341442498568) (lf 2040053) (lf 2040053)) (node (lf 100064886734902) (lf 7969930296323065118788) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 13221666949) (lf 1117015862219309152) (lf 13221666949) (lf 13221666949)) (node (lf 2751782921) (lf 1080962874132086836) (lf 2751782921) (lf 2751782921)) (node (lf 1080987069898653840) (lf 15435907174) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3162411) (lf 6051252713483388846100) (lf 3162411) (lf 3162411))) (node (node (lf 1187981) (lf 85767678803996) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 9150449851752004452406) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401054597152) (lf 855775196920397862) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3539301) (lf 1044949472826228758) (lf 3539301) (lf 3539301))) (node (node (lf 87970997764232) (lf 864783491727310888) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115691372703) (lf 136347495727162) (lf 106115691372703) (lf 106115691372703)) (node (lf 16108085478) (lf 7010438362724686807048) (lf 16108085478) (lf 16108085478)) (node (lf 1080956278606266408) (lf 1044939578295173158) (lf 1080956278606266408) (lf 1080956278606266408))) (node (node (lf 12953329821) (lf 100067101294636) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094859710474) (lf 9150621000632472748108) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1693419988264583256) (lf 6051198665889813790732) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 12214255627) (lf 1044953874362466378) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 756683911430455428) (lf 1117024658043895920) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90067113590792198824411146) (lf 8486421107193269551156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307415701) (lf 1103492968507588616) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522875) (lf 7674728321559367811092) (lf 3522875) (lf 3522875))) (node (node (lf 12013723795) (lf 112160655638556) (lf 12013723795) (lf 12013723795)) (node (lf 4228309015) (lf 100062269718582) (lf 4228309015) (lf 4228309015)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331)) (node (lf 3391859) (lf 7231979445490303877146) (lf 3391859) (lf 3391859))) (node (node (lf 18143888187405) (lf 918826688732299304) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 8265096213702441074752) (lf 13624713411) (lf 13624713411)) (node (lf 16175177961) (lf 1044923083607244808) (lf 16175177961) (lf 16175177961)) (node (lf 94567328940076) (lf 1071984265803972646) (lf 94567328940076) (lf 94567328940076))) (node (node (lf 11476983971) (lf 8855301941074556616748) (lf 11476983971) (lf 11476983971)) (node (lf 130305886871693) (lf 14227898452) (lf 130305886871693) (lf 130305886871693)) (node (lf 3482023) (lf 7453160222693544607756) (lf 3482023) (lf 3482023)) (lf 1138746)))) (node (node (node (node (lf 1204359) (lf 116557293060180) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 1035922479141126188) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449862223) (lf 1117019159478976598) (lf 7449862223) (lf 7449862223)) (node (lf 3227925) (lf 8191093036038052151308) (lf 3227925) (lf 3227925))) (node (node (lf 6346382602072256233604) (lf 7527046286976412385308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 9150593965840568942644) (lf 3154468903) (lf 3154468903)) (node (lf 6510288981) (lf 1103473178237517846) (lf 6510288981) (lf 6510288981)) (node (lf 3490121) (lf 1044923084546768918) (lf 3490121) (lf 3490121))) (node (node (lf 12147925125) (lf 6641602578033813061672) (lf 12147925125) (lf 12147925125)) (node (lf 4362510377) (lf 131953610063926) (lf 4362510377) (lf 4362510377)) (node (lf 135805189808295) (lf 1103503968992739416) (lf 135805189808295) (lf 135805189808295)) (node (lf 774704907143184412) (lf 7674728328156437577760) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 6375596059) (lf 1116985074618499112) (lf 6375596059) (lf 6375596059)) (node (lf 116561454579844) (lf 1035933474257403968) (lf 116561454579844) (lf 116561454579844)) (node (lf 2023651) (lf 7305766411889671651336) (lf 2023651) (lf 2023651)) (node (lf 1008905281637974068) (lf 7969930293024530235454) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 4630618117) (lf 131950724382806) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707747) (lf 819754094939258932) (lf 100616656707747) (lf 100616656707747)) (node (lf 7584096337) (lf 9150666047623862812768) (lf 7584096337) (lf 7584096337)) (node (lf 3277089) (lf 1071984264059142156) (lf 3277089) (lf 3277089))) (node (node (lf 1695879) (lf 9150395794262824747036) (lf 1695879) (lf 1695879)) (node (lf 131954281644200) (lf 100061329965110) (lf 131954281644200) (lf 131954281644200)) (node (lf 1826911) (lf 1103500666699710496) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 9150395800859894513704) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124061) (lf 116555346772026) (lf 4094124061) (lf 4094124061)) (node (lf 61030076604459) (lf 7969624018563054534664) (lf 61030076604459) (lf 61030076604459)) (node (lf 819747500486737960) (lf 7674737337554715590692) (lf 819747500486737960) (lf 819747500486737960))) (node (node (lf 53330676293661) (lf 8486313016404165951532) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436399625) (lf 9150539935839179931724) (lf 5436399625) (lf 5436399625)) (node (lf 8121147495) (lf 1044946173351772168) (lf 8121147495) (lf 8121147495)) (node (lf 954863185889493046) (lf 1044953873959813188) (lf 954863185889493046) (lf 954863185889493046)))) (node (node (node (lf 188423) (lf 131950455947364) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 7822284277342989189172) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295916739) (lf 16643981418) (lf 14295916739) (lf 14295916739)) (node (lf 3391797) (lf 7305631310497920057364) (lf 3391797) (lf 3391797))) (node (node (lf 14026940553) (lf 1116978477548388380) (lf 14026940553) (lf 14026940553)) (node (lf 3557187605) (lf 8265060179407863906358) (lf 3557187605) (lf 3557187605)) (node (lf 123709622460577) (lf 1103500667102363686) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457383) (lf 1044957169407737878) (lf 3457383) (lf 3457383))) (node (node (lf 118757994446984) (lf 1116985074618155048) (lf 118757994446984) (lf 118757994446984)) (node (lf 12819284126) (lf 868410) (lf 12819284126) (lf 12819284126)) (node (lf 16040902862) (lf 7969669054559328321544) (lf 16040902862) (lf 16040902862)) (node (lf 1116985074618007563) (lf 7969876236634862157862) (lf 1116985074618007563) (lf 1116985074618007563))) (node (node (lf 12953329809) (lf 1035922479140782124) (lf 12953329809) (lf 12953329809)) (node (lf 13893198019) (lf 1008922871206690900) (lf 13893198019) (lf 13893198019)) (node (lf 1121531563521933528) (lf 7231790286609372577804) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 116557561364538) (lf 8781650092559614853200) (lf 116557561364538) (lf 116557561364538)))) (node (node (node (lf 614411) (lf 16644104312) (lf 614411) (lf 614411)) (node (lf 11544125578) (lf 954862082821095476) (lf 11544125578) (lf 11544125578)) (node (lf 1098995421161226388) (lf 1103512759717183496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309887) (lf 7969885233938512265236) (lf 3309887) (lf 3309887))) (node (node (lf 7748434236364146507923) (lf 85768618557468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 12214517814) (lf 105015642841255) (lf 105015642841255)) (node (lf 13134604253569890156580) (lf 972885279906660420) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408249) (lf 1044949473094664218) (lf 3408249) (lf 3408249))) (node (node (lf 88521223397525) (lf 112161460944936) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 8855392024062220468288) (lf 14161600707) (lf 14161600707)) (node (lf 974965) (lf 7674584199774221926408) (lf 974965) (lf 974965)) (node (lf 1116987274648551468) (lf 1044942877098541098) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 15235113123) (lf 918828887755554860) (lf 15235113123) (lf 15235113123)) (node (lf 130305886822541) (lf 126458065109076) (lf 130305886822541) (lf 130305886822541)) (node (lf 3211529) (lf 6125012663782550487052) (lf 3211529) (lf 3211529)) (lf 105562445103168))))) (node (node (node (node (node (lf 286731) (lf 1080969472745799744) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 954857684774584364) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062963875027648652) (lf 131955623329876) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3195149) (lf 6125039685380314759180) (lf 3195149) (lf 3195149))) (node (node (lf 1155085) (lf 756690503197851676) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 9150539922645040398388) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 738667312957390860) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522881) (lf 8781650059574266019860) (lf 3522881) (lf 3522881))) (node (node (lf 10182836931262867980292) (lf 1035913683048103964) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855784546461073558) (lf 1035927976699265078) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 13208400238163494748198) (lf 936857582399258694) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3187075) (lf 1044925284241145888) (lf 3187075) (lf 3187075))) (node (node (lf 87971467575444) (lf 9150539916047970631720) (lf 87971467575444) (lf 87971467575444)) (node (lf 55531042021443) (lf 1035933474257289280) (lf 55531042021443) (lf 55531042021443)) (node (lf 1007715) (lf 7010510420318724866056) (lf 1007715) (lf 1007715)) (node (lf 98965106671668) (lf 7305793463174249873470) (lf 98965106671668) (lf 98965106671668)))) (node (node (node (lf 1597579) (lf 1080980468130512980) (lf 1597579) (lf 1597579)) (node (lf 774711505958748292) (lf 126455380754476) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893198023) (lf 16107044950) (lf 13893198023) (lf 13893198023)) (node (lf 3293463) (lf 7969741114352389636108) (lf 3293463) (lf 3293463))) (node (node (lf 253969) (lf 9150359765465805717532) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 12080414772) (lf 7449600047) (lf 7449600047)) (node (lf 15101272277) (lf 1103496267982045206) (lf 15101272277) (lf 15101272277)) (node (lf 3539277) (lf 7010510428015306260502) (lf 3539277) (lf 3539277))) (node (node (lf 117110136348821) (lf 94569274638376) (lf 117110136348821) (lf 117110136348821)) (node (lf 11511308769138041061416) (lf 105559827677242) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 9076870068535266164902) (lf 130857453920366) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 954848892238331932) (lf 7305658340891777351716) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 10805829783) (lf 1116985074618548264) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 126456722931776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 7305793433487435923464) (lf 1728691) (lf 1728691)) (node (lf 1080962875944468532) (lf 8781623061066245931070) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 10000343173) (lf 123154362826848) (lf 10000343173) (lf 10000343173)) (node (lf 1035920284480454790) (lf 864790088797077556) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 132506252353741) (lf 131948912394340) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162407) (lf 8191029990041315360788) (lf 3162407) (lf 3162407))) (node (node (lf 2214731789) (lf 7822239228152575868956) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 7527136373262611120182) (lf 3691421747) (lf 3691421747)) (node (lf 123160269275294) (lf 1103489671851704356) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490145) (lf 8781532967083465801750) (lf 3490145) (lf 3490145))) (node (node (lf 10805764233) (lf 7822239234749645635624) (lf 10805764233) (lf 10805764233)) (node (lf 4094074909) (lf 6711590970) (lf 4094074909) (lf 4094074909)) (node (lf 16175177901) (lf 7231790284410349322248) (lf 16175177901) (lf 16175177901)) (node (lf 92368037134376) (lf 1071984265669754916) (lf 92368037134376) (lf 92368037134376))) (node (node (lf 10625756967207516225552) (lf 7084369473998944649260) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973352457) (lf 123158993305676) (lf 5973352457) (lf 5973352457)) (node (lf 7986667575) (lf 1044953869933281288) (lf 7986667575) (lf 7986667575)) (node (lf 1035927978913873974) (lf 8191291226307494019142) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 1368199) (lf 1080990363466727526) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 864790091615698996) (lf 15637749925) (lf 15637749925)) (node (lf 48933972369477) (lf 1103464381204840456) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211577) (lf 1044926382947483668) (lf 3211577) (lf 3211577))) (node (node (lf 1543675923) (lf 8265006121918684200988) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 954863182332723254) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709555343520) (lf 1103496269324222506) (lf 123709555343520) (lf 123709555343520)) (node (lf 3375473) (lf 7010483408616565243930) (lf 3375473) (lf 3375473))) (node (node (lf 10671595675) (lf 8265006128515753967656) (lf 10671595675) (lf 10671595675)) (node (lf 12953575585) (lf 918839882871832640) (lf 12953575585) (lf 12953575585)) (node (lf 202317723713616) (lf 7305604282303086018568) (lf 202317723713616) (lf 202317723713616)) (node (lf 810742500255236140) (lf 1044943976341749798) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 2617548835) (lf 7527136367765052981292) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 1008922871475208276) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007277) (lf 8191020978444014092300) (lf 2007277) (lf 2007277)) (lf 9328951354)))) (node (node (node (node (lf 548899) (lf 954875280517398604) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 94564711579692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6376005711) (lf 123152416637014) (lf 6376005711) (lf 6376005711)) (node (lf 3162383) (lf 7305631306099873546252) (lf 3162383) (lf 3162383))) (node (node (lf 81000834017446539126980612) (lf 756690506016423964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234445) (lf 1035926877187522612) (lf 11611234445) (lf 11611234445)) (node (lf 1777753) (lf 1103500665357533196) (lf 1777753) (lf 1777753)) (node (lf 3227975) (lf 8191048005539336503318) (lf 3227975) (lf 3227975))) (node (node (lf 12147925139) (lf 10469802012) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974220062870) (lf 12214632502) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 131407277777095) (lf 134705745281094) (lf 131407277777095) (lf 131407277777095)) (node (lf 3416479) (lf 7453232291282698944544) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 92366090977320) (lf 1302559) (lf 1302559)) (node (lf 6778560517) (lf 12885606464) (lf 6778560517) (lf 6778560517)) (node (lf 811059) (lf 7969741112153366380552) (lf 811059) (lf 811059)) (node (lf 864790088797028363) (lf 8781532989073698357310) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 7158066364012550996100) (lf 14228217940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 131952938975276) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 1117015860944076896) (lf 16040714439) (lf 16040714439)) (node (lf 3277083) (lf 7231979437793722482700) (lf 3277083) (lf 3277083))) (node (node (lf 1187979) (lf 7527082315773431414812) (lf 1187979) (lf 1187979)) (node (lf 12953428113) (lf 1116991671688314932) (lf 12953428113) (lf 12953428113)) (node (lf 14967005339) (lf 1103490770692259866) (lf 14967005339) (lf 14967005339)) (node (lf 3424597) (lf 1044926383081701398) (lf 3424597) (lf 3424597))) (node (node (lf 10256632915856606773254) (lf 7822230227550390878248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 1116998268757737530) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904835915945) (lf 5682227753418909384712) (lf 136904835915945) (lf 136904835915945)) (node (lf 1116978478555529244) (lf 7231979450987862016036) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 12819095707) (lf 136350717116456) (lf 12819095707) (lf 12819095707)) (node (lf 126457193447558) (lf 9150666030031676768320) (lf 126457193447558) (lf 126457193447558)) (node (lf 958565) (lf 1044942874816839688) (lf 958565) (lf 958565)) (node (lf 12080021515) (lf 1044943978355015748) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 11074117765) (lf 123154631311456) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 1008905279020417076) (lf 1384489) (lf 1384489)) (node (lf 1008921229322190992) (lf 16643981412) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3309863) (lf 6272586620770541846548) (lf 3309863) (lf 3309863))) (node (node (lf 5436088337) (lf 100066027552796) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 864791190724673590) (lf 12282405043) (lf 12282405043)) (node (lf 53332287299617) (lf 134705745002532) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424613) (lf 7674755344256643710998) (lf 3424613) (lf 3424613))) (node (node (lf 14563942549) (lf 819747498272145448) (lf 14563942549) (lf 14563942549)) (node (lf 96111964126363120197550110) (lf 123152416636986) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 62129856929895) (lf 5903633718300100444168) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035920282332479528) (lf 7305766428382346068006) (lf 1035920282332479528) (lf 1035920282332479528))) (node (node (lf 12953329823) (lf 819749697295401004) (lf 12953329823) (lf 12953329823)) (node (lf 1663051) (lf 1117004865827799116) (lf 1663051) (lf 1663051)) (node (lf 136356019617974) (lf 5534689831825006821388) (lf 136356019617974) (lf 136356019617974)) (node (lf 1080963975456096310) (lf 8781623065464292442182) (lf 1080963975456096310) (lf 1080963975456096310)))) (node (node (node (lf 9740061023700435124228) (lf 15436177510) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 7822338320538517733428) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 1103486371437723656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3359035) (lf 8191210134026410508308) (lf 3359035) (lf 3359035))) (node (node (lf 10134659219) (lf 9150449837458353291292) (lf 10134659219) (lf 10134659219)) (node (lf 134152566636692) (lf 9150539923744552026166) (lf 134152566636692) (lf 134152566636692)) (node (lf 6778806307) (lf 936853183950094398) (lf 6778806307) (lf 6778806307)) (node (lf 3482023) (lf 7305658335394219212826) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 9150449844055423057960) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 9150503900445091135552) (lf 5033730115) (lf 5033730115)) (node (lf 16175194345) (lf 7231844327605877866504) (lf 16175194345) (lf 16175194345)) (node (lf 954857688331354156) (lf 1044949473899970598) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 11476967587) (lf 864785693166534700) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323595) (lf 116555346903124) (lf 130306155323595) (lf 130306155323595)) (node (lf 3293443) (lf 6051207673089068548108) (lf 3293443) (lf 3293443)) (lf 136348770959418)))) (node (node (node (node (lf 1204357) (lf 116557561380948) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 1008900881645305900) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449731147) (lf 131948912345174) (lf 7449731147) (lf 7449731147)) (node (lf 3293455) (lf 6272631652368769122316) (lf 3293455) (lf 3293455))) (node (node (lf 112710479093893) (lf 6641602571436743295004) (lf 112710479093893) (lf 112710479093893)) (node (lf 15906218125) (lf 1008905279289163828) (lf 15906218125) (lf 15906218125)) (node (lf 6510288983) (lf 134705744871444) (lf 6510288983) (lf 6510288983)) (node (lf 3408201) (lf 7010483406417541988374) (lf 3408201) (lf 3408201))) (node (node (lf 10537312389) (lf 10469851164) (lf 10537312389) (lf 10537312389)) (node (lf 4362526761) (lf 1080963973644107830) (lf 4362526761) (lf 4362526761)) (node (lf 131407143526599) (lf 1103500669920936016) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539325) (lf 7231979448788838760480) (lf 3539325) (lf 3539325))) (node (node (lf 6375612447) (lf 1008898682622050344) (lf 6375612447) (lf 6375612447)) (node (lf 116561924366530) (lf 8855446067257749012544) (lf 116561924366530) (lf 116561924366530)) (node (lf 2007267) (lf 7969759126551875895304) (lf 2007267) (lf 2007267)) (node (lf 954862086377865268) (lf 1044943977952362558) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 4630585349) (lf 126452897726550) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 7822239241346715402292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223437) (lf 126458870415456) (lf 6510223437) (lf 6510223437)) (node (lf 3178785) (lf 1044942875085275148) (lf 3178785) (lf 3178785))) (node (node (lf 1302667) (lf 810733701544968220) (lf 1302667) (lf 1302667)) (node (lf 16174620817) (lf 136351522422836) (lf 16174620817) (lf 16174620817)) (node (lf 14899822746) (lf 1103490771094913056) (lf 14899822746) (lf 14899822746)) (node (lf 3359063) (lf 1044939577221431318) (lf 3359063) (lf 3359063))) (node (node (lf 84023517546408279781031942) (lf 8486313014205142695976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575931) (lf 13690830906) (lf 4362575931) (lf 4362575931)) (node (lf 131957033582760) (lf 7231754255613330292744) (lf 131957033582760) (lf 131957033582760)) (node (lf 774711504212951080) (lf 7969876235535350530084) (lf 774711504212951080) (lf 774711504212951080))) (node (node (lf 14966841503) (lf 7822230229749414133804) (lf 14966841503) (lf 14966841503)) (node (lf 5973270597) (lf 8486457149184428113996) (lf 5973270597) (lf 5973270597)) (node (lf 2007253) (lf 8191246156226359771144) (lf 2007253) (lf 2007253)) (node (lf 864791193073483830) (lf 8191291225207982391364) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 13221798021) (lf 13221798021)) (node (lf 2751766537) (lf 1116991671687921716) (lf 2751766537) (lf 2751766537)) (node (lf 1728595) (lf 131956831289446) (lf 1728595) (lf 1728595)) (node (lf 3195179) (lf 6125039689778361270292) (lf 3195179) (lf 3195179))) (node (node (lf 14026940557) (lf 1008892084880883740) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 123710025179345) (lf 1103489671985922086) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359079) (lf 8781587010278994346006) (lf 3359079) (lf 3359079))) (node (node (lf 972865490509791368) (lf 1008898681950650408) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12886466742) (lf 819258) (lf 12886466742) (lf 12886466742)) (node (lf 131957436235982) (lf 7231799291609604079624) (lf 131957436235982) (lf 131957436235982)) (node (lf 1080956278874701864) (lf 8781505954281794551846) (lf 1080956278874701864) (lf 1080956278874701864))) (node (node (lf 15100813469) (lf 864785690750566444) (lf 15100813469) (lf 15100813469)) (node (lf 12175328513094792527882) (lf 13691076684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905775456473) (lf 6124985642184786214924) (lf 136905775456473) (lf 136905775456473)) (node (lf 12214951990) (lf 1044957172897398858) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 106507) (lf 1117024658312331376) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 8855355988668131672116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109380) (lf 1103496267042521096) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162431) (lf 7969876226739257507860) (lf 3162431) (lf 3162431))) (node (node (lf 14161207443) (lf 954848890023739420) (lf 14161207443) (lf 14161207443)) (node (lf 3691307031) (lf 1035927976699150390) (lf 3691307031) (lf 3691307031)) (node (lf 55531981545509) (lf 1103496271069052996) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506547) (lf 7969849208440028119066) (lf 3506547) (lf 3506547))) (node (node (lf 33537050976269) (lf 8265060171711282511912) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161584323) (lf 954868680830386240) (lf 14161584323) (lf 14161584323)) (node (lf 16175177937) (lf 7231862342004387381256) (lf 16175177937) (lf 16175177937)) (node (lf 1035922481624170540) (lf 7231979454286396899370) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 12013854883) (lf 9150449846254446313516) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323589) (lf 1035944469642133588) (lf 130306155323589) (lf 130306155323589)) (node (lf 3514795) (lf 7674521151578461880332) (lf 3514795) (lf 3514795)) (lf 954868683179196480)))) (node (node (node (node (lf 1335431) (lf 116557561495636) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 1116987273641754668) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027448523) (lf 15435874390) (lf 14027448523) (lf 14027448523)) (node (lf 3293461) (lf 1044925282898968588) (lf 3293461) (lf 3293461))) (node (node (lf 7526974222789667537028) (lf 7822194192156302082076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 1103486372377247766) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195211) (lf 7231862349700968775702) (lf 3195211) (lf 3195211))) (node (node (lf 14295408773) (lf 6715389554328785485864) (lf 14295408773) (lf 14295408773)) (node (lf 8120705077) (lf 136351656640566) (lf 8120705077) (lf 8120705077)) (node (lf 9076870068535266394310) (lf 134705745428568) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 819740903416971292) (lf 1044942876427452448) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 4228112407) (lf 11275108392) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 1116998268758032448) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023635) (lf 7674701293364533772296) (lf 2023635) (lf 2023635)) (node (lf 1008905281906409524) (lf 1044949475510583358) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 2483200005) (lf 136348502523990) (lf 2483200005) (lf 2483200005)) (node (lf 127004935774371) (lf 8486322028001467220020) (lf 127004935774371) (lf 127004935774371)) (node (lf 6510223377) (lf 136354475212896) (lf 6510223377) (lf 6510223377)) (node (lf 3178789) (lf 6124994653782087483412) (lf 3178789) (lf 3178789))) (node (node (lf 1695903) (lf 98966515908636) (lf 1695903) (lf 1695903)) (node (lf 131952939434128) (lf 1008906378532044854) (lf 131952939434128) (lf 131952939434128)) (node (lf 53332690001999) (lf 1103503965234642976) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375457) (lf 7674728322658879438870) (lf 3375457) (lf 3375457))) (node (node (lf 819742003734659206) (lf 98967321215016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 1080980466318344250) (lf 4362575925) (lf 4362575925)) (node (lf 13355992209000575549514) (lf 8190984947447971807240) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 92368036905000) (lf 7969885242734605287460) (lf 92368036905000) (lf 92368036905000))) (node (node (lf 10625612834976808796176) (lf 810742498040643628) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973270537) (lf 116561923440716) (lf 5973270537) (lf 5973270537)) (node (lf 8121147479) (lf 7969930263337716285448) (lf 8121147479) (lf 8121147479)) (node (lf 100064618528822) (lf 8781623064364780814404) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 319495) (lf 136348502524004) (lf 319495) (lf 319495)) (node (lf 11342766217) (lf 864790090273521716) (lf 11342766217) (lf 11342766217)) (node (lf 14295916691) (lf 136355548954736) (lf 14295916691) (lf 14295916691)) (node (lf 3424565) (lf 7969714097152671875092) (lf 3424565) (lf 3424565))) (node (node (lf 1319057) (lf 10469457948) (lf 1319057) (lf 1319057)) (node (lf 4094074917) (lf 918834386253217846) (lf 4094074917) (lf 4094074917)) (node (lf 123709958062288) (lf 134705745018918) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391851) (lf 1071984264730230806) (lf 3391851) (lf 3391851))) (node (node (lf 118757994430600) (lf 11274764328) (lf 118757994430600) (lf 118757994430600)) (node (lf 1581121) (lf 1117024657037197370) (lf 1581121) (lf 1581121)) (node (lf 1974385) (lf 8191029983444245594120) (lf 1974385) (lf 1974385)) (node (lf 1116985075893731368) (lf 8191237165519779430438) (lf 1116985075893731368) (lf 1116985075893731368))) (node (node (lf 15100813457) (lf 94565114003500) (lf 15100813457) (lf 15100813457)) (node (lf 927853687049044106) (lf 116554944135252) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905574121688) (lf 7305577262904345001996) (lf 136905574121688) (lf 136905574121688)) (node (lf 9328836666) (lf 1071984268622544976) (lf 9328836666) (lf 9328836666)))) (node (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 94569476931722) (lf 8265096207105371308084) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098997070629994644) (lf 666609718516678668) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3350935) (lf 8191246162823429537812) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 1116978477548617756) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 1008906378800791606) (lf 105015642841239) (lf 105015642841239)) (node (lf 1603345245796859940) (lf 134705745264708) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3424633) (lf 1044953871141240858) (lf 3424633) (lf 3424633))) (node (node (lf 88521223397517) (lf 954855485751328808) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 9150539929242110165056) (lf 15235342531) (lf 15235342531)) (node (lf 1007735) (lf 7969732104954111623176) (lf 1007735) (lf 1007735)) (node (lf 1116987274916986924) (lf 1044943976610185258) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 8338730055520019054755) (lf 918828888695078956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062963875027697860) (lf 1080980466318524500) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3227913) (lf 6272586616372495335436) (lf 3227913) (lf 3227913)) (lf 1008911878707740736))))))
set_option maxRecDepth 524288 in
private def p27502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aca352c6c90d491a76364869c8dbb1bbc36e46a38dde1a8a34dc6ef0d351b4637786d08bdf1c642f746d78e321b5a35ec6bd0dc919b635e866c8c8b1af4322466b8dc619aa31ec6e30c7917ae38485ea8c831c2432045e58e2e179237bc7150bc91bce38985e48b271bdc2c945ef8de6164a008c5ef002117b62f680108bd717ac008505b8196016c82d50ad80be430a837c0eb00ba41ba806c5b520193ffe0348ffe89b7038426d40a580fe0292050c07f01410bb62dc82ec848b019c12243df810a0f7a126c067049909260338248848f019c123424b80ce092a140c083050109e6041827884ff020c13f44798b6e11e209fc065027d027e03f809e813b01fc04e40a380fe028a23fc5b708fd11ee2db847a88ef16dc23b447d8b6e11f2175c5b905d50bbe2dc82ee8bb316d42ec45dd8b6a17720b5c08102d50ebe03483ae876301a41d843ab80d20eaa809c37b2025401e06e90069fd7019c7f5505ba15a01ba32cc6ef0cb1002e179800a8d4315241ff412f8336017c17d812e8cff00b4115467d89ba114a1d9c0690765192e35e867c80170a8c02f819b0016192c82d467985ee0002325c64b0df219e2315c67f0d41181630287070c5543560158017073901d60318074a013012480450d3834e0302868c02d073d433e0f682268c2b15e406d825f06d20b0a056c6150159433606d801f00324192865c0e308420302864c0e3218f108c060461b8c36023a832c26b00e9188e13586138af214da307c05b015a016c30786130e0e1be42fd862320c943162438afca0cb4194037504da09a071a839d0730159430e14e905a8d3f1c2434f50c18106030283ac0ad20ea04c285fc30306b942f603380c086a30d7c1a850bb816a0b0a85cc031011d42de13082c2a16b021406046198c3202b2859c60f015908b61168234a0d3192c37c867906a11bd638786f50b25193e2bc82c2869f016c129803500dd002e197834e8007063c059855106a2157c1af82c28003016c00086bd0c9e08cc005800320d1000602d86030c4e0002839d073047119ee371867aa16315e415f50af85060aea841c1ef215d1a5633f86948c37420c05646118c2202b2083c61b020d428e04190a2a15f020c146827ea15b424c0df50ab81660aea854c5ff0c1104be075812e84eb0cbc13a504da0ee18ea354c063008e4132306c6a90cfe1832853c0d505260aea844c07f01aa0a4c84450a583c2139a851c1f5050142860a08368a13f15c42ac509d8a9a14a22fbc5f70d651bfe38086fe8c2f185c05646ad8e1e1ab2340c241061119be340866ea13706bc1ae509983aa063282bc0d320ad17e62fc866e8c37186c38485fca12f1094060490781a2241a32ac7070ca9425637c864aa12718ec2ffc6f90bfd424602e80ad20ea04da847c7190cdd423605f835c8c0f1c243034ffb8b2617947fd86f2a0c3164c83086caa11707cc27d47118e221792844c04f013941fe03d805f03d641fc13b86490caf1c2432b5073a0e6192a843c05f20fd42161c59014a107183c3838604920f01fc022809c9147228c45c820b120d420630980ac8d1f1be4347507f83d608d283ec371090e0e9a83dc031018a4162838c05d20e100060378001025d401e0249006a0f3021420f80c0a0e341c405650778df2188a83ac62320e71be430950718c2a4064097505780fe060c82b46218e0e188282cc06f015a41642fd462f8dc618ba832c24f048a0bc40974647a0ca191a837c199025d41b638386468d171c1c345506b815a416431b46258c4a1b8c3265069825e01bc833c62120cb1c1c2fd5063837e041c31c87090c35418638c86f284fb020c13e505f80ba04ba01fc2e3007e083a2f8c5f10c9d1b7e38786dea0bb033c0df422d8c9e02b42f88616844b089400c822ca0b707ac11950598e0e183a82bc04d0139415605d835ca0a7019c0f68244a0a3018c826504f80ce07b412346ed8ac617d62fa86eca09b036c03a504b80964002824c0db057d07e60fb81f90b51411e25485da8bef17dc3824ffd8b6e17a2386c5bd0ba917ce2f9870d1ff941162ea85ad208740bc37e504183a6063232ec70f0cb940fe08c90398b7240e22fcc5f90e171c2c2f2503da062134281dc5c3074a122281cc2cf05d540de0db8358a06b172c2ed503389a640c6360902f8be61c342f2502d83e200ba340c5f90d0140ae18a89ba8bb716d42ed46338c661abe38086aea05316d429585c90bb1409e24490258d561ade38c86b68cbf1c0432f502385720302810c1d90126062222ac6ff0e021b0a226c44d016a115280fc5b109261164235427b810607bc13d42e98b720ba233bc7070ced40761dd8db8a0371a4480cc6e30c49405e05c80bd005d40562d784ff03e7179436787010e2107c60f881f30b51404e0348427075540462bd900f88620302806c5c90bb9177e2da85de89b7136c805c42308a5402603180db04ca01d2803c06304d201d2802c0df0581400e0878219005d0eb6210806906e60eb2800c06301ba01d27ffc42107553ff62d685e49ff71c64385427983ea09e27fcc6fd0d9b1c3c3664ff78b323fd62a485e89fe7169c2cf824106193fc62cf85990956176a7f7c45d08be00ba7f6c5e305960d3419b83309fd707d41264fe98936128c5c14fe78936128c57945d58b5a17525e2c439087a2f127f2c3a50791) (q (ReplayFast.packedGroup 6 0x1e4a3c0c4ab0bb50cd619a87d68e6b07840ac43358f0220bc8d291170e6a471c13982cb067616b403f808303fa0cd442c82f51be205c40f08e94a38f20bc8de884ea38b07841b451c3872213e28dfc2012029164e2c991ad8d6611aa88bc07f010246b2417d117195a20ba88bc781093e46fc35991170b061704235838d0f89445e24f833b0b5a178c88b51c18dfa17528dfc33b0b5a178c37b51bd816e46ee0f091b986ba0da2704c5451c11198636886608fb310ec3ec51b780fe02048db4e599caa05c46ea4e09810a01fc22384029bff020c6ff8e0902e205cc72c4e099bfe01fc0418dd902de38228dbc1db031132b60428081195946d6812846ca33b198c35a4cad88b612e22fcc03100dd142628485a8866b178c0418081066a32b42fc46ed8dda1bca773c6f31dcb1b4427c4e4f840e456a6ffc07f010602046ff8ee502ea393a0fec5e3067607f22b2c6f30bea159272dc4eb09f5382e03f80811c0338048ce8e5b02e6382a700ce011dcd041e062810700dd46ce80482eea363114c20151af9dee3c640b88e30a35b07540c451ab83aa0da28d4c07f0102075c0c451a780fe02040c451a5804602dc09f51a38bee11b2892d1250e21468689b846aa33f16b42ea86fd1ca31b34817858709f5380672881751c0146760b781711bb5384e0b98e12a337096c867519983da096c123519780a202824c1c983071625ca198c5810b1a12220fec273066107ee0fd81fd0b5146560f6825d048d464e26c84c6a323105c1b88503074d3c5e07590749deb3c5c0b88ef4a31f01f420a8688a31b094c0f3820ea31704741775189885e0ec28c3c579084211428c2cfe11ee2140c7e6518389d613f28c0c5f50e0545fe07080d31bc50f4e29e83d2a2fb42a4045517b81ce03ac6e8507580ba41d28bcc057005d45de27985cd0b5141a614f81eb05f641a411d5175816a15628b9c0b522e3091c8b7c01900e945b60d680f3027d45ae21683b0a293109c8a45169813606328b3ca59068a27928b2c34711bd451e0f09146a2c743a4273516191a60d0c590515f8d621b448ad515d85ea3aaa8adc4e909f5456622c849108d9455e36b86caa2ab046417551538b42454609082eaa29f03c40b5514d88b611da8a5c4a5226945261bd83b2a28f139c27090e906d1451623b859f0bb5450e27c86c90dc1450610082e8874301541cd4397872e006c1d0513f8de644f62fa8568a277035c050513987e60dd41cc51378d661bda89ac45b08f144ce35686cd09f2163423551318d5a11aa897c45b08f944b616782eca25716e42f4512983b60da2893c38308ed4496357846ca24718d42f25121843643da092c12508f9447e24f846d08d603fc1c1818d080e06e421984d4a23b116c259511b823611e2339c6590ce5446638582c9211e0cd288bd0430ba9437609382ee8d2713ac2a1468f80be1a4c34785f12102001c11a5021a042030403f81889df306fc86e808a9d1f014404f4353865e0d4a746ce8d0332445a746ce8f1d1a068477c4e8f833e066c0d18e8ea22f06740cd8eb4a22b06ac07090c6a22701742438701203604da888c5b90451443e2b884250aad44360d680f302d5442e2a48404a163099c858510985760b042b7826ca20f439c15f510581f205aa87ec0db009643f2881c0f1034a05f40b55101844a089c16882ea8a2f145c28c85a886ff0dfc1be85a8825f0bec0978625046543fe0d48358a1fb09ac03a50fb83ce0d3c3238232a1f310bc1d950f7859e0ba287ac0e30c9d43ce03281b3018143c600a8074a1a7019486945778aee17a2877c57908a543b62a3829aa1d7036c0228074a1d306dc864500f836e403a873c5450bd14396077813ea1c7015c1cc50e18366019484b50df8a020eca0e0c1c1011a43763038638a1b7012403a50d98e260e7286bc03102e2416a198c5f90661432e216906684730bdc83786250471430e84981c0a17310b41d55003a00642b2859c66b0c9941fe17b906ea0fb0fa404645ed826240642f650738ae617a2833c37307554196016839aa03b16d42f441f183e208aa343c6870bc9400e326866b06491c6617b90ad0c4a41ba35dc6bb0b251c5e06b83f901411c561b9839c8e270de41bb85a88533013c14c83fd01411c3e14c85e8861f01bc833906e860f0c1c2d0830e8c1f019c3074003883a000a33fc01b0cfd186e03b861a845b017c116470980be41ca383c11d200509d603d82748e03105483e46f980d24192377c06921951b9603b90b88dc70a7483f46db878e4072037c05b00dd150e2f085428a8317842a0453f8bc214fa27ec5af09f908ce02f8232811f01dc047427780f609da0b1c07902c5059603c8164811701dc04543d380fa0f4a1d3c061074d08de02f82368477017c11d423580be08d211cc05f047104de02e813682630174098413380ba04ca09ac05d02690f4603e83d087ab01f41ea408d80ee0232172c5b305c911be2d8846e88e716c423944718b6211c2236c5b108d90f5e03e83d68663178c19843358bc60cd2199c5e3066511ae2d8846a89ff16bc27f44f98b5e13e227dc5af09f51b3e38086da8d331c0434c46c98e021b3a318c70f0c6119a637c86688c3b1be430e46898e0e42ca343c6890d0d19d634486748cc71a24331465b8d12196a31ac6890c691b1e36486c68d771b2435d46b38d92) (ReplayFast.packedGroup 6 0xe9429882b10e86089c3b682071e660f0c6bc48659092123c1c684730d621aac36886b710ca36de27484f890cb20dc424848f08b240ec3dc886490a321242478819108e21441c6852b1062212c22c903b204a11ba198c6251092351c07f848f087a2064423838d1062116423786b10d561b4435b84f906620ef474f4d479b6e18940108013073a351a79cc85110ce20ec777c459207640948ac4db786be18946db8eef0c4a01a403383bd0786372c7ac4eef806603342e8806900ca0084009825500de1804335832b05ee0e741de83c31d753b3612a8f589b6f36dc74fc0bd0176018c0108013098e0e746d64db78c4a02f405d806900c60ed42638db69a8f01a46a383bd078639ca6a3c06900c635241da8d468eab14bc29587549d2b10f43e64dcb8042004c1ce4dc580d2018c7e883bd1b952126424862500d2018c11d8dc5077a3f2a3aac43d0ea9389622c846a9093189411d85db0b9638941e388489c4b1efc1dd8e2490df172c67c478d8f1a0824401484980d201940318dc51abe12146db462590de01a4033806500c608ec3128dc51abe36446db82f7090a40d43df462590de176c437823b017a02c42e485cb0bbe189474f853108a63a5442487c69d3f1d1c39d874f074a3892312c0bd0162019c12a90ef1ed908ee05e80bb098d04de11d8625026d38d62f48877817a02c42298545089d21be71a886f017a02ec03384c71d2a21dc2bc8f6c90ef21bc71a80bb017a131c74a85310af201a40318dc11f8e095443b4e958a0202f4058806900ce114c2ad8f6d1f8e140c7ee4e3590de175c05e80bb016201a40318021002612a42638e351d2a114c6e08fc7073a0ee47db4e958042004c00f85310a561d3c3e3882110b60e7467c838d04521e8c1048f389c6b02f4058806700ca0084009884908a614ac410885b073a0e347af82f71d8521260338065109121be254848f1bee1c7471a886f0f8d38d605d80bd098e38942ec85c910da0e944214e2580d2019c0328ecd05ee3d926fbc5cb0bb137ce812846a9be30ac41134cf980ce0194167830c90f70e947b3486f8f821efc43787ba90ef0e943a34873871a3d6235dc5c30d7640ea437c4592076134435fc6b70d7d2166034806700c600840098f611b1a0ee41ce8f5a90933db417b8ed29073444414d481f80320912408c5a30b4e07fa302c0c9033a05cc83e860502c5203e0f387f5854a08d23f3c5152329058e074817302c507e60fc82448fc702c4057837500aa00ba3efc29d04751f662dc8ff48fa30c7c548415780ca018c0f081568f9f019c123802501811f2e37e86cd09f11f2622e839a8f730e343dac4eb09f11e4e1c584f88f0b12743bbc38d226511a62c6846909f91d0637485688e470d24391473d8312061c02680a08d4b1a94369472381121a8e37986a307d514fe27591430a7d18ce0bd863308e11c8625391348e3f014405243998eca0cd41cc87c90f8a1c7c274807f0106456c27c8201053615241c587b88e3f0cd439183990f921c7c36686e90ac50e664378231066a0e643908335056202e42ab817707321c8c0128245234a02dc013808307660d7439e85d70eee21cc3a0854f1e951dde7538f571e9e3d442a7848510711d06040832f22ba211474584851ddd1cf604180811e923bcc1978f548e430ac43904723856221ea390c5370bb10e6619a82b10a6a0cd41588721004a091419a82b1234a1d041cc873d0ea202e43a985570a9e3b7c17b8f7487330e6418d87c8873305dc391831b07321f123abc6c90dd51c7e2a787ca87331d5c19e83390e3e0e643c247578b5a178c12881f322b51c8e012824502ee02dc04180810e451d06012824502ee02dc041808110d61f443af82310e473d24779832f06ba3d521ccc11907311c8643b87cf06361d5a0bbc3350f6a05dc3c482a906261d020bbc33505621fac0bb80ff02421f743f391bd0fc61f7c8ac86b10da217d43908201071a13fa390c07f01060a6c2a487d90ad105de19a87b5004a0bac17785a10402086c122874102ee411c18d87ee82ef0cd415887eb0fce0e6439087b5234a02e4057807f004e00543ee91bd0fc60e74229843d071a39d467c872302ee40521ccc07f010207540c243358fea0e643bb83348eeb021403f8027002a1dd23bbc08501023fc425c4335866a21fa1ccc335073221fa3b9c7a9020a1cc23b7c2070ed73a7c17b8f248e6f081c27f47239be60bdc7124399873221121f1c7231bee0f8c6f9472387ca0f9c75f43998e460e62393c19121ad1c8e05b835d23551c762e485d8873f3ad417b8f5287331f5c2f18085010232b43c985d90bb6123c25b84b9097a115c2d3877707321dcc38e876f0ed60e7c19e85b1087640f21ccc5d90bb61ddc05c80af00fe009c00a844f07321c8c393881b101e022421b8e350716207a391c7770676178c39187368eef02e4057808500fe009c00a839d080210142b984528e6f16c424785c70596178c39b8777109a40ec35c86f509d221223bbc0b9015e021403f8027002a14ac2298775873a100239bc5b10676178c408838923410e7e05c8027002a00943b7876b0ef614c42958775073e091439b877707660e4411883a51eb11c8e2d891370e4520be21b84d08f2702e405b80850102167c26384ba8e471164248915908d603fc1758793020a0e2439147938712))) (q (q (ReplayFast.packedGroup 6 0x2eae8ee8baa88ab134c22a85d4824b0e540925221862a2c2a370c6e10d921ed290fc4a30936303a90ec3391659486e0d78358a4330c8c4975217863e0c844b85215803608a2909c31f062a2b2265fc31f197d48461908988a41f0c744cf520d88e611ac1718468a4170c7c5d0520981fe45a2903c31914c9481652e8319146d47268e48a62a3eb47d45305203839603028d2c5810ba9447e37e87050d5a1b1c88f51658672459245dd1a51175480623891ff8d661b4a45cc8b9068629928fec31f175947ee19089a8a3f30c7c5bc51f781c2114a8fac319147547ce1a3833f11dd47c645e834314d547be1a3891aa3db10ac2ac5123a24605ea8f5c4e91dcd47a621e885ca3cf038c16151e5863a0c444a951e3839e0da28f0c38d22661bf28efc0570739477618e831f134d44662d991189ecb3d940ae51db855e0302343c33f0d0e0d928ecc54f17f9475e1d28504a3ab17542df8a94a3a704148ac51d1871a407a8e7c3ab0a51219e2488105037a219c8ac51cd8b66041489251cb863e2e128e3d1c717412e2618f8b88a3930c6451e51c7863e313a8dec1e109c52e5661c831f172946d618f8b9091af0ce41a388d6a34b0ce41a388daa32715fc817496d864225b28c1c38d2305463608289149a3b3474523833d1159461e8c38347067e238a8c3c8b1068629728bec43d0ad1458624b8bdea287125c5f04cbf862a2b3a520ca6914820c645594a53834a078a267c38d09f9132e52984cb099e32fa88cc3390bc64462889c339068e0cfc4684a5194a20cf445b4d1d86860cdc4554cbd86322912529ccbd099a347245dca53067a22ea888c5e11561200e0658802a0d306d409f4e138b7e384a41cc5e7107119e612a86788ff7067c83447cd8342444a1a9c29f06a504be151812e821310cc3e640e981d20422316c05f0c591fde3fb87fa82cb06740b250fb806a463283ec0c920f943be0719186a16306ac8c9470181c642c213ac29f04e9018603087009d9b015c76650bf836642fa86bc1b706b51be606d86f88dcb031437250c380ae0e6a843c3df08b60dd423e40a381aa028a81dc5b30bc60ce4379503183c21382812c1db09c5406e25285da9fe314bc38e4fdd8052005c1144fd183da09227e5c2f71ebd3f1e2d285249f6f169c1864f6d84b6414a7b2d0e502bd3d7e0f3825104651f7e0f587de9c2711647094f57a2c20cdc19e88e29ea70cdc19e88e49dd3240419e8b4a9c27384c24a91b49c27125422c848c9097212c7098ee89e97170c2df8c589e73035414982c08f9b0ef4412479981b60b0a36dc7991b861b6c6e347998f9a1e6278bcbfb07222f5277cce371b5e351e0188d469ddf079c15182329d9b099c1468e9f83de089a74ac45b0969380e27a802e9be70dcc7ff40ab815602a40b8828700763be26e2c50f21f1351e062917d00dd33d6065806e9107220c67a88970412228267ac205040e22da441c881111e082c44142bb8576151c161487380a20272418c01b07552066418881909322052418c49f092a20c23fac5030fe9201e032880707720ef475f48678d5a1b0426a48658dfa1ab480f485da062135242dc0c71df1214680d83a6909705d40b78e02909306842438130908f0e342498fac904b3ebc1e18fc88c5b01ec0f585ea821300e40b981088c3b1874316460580821812410c06900c6204e6dc8daf076a370a403c06500c6355c402c3b51ab5200e861806e8fff09cc7f645f78bee17523fdcfaf078a3f323fbc3b9077e3ef23f0cd05078633d23e6c3bf077a3f6a3e3c503101d1f0e0f5822c8f830a7484347a584a643ea3d1cdb9076e36ba3d0c193038d1e76861834e8f333f241e38fcc8f1b17bc37d4787879a1a7438245278aea14ea291c5270b3a148a3bcc1931dc51d3e2a4809b080d1d2e1b883d08d77066478b4625841613fa198c54507bd08ee11d8849091e1894198852f0a621aec3a584a90e9e10f440c8831108e204c425475589d240ec27c86cd0d711d3e0108013073a01a40338065104a2174433883b071a0e9475d82f71eb11d2e74a87c08d772124254823b066214bc2eb848f00ce01941868755058a16cc3a588191062211c42587e108b213a42f186ba8e972124254862504760cc4298852f091e10f4412885d10ce20ec3bc8f39071a13a436982e309f90cc6424823b0662189403480210026007c3a784a90e961e1c3ff87b70fee1fec21e886f100e14ac1ce880304521e34402838d074a3cca3c3c8490e9e12a411d862500d2019c031802100260c743aa87c10f761efc21e87cd0a561f1c3e1839d074a0e347668da68eab2124254823b0bae123c312806700ca21bc186879d0f2a1e64162843d0b6211643c387a50bc614ac3d087a309d21aea3a7c849095208ec198862500d2019c01080130e960c5c3ff87f7087a201c3fd852b100a0e7440183a5046221ca3a5c23b1092123c312874b0e861d543a687470e9e204e1c684591be640ea3bcc06500c61acc363915909a603fc0dc8154866321242548330847708ec31243318c4a0cc411dc23b1b890cc66a380ff0c4a21241988851091e16d4410852b0eaa209442e883b086e0e3422c881308da1ac436887371fea1de2410c8491a8e03fc1988851091e208442d88351dde2072410cd4701fe1894198802100260e740348063003e21944108815104a) (ReplayFast.packedGroup 6 0x44c017535185a20b4c017534d85aa4d32974c06725d11c5e0288716a69f06d40ae534d85ae00ba9a5cf831f4a0cbc77f5295863e4a5299fc43709a926664cc933ea493059c0e58186a42f492490b89af063a2eca9a0d2ed063e4d02978c4a125e14d261c48c08a68f026c201534582320bba9a1c5a706112c0e5818aeea6834bbc5bf849d17314bbe25092eea4d706ac263520383a6480a924d26b156d479649f91e512e126664cc924917314cfe54e89330646298299ec439227d48b621b922ca5d3019405d8359060d48fe2de8c1e95ab48fc56a522d871212747da4ad595aa48b291fd2e9247d4cee24d8a90a673126c5c74b8997122ac2989d3131701494e2d79253156d4c069808a7c940f128424d8a06a65b128424d8be0a553126c5b9524187de17a26abcebf1aae0ef475d4bab8baa0c7c92043cfa2da061a137c26f079d26fe9968ab68a874aa44df43cf879e150a557cbab155d4cde105820912494cd62d085daa6670dcc1d753318b9a1482997d31905d14cb61058a30a3af153c8eb532b97022a241888af0a653152c2f446e184de1b8239bc38b0e6d0a162a782848893112422180c0a64f0c7c553520ba4162a9a8e4c5bf183532fe65f91c8a64b168c22e92be9c0713cc701423f89ea08fc2925323a53600ba961c38325854c8624d8a8aa63f0e4c23e531d80ae0e6c98dc02d044d4c6610b821f005d4c5e55a831516394c5649f831512a532f665e8315063e2b5a96bcbad06322c62964d2c925ad4c4e18f8a88a36b2adc5d98311163d15062a08b6e952f46d454b5285a0c2456a925d24b15392b8e4fb9285138115065718a78850b16bc37685630dd21b3436f8e5b050a1502370c6e10a813fe62ea8ff91cb54c3636686ad1cb64c342364693879e1a4a493c20b124d025e04b818ca6231a74369530f94420d145534927924e270a986c0ff04020bb2985c25d0bb14c2602990cea60f10ec42e52518b5e4942982c11b095211e22a0c4eb0a814c0e24e925aa6030c4457352298b5e48a297fd1ff09fd4bf618889668de302d4263444f817e113a35fc6f109a1134e35f84d2a30346042b446f18d8e1bc20c5c0d300a2062a97dc38923411b9e36b86e6a5f3178462e52f78b7e17dc80f52f58712407a979c3111719034e0c3818b01a60282868c01921a14a762c191a094d74a745358341138148fe9798319247d4bce494832314651e362d685bd09e21e343864aed8b8216f457652f189462fb2581c49d16054bbe2518b74a5db4bac54e849d150d4bae25184a114fd2ba62508ae895ab2b54188831312dd4ba618f8321062a250a971c31f0642258a8d8c429098d304603f8085015e02e48d84bdd97ba127425192e297bb2f742508c1097bb2f7424d8beaa5cf0eac29152e580ca018c0ad4c1189263042971c49717c54b862e085bd16294b7e08d84a9255b4ab423c52dd936a0d0452d52db8b8216fc51c52d98ab2147a916d22d14d54b5e5368341138526fe4df834114cd2476495834112394b560d48186a5a7035415f526ba4d629b2968c08100fe062a967c5c10b7e2b2a56ac951063a2b52966c5bf0b822bca965c3150fa50f7e1ba83dea5930cfc1a289f8a58f046c84c46818b9a1a02962c42508a54b0e22b8476a583492c18a831f15994afe2928521257b10bc1d552bb862a2c1295cc52f0bb14036297900ca56f082c1a29014a56b1abc37552b38eae15a2958c089190d4abe0a78368a55b167c82352ab8b822c62954c33f068a27ca953c54520394a962479134a5470d1445252a1868a27c294fcb0506222e6a32fc65f0b1f163c172529d867e0d144fb529b8b9a13d42d4524ba4962e6294cc04d252f035404e52878b46167c9435295864624c2949ca65068226f2948c3191fcd32f665e8a6ca51f0d1c1a288a0a51b0c54190894ca517046c23e52899ff21752943c2430a510e8622d83a0a28f129c8a352858622274a1d0c477226a0dd41d0528388b6015c029847c939f082c4e7528188b2496e1c6925aa35b46b4369527f84160824490522fa45e225c1a088aca4fb0cfc1a38345113549ee1a286f6a4f30c5458752778722468293ac49d071a11aa939c38d198d49c60eb84e2a4df0dd48ef526d872244ca49ac935063628f292dd25b0d6211aa16ec2dd1ff5494e1a29252a4d70c8c49f5269893e2bfa933c5950b2e147a921d2430da5249e1048926a4cb1c0c36e8504a4c70b1c2e285eea4c308c4796525f8b9a0c328d0c5b12341460e2d886f30da2460a92ec5cb24a914ae2e6852aa4b71b443da4a638632298a92cc04f0149495e2d085d8a4ab14c42ec5253841648a2928c4eb0bc23b9a295c52b0bb1493e1a489c2a45f0d241a189b2a427167c25a5205a40a2a1c9178b7ea40b484c902524d89d61e4a330c66105c9164636986d50cc61acc2c882e4a4970c4458152498642259a4ccc31f133116462c88470a48f2eb4922c31f1561490e3598472a48316fc5c74ae386222b8a91fc31b125525b618f896ca47b0c744bd4b6b863e2daa4b0c32112c148ee191892ca4730d1c4875237883e0f7a91ad235093a303a91ac491187544de89b8472a4671164892523187223892917c31115dd266618e8998a45b24f418b8a42a4572a245c0831f181148a62f084eb2115489e1f6914ca44b126c2ea52238baa47762df85c115f9)) (q (ReplayFast.packedGroup 6 0x327418982611321327e18a831f15ce2b2c08281d51191327664e8cd305ee327aa08c56f0a75503e1de8d0a993b0bd41798c9c925f28dc18d892e90730094041801500fe20e419a540d89462602352c3eb0d4a13fa5f1c293044929f62da85b70b7225fc5f1832114f9220e0ba8882a81715e429d540983b61382830d06109f1501e1e283c719ed3a3e1fc8e8ea80b181c046536b833e4daa47fc5b50b7223faa01c105181150062da85b718524ffe2508be48f370c7c3cd53fd83a206dc27048ff952616d42db8be3020a23fa5f5c903020a2faa40cc819107d4fee5f9849d185d4fe625084a317cd4fde2db8714a0a707540af477381fe16d42db85b925a21dcc41545a981aa063217ec52903f20bf42d441f7a0a609140fb82e8a7eb16bc0f953f3858a0ba29bec33b26f94fc689991c0a7df35f41df8f3ca0cb006483240a5809a02929f6c4390ad14fae12b92b309fd4fa60cc81911a9d071626681c4a71301149c453e78f72128494450279c4a116481353e5886215629f1c44707fd4f860ba816f1bf94d0e2cf9342a7bf0cbc5a04e5f88420ec272bc5310bbd39362d8902e940f39346eb477f940e1dfa729cde51ca605c472f4e4d9c9a05c472b53dd9bba0edc6ef53db805604fa492c99d127a082c4924aa5840a081c55249b1936228f410289cc9363082410389b0a7b303040128244a7af00c401d8d82a127424c03753d58bd20fdc2bb93d381c611429e8c20b24254f3e05980bf08a14f36253815ea79703dc09f43df883e0f7a9e4c4a709cd4f0e00b93c2a78f06c40b553c58a8a45d29e1c02b073541360c9904d20bd209617b8824a7830c5c1898a60a77f07d412253bd844a433c9ddc2cf00a60baa116c25f00e9003e004800f04594ee69dc8ac7063e28d29dcc319062a296a9bfc05704554b2e9a8802f021e0baa909c5af233e16042bf908aa16716e49bf47578ac21d5c27c432785e640b48598326a3cb048417750c7871a1284847d28909fd0cce84783329e9f015c9b74ba5a3ca2e94189831d15ad2e96536831714892c4e5898ba506222aaa732c1a502d521e62a2854905791ede06e8063036e431a399c2ad04551ad60328063259518d62f185d7867a4112187c6ad0d2d05f61b3815482f3210c0bc817d0bae1eb418f8315061e4ba43db430f862a16fc24780bd0176131c03380650fa60c342d385f71e9e4ee425a4179908605f40bc80ff017a02ec26385d710ae21f43d684a9105a456435886ab0bea423c18787d306261d842ec853122fa21e2187c06700ca0c1c186834b0b4e12d43f88161276505e643e806500c605540be8857047612a441687ad02f2202c18892e90fa505e60dc806900ca018c0ea8733068e04148ac86b50c6a05e40bd830f1a86121c6a4430f80d2019c03280c500620c3c7228e3f074a09544368ff10ec10c3e0348067090e399412a82f7061d05f6032806302b605f4338c0bd0176131c22d84b5003a046c0b5417d8f5a02f405d84c70bae019c0328063003a004c095815d03aa05f440584b50622169c18687d28baf19c443e85d71016172c3d683110fa519c62eb880b063e1eb22ebc5d7242619c440c93b981760194031801d02d64b2e0ea811b02a919c690981610f5a175c96585bb06961fc49d986710dfe1752909c0bd0176131c90952cba5964ede0338065060d4ece164833906653d3e42b806500c620b48ac80ff020a05540ea873290ef033426a448988b21222412c2f51e9d175e9db887d2766175c2ca80690bd221dc6e588219042209408483b91f714ece2e580bb00ca018c00e801327663d9275cc06900ce019475c8ea70a063ac29dbc87d10ae01a403380650b9617243e9886d10860e9424b84a91ec60bdc7654ead85ea0bcc75653b5820a11ca9d9c15b03aa04aa9d8c5c11ff14ebe03380650b4a16741865157a2ae141a9d6c2c50bdd4eae13682a904554ea622c91a3a346175267cc5cd19f149f617b84871eb147ce2e6852890a72064414849110a5444e81c82289a3b444c68e51f1a3e647c21a9c19b06a5442e04d910aa45f49f491753a78b961e02001c2a700051e76065879ca05b0bcc7774049809240b29d2c5af205d39462d78e50a747086c17453a1827e0b4c175539f840213fa9cec4a708f14e6e2f1833d205d40c62539030a733014402a8184a72f02fc2ac539580fe021420253938102021425c53918fee371a9c7c13906194e362cf85a101f94e2e2e68241257d4e2606880a0a583054c0c651f5a58247d29c3c13b06b14e160ed818c960717342924ae995d22c0a9c1c11b25a14d969b28bb2a47f06a40c24f4b9e9648fa9c0c281053548f691e8a7892c3258452d537f859e45da9bec27305114aa625092a8a6f70e9461453798bc617845ae5377822e01629b7c08526dd410608c9040a6eb108c2635373a026148a9b8c4c7096d113e059844ea0fb00f483e536f86ea00ba9b6c33b0672270a9b5c0e702614d269a48bda84ef14f413b53698b4e0baa574c4a315d14d9e223913aa36346c425c5353a6a628c235dc4870d754d965b1834d163d4d8e191831912a5059e0b384b496630cec1a08b30a6c317349a685a8a6bf0dcc9a8535d92a6257c1a68970a6b741a40aa535993220c745c65357a52a297c971c32112c94866971921914b94d560598358a6a731741398b628227) (ReplayFast.packedGroup 6 0xe9c0368009001a41c4a1ac2a12147428c6ec5429a856091a9d9c12d1ba5433614682be825b06e409681548c9706cc09f40038c961af40014615860604dc86686151bc5433687e8ddd219a1454869c3b51bbd433612f90cd048d417e12b8dd4a097037c8694a7d819a29f23dbc2611bd10db61318de8825f21440978ddb026e374c0c9836d1bae1edc3269019026a417c243943522f51ede0f387f5046e37ac212942886db097c119c0dd026e374c0c98d23209601d43db8ddd0032379c1b68247090e14041194851825e376c09b8dd30326093c1288d231bd2375c87e80db27ee01d46ee93b305e200641b682470a02507c6f187b71bce121c119c851026904be09794211bc50016326909520324204002905e825f0bd409b8dd30326503c6eb81e704a20a8c119812f0c9a374480c8135090e50d66f381b109ae4dd2a07c137069618546f441379bd204dc13580d902a6424c03a8de51bba006c1e08fff1bc504dea078dde800f00140038136a867373c1818ddaa86307a414e8253046950be06d8d2b01c6505e1de8de2a803121ca0b517fa80245faa16c1351b9d50ae2888de8a5c7093c06e90db25c545ce28a9173076550a6280855b0ade37a2a13c06301b60302a12c3bd077e378c26b8de4a847038c8bc8de2853f01ec14f9080a2f30f0c6ee47138e2645e2a10cde9283f0ed487e8ddca83b052c6f2541b8902373ca0cc1491bc9505e09f8dcea2df036c8b753b388324ecc6f35415a802378aa09c3b71bb9503e87e8ddd02a60edc6f25401877a0eec69581531bc94fde12f881f903e01d29e3d06f1ba11f0e03d87c287bf0fb41ef53b3882610346f08de3010a1eda9b8cc810bd14dae0b0936b1a56052c6f283b71bba43f46f4536b87720ef46ee8de320d2005c01580f707360fb425c5359a0124b8e1288dd48a1b140c1b6841b074d14262868508812302440c64daba5c636ac1de8fb4a5c70ed41dc8dbea38f471c5534b59974e2d641a68b1493f32c3c5d0834d16ad27964fc89d5069a279294ac4e90a0d32166658cc707d2321278bcf171885191e1a78647101d44e602885b7227143c615682b10b6a16e490b50ed80aa04aa854c1e7025d429e2ca859b0619424e0258074a02301449fb4fdd86ea0e72756cf2d04ae364a1cfcead073d272e51d89cb04162bfa770c20b13f1394e5788b43069a2e025a5cb4b15fa0d345c7492b925649fc4b44dff877a0ed46d74797849a1e2600c802d07391dee3bd87968ed3049c96847678ed21e2419d8766902f046496847338e663b82400c31f10011fe63fc8495093e20ca3fcc8170932206a3bdc31f0ff11cb622c849508d9061603f8081030a1cb43bd8dfe9097212c729476986720d143b44ee180fe020c8764733802a009439982289cb302e405b808501024dc272ac5a10b4a147a725ce591c9505ce7028ee102e639527e3c1731c0d3ce62d08fc69a4702bc8784131833203ac24380610d224064098401180221914107487185520cd23bdc77b10e209cc3f54cdd84364d12669c547203933162df8be2998700ac2308cb1897231869e384b297c74a243da48ff83aa046c8b4477387b2130c25942e181aa027a099d40118c20b8417181332426306a339d093039104ce6588c6105c60b8409980ff0b6a1dcc47f8b8d031a061c1b482a9010e05841a58a1116920a2c33993b28ee731842da877313220c4c57d477399621dcc63082e30266500407f85b50b7223fc41f8b8d031a0da41aa80d501822f8c66685b50b6e12b426184e2996304cc07f8c6111fe061c66182e319620d8466281af06be0d62661c13301fe318418e8cc311fe063406a835f0ee616d42db85e7201220fc4c8815f02aa099c256813b09c6404479c4cc398c20c442da8afa993f165c2ca85b50a7614cc13085288b5731ec2d58d18993b06dc1ae4c9b851e241a630c5b9152929f62668197038d1b9685486e4911714a429947e785620cd23d2c43d15211a1e2da85b703c212b22d5c3bd1a1d04ce3d294010b2a166c2da85b90b562a4c0998931252a0c6c52f8d1f14720d9c0a4830a8267093c2da85b90b562a4c3d286870292054c68c8ca918f6039c01980cd00de17ec310813326d60c64679836714bd1a1ea008d1e8b5706e4a0085b50b560b8c4458c9b11fe1f9c0eb8b8d06222bec53e834b193a31843434c9d8b6a16dc2564c9b863e222c17194010b6e327c53e8367171d29f62ca859b06160c240a4825b1999222e2da8a7d198604143f3832103aa222a3f3c1d511fd1e962da87e706ce1e9464e8c9b19874d6418f92e299370b8c2ca859b0b6a16dc133826119360c346618c9f05ee2bea64ec5950b3616d42dc8a9314be4a5418c8261061a28e23d2c7e706ce037ca0085b50b7205240a38d1718f203340198c9d1526297c94a83230632099c130806f199a33742fe87a50c820a9487d8d230506442264ed4010b6a16e41718ccd04ce429c53e822515aa323c08282830606351c12a8cdc8fcf50042ca859b0b7232740a48147034e345c63c8cd305c633341338fdd027e0c243f3940e99a733c42ca859b0b72334c51c830904c224c412b8ccd0fce07b41148d0b00ae0ee467d4cd38b6a16e4549831b05e624c41308cdc993b16542cd85b50b720c2c6698a9314720c6c64e82611261334e2cd8595061616d42db8c9f15f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1444011801d0006059406080c3033a02b41a98dda81ef14246f5819d0046007400181650182030c09c8dd701e6374407b85110a06106c8bf8dd303220f5c25a450982ca03dc07a8c810a1215721ebc0790e120bc49b543538e120bc41ae419d8046000c0b281391bae509c0ce41658272375c1ea8164833b095469541658272375c1eb850d1bb2102402f80f31ba201e428883531bbe10b4213842f1bce37846f5819d0a7a1864315816486a70d4c1eb850d1bb2102405a80ad1bb604e46eb80f31ba21444011842121c2108c6ef8deb1bce140c0ce87c287af03cc07b800d1bc6108c20f84ba87ab09549ac8d2a86a7378c1de83bb283a34aa0b2c4090056005c1eb83d506de0f841cd8ddc815b03cc6e880e500520d4c056862f0a2e10c40b28de68a2f0d4c07b80f51902145c284c5091bd1145e2ae835282cb05941978614815b0d4c30b80f31ba2066c09c8dd700be01e407b80f50a2232040568627081a102c6ef8de10a2e4522313c02b01ea03dc1a980f31ba2066c03c85110272375c02f8617015a008c00e80030c4e379c8648de28c4f320420c8ddf0a2e43e230bc01d0046000c061800d018210946f14615850237621a9cdeb0c2a04e46eb802b06a6140c1d78dde8c2b14041a9c0f31ba204e46eb8029050237641798352883b00ac208841b083a378a1a9c7df0c9a19ec1a94139827200a428945ff8f6e091a2f8d41f1bc5155e01583aa8a271edc12245118a22144ca1a8dea8a27144c212842f0aa3378c0d4c1a91bbd144e288801d004600a400180c12856155c15b82468a23375c14e8dd90a1b00a41404435805a0eba20ac2d5250e4a6a14fc411054e42020cac05f001a095417990ad212a0a7c0ca819f1ba6373c0a483c71bc904d62178003284e005409a412f81c609ac00180631a46425c6f58075003643f46ee90071baa04bc6eb81e7082a10767ff8dde882b06b46f392e3076e1fd46f2865102961a546e784870a1904be001806301c609ac69190971bd606b46f3841d00ea006c8038dd50af2144c9fb91730a760bc430a8ddf0bb604bc6e7440f86be00341b38dd3032e41ac53e42fb9bb2079413bc2a104ed06b621180dd035a379426b84530af237a20d6cde9035a08de6ef90fd282506b685c801b026b1be46f440099bae14546f44003831e000c6eb80091bc600342ff8d2b026e374c09a8de7036a06dc0d88dcf1bb637448bd82a305f601e483884350aa104d60048de30bfe34ac09b8dd3099a103c00680031bae017c0c781351b9e06cc0d68ddb1ba20a8c03c80ad0c7a144209ac0091bc6103c2ff8d2b082a377c05f8237035e376c30b8134846f000c6eb85ff1a5640246ea81e71ba210546ef80bf05ee41fc12886270be208dc30bc501076117fe0048de3082a377c05f83c320ce37722a8c361209914461b081c6826b000c6eb80091bc60034288818f054610546ef82fb0e12093c09a4511882a377c05f807d1bc20dec1d5400d819a033c0064415801209d66f181a9877a508469540099bd200246958c81016609ac2bc82bf1fea4f3a004c0031bae00246ed81b3035e373c6e881a9203241fa0d4cde90012376c0db8de7035e06a46e980cb0aa2377c20a8dd100f2000c6eb805f031e18041a78dd504ea02b220ac41d082a37ac2888de084eb000c6eb829d04e915460048ddb035e374403c81a91ba6032c0db8de70366373c8bd8de90006375c20c88490d76406414e86011bb20d3c0d28dd4801337a40018dd7031e02fc05982a30012373c0d681b5034e37446f38dd300f2032c2bc83610aa218dc0e384c908a515460018dd700be063c8c786891bc2107420c8deb1bbe14461bd8dc48013000c6eb82fb0546063c28880091ba6032c33c45118006375c31385f104aa000c6eb82fb1bd23bbc8568dd504eb37640d2c28d0e0104f62b88452825b07ec140406d817e02cc229400d9ba604dc69540038f6e000a004c1a7034a4f1c6e7400380060024695813b001900260368003034e374c065805b036a379c0d68dd10366376c004818f016601bc2fd85ff0caa04b412293bf03ca376414f8275083a103c14182bf1bd615c46f1412d8276000a036c003017602dc6408035006e37546ee81ed048e09142e68301027a1c4a001c0031bd200340968deb1b9e01b4119d16f03eb1454123412da85202cc00c80750007373c001812d1b9d000e6e981a91bb606ac6f381a51ba207d41238245285214041788deb20de000c31341f59ba606a46ed81a51ba2002405f80bb016e31fc64181f51bb20cbc90181cf110e25541a19122826b02fc059883100e90036059881e801302cc127800d1b9e002409a824b029637946f490930a2a4f7209ac00d0276373a006c24f026a00340044135849e091400c80b300ea0022006c00d049e37a428885151bd601b66ef841b0166424c6ee82f1076a378c119940f1bb5003612780b322e100266958de90012465482f40099bd234ac02d818f0166140428885150a2637ac6ef841b0012373c0d981ad034e376c6e88dd3054e01e406583b90c22185c6ee86570d7a15442af800d048a4efc0f28dd904ea0a0c15f400d817602dc640824304ae0c0409e87131ba900266f485111bd614546ef841b1a5600340048de703564eca006cd2b048a07b482f40099bbe121c6f58501031e0bc409a86290d2a) (ReplayFast.packedGroup 6 0x195c005800f216a3782007c00d1baa01846ec81350f82192432b800b001e001c0348de9000603043a8850f1bd614f43a9400b83d60a7403d800f0016378c00380051a56016c204842d084e10bc0ca8de71bc237ac6ed8277081e42ba030c00b1bc637a40028d2b1d9a45e2006c00b1bc6001c0348135000a34ac001800c801f002c6f1800700d204d46f480051a56000c127826704c237546eb800d801a17ec8369431101e37646f5842f218100360028d2b001a0d3a005c00700d204d46f480051a56000c64080fb0af210846f590c108a63764150800f1bae07ac005824f04ce08d46ea906d006a17ec67a8dd309ba37941e280fc8017000c6f480070842003c6eb800b0c9d003e13085150f9d002e6f48579000e1084640817d01f637ac0018069218237641508135057e07ac1af80051a56000c1278267046a3754377906d006a02042fd8dd119ea002c0974007826a37a40028d2b1902377c030855101f615e46f580071bae0a940be8701057e3754127803503ce08d4007906d1ba617ec67a417d9fea1142003c0070aa203ec6f580611bd20014001806704c24f6485e90c1010202146ec8dd11bc214f43f4832f1bb60c0c0be40079bd215442bc8007216e375a003cde90aa215e40308ddf000a34ac0038de100fa0ee46ee407d87da1142003cddf0aa237a42bc8061000a34ac00380cb1ba6003e0028d2b077e114c26e8de4800f01f42a880fb1bd60a946ef841b1bd215e40308135000a34ac003800307aa0efc2298de5284a13746f38dd3032e1c2400782f1280103ce84a87de80c304d46ef81a91bd20014695806101e60afc2ba912b04ae08946ea40f3800a34ac9b8829520bd01866ef80051a56505c09a81a9081202f405c8de9000a34ac00180fb0af2432420f8deb057e379c6f08061006a3754072c295203a14ea030c2830af201846eb81ad1baa06946ec853d0dc5018607285fb0caa19dc34581f500c203cc6e740e586e203941d3868d0d22195c80c867b03ea0bc40ce80f3285907d612293bf05f503ce0ce80f306060a9c6ed40e5800a34ac2438dcf01ca33d46e941ad8506203c0f386490cae14ec13b901d052237620d4c0bd017237a40028d2b0006093c13382611baa375c01a81a91bd6203c328906d0d2a17ec67a8dd3077a378c864841f1bce3784030941b232106a600281ad1a5504d60028d2b026a375c0d48ddf0a0637ac0d6c0fb282d06a628081a91cbe378a0d4c0051a5614041e193331bb904be0978dda834715bc16141378c8a180a09ac5011bd2098409a86131bc504d62808165035104be1b38dd2800b37a413581371ba604bc6f1800d0346373c0c9805d01b604d46f58411201201d46ea801b035a377c8b98dd705ee0a940028f5e835b04bc2f84135825e378c09a81f4825f068c09b81590346373c0d68de7025e377c243826b200e3754428899283eb43f48698ddc8347068c0a582371bc9068e0a58de50346378c097c12f1cbd068e87e83c11bb906760d081a3286505966f48261086a07d209cc0e10ada109433e40fb9bd2109464080fb025e143c6958ddf077203f69ea8ddc81f737a4212856d0ab503ce178857904c20c0c8f383511bb503962409418815b065c8c7400981c6425a003c0091bbe03cc6e880070832104c09c8de6800f001c6f380fd0012377c0568dcf000e379c00e802301ca064c6e99115282903960568dcf01f6375c17b80ad1b9e14440729071000e379c07981651ba103ee0ce8d2b01e6374407d802b002e0074011802919020db4122824726c2142c6f4419d8012377c1de819c84eb10c4858419d800e379c07e80f31ba200246ef80ad1b9e017428880e50056007401180290006378c88a84231ba603040c980dd1a5612c46f0807d06e21844307869f006e00d41e88ddd1baa0f84861416580fa04e62588de081fb007401180030186003406084231bc5001e01480071bae03f4178851281fb001c6eb80ad1b9e06840048ddf090e144407280fd212201ec85140fd805203f428085fe800f04e40048ddf02ca37ac28180ad1b9e0684243851101ca03f4003909082cb02b46e781a10012377c243851101ca185c83a802900f61852007c68f001e0e9a07bc4190d7503ce07b8deb01e6375c0568dcf0332144401180030c2e0594a1386791a55059607b8deb0012377c212827481ef00246ef80f31bae140c0568dcf01ee0bdc07e40f7815a373c0798dd705ee03da07ec0091bbe02b46e780e5003a008c00180c3001a03046f18423083e379c3e68de081e700a42ff80290a2601e40568dcf033214440b080f30012377c07e8de3081a0394178907081fb058407e80f300f200246ef80ad1b9e144400e80230006038c87480c11bce102435d40f38a0200246ef80ad1b9e039400e80230052000c061800d0c2e03046f180f30846107c13082451bce378417887cc81fb02b40b0938d005237a4130824505ae0c2a07bc0091bbe106c0568dcf00f20664072851120e103ce9c68e550a3e168c07e400981ee03cc0044139815a0bdc6e740f3815a373c17b80f281ef03cc17880ad1b9e00a412682f71bad03ce2ab842d1bce02b46e78409034210846f1800d01ca14442138de100fa41c2056c02302ca02b48258dd2815b14246f5841d01e637440c8816501ee377c01590df0272375c0798dd100f2)) (q (ReplayFast.packedGroup 6 0x484129d1510b4e11f2119c2d122a108b61a38440834b13a4129405d80ba3ffc1d580b5017e10b40d29013096d03e607c8e4a834b146c119825f00ea011c00b90eb02d615ec0b9d0990575017612f805c81f305cc0ba816f1bf50176875880301b61fd415f8075002a005c023805d02a603e405f8427085a06340b584b681f3054c03191db06aa0da202ec283075608cc28e851b045a1084213842d00ba0564181836880bb37dc0a3836703c2075418581a501f211ec74683e917ba01742054de78b6e2f7468f440b88163f6a6f2c65b26f9378e19c89d8845b012c06d822c9bc33ef47e683b51fb511069da8105124d023e0478440800b1a7c0024ddf816e0d62306c5af0b622fca047c60d011d102e71d8fe11f4a3a147ea80c9054e102a6eecfef08f903de03c80f6971b2e3424384831f252e367ca84851f4525966ee8ddf171a0c6c4b24ddf86320c5c4c84ddd92922bec1918aca973f17344b4c2cf0615147e2df851e88c7118c230802e8c0b1814586894d06462b3a302c605133a0c5c5cf460586360c644b4441d883a1814461831b11dd181618b8323119910764428893063222221f4cec51daa37e47488e490c0a3b721f1c3e3083a37d41f48ece881700e42054b6fa47a2dba6edc495093e262a6ecc25719e9375e06f8367058106ae27381ab09bd094e368869b0dba13f41e582530a0d1de62e5904683330cf419c88bc83231de40c881991d251de63bc8e8a9a9b4fa46b081931a992f2610d82ee8467098c1194bb7835e4412580cbb7071a2f2246fcb01074a2bca2fcc5f911bd3756274820909f9374e7e08f7d0a7a3eca6e8c19703423a726e7c2f71d6d226619c88989b8b48b45e84db58f8636ce49f8dab840e08244e14da7892630a2695ca95092a2a22691c34913b1330e0d981a706d242aa641d105017620bc9a84c8185de0bac10d90eb21b602cc820910498ff038c22944818902120c7584bbb8b4216942904b1b880621cc1ff4ad38926407c18783c8955f13a43c94a67891e0562527c5af2735293621d856881b3036486d4a41878a0edc6a449839c161cc24bcc02b003604aa4b0cad7063625c2478c0570e29186e10a821d005d17e64b088f0818b03142fc440b87ca102c30d496d818e023a4b0c34d119d1a8e72686c10b620e2421b849d082e13540ba86a29273258418f923a8a834ee42a04927a33a0b92096c5a10b3604b246bd221154523461a3833d149903d607a864a825b169c09648b591ae22d446b833d149d226e19c902e90a313ac83048498756404c216911c9063044408f802e905f0f6c661474b83c24f32209c4130e9504f6071813c903f0a3c969480381b64fda3fac25f0f311fa62a293e28fbf094481647cf8ba23d2a3e6c0d71d1d012603180488b2716c42c947cb8b92473a142c5e105091f0e16c89268f6f0b5494d461d86e60df423e4163a02637cc20140e982c6187407443f380a20dd41f9839a80fb107c03e47a58b3e3eda0cec19d1b560efc1dd83b71b5106760ce87a5078a0f046d947a59f560f1c6d3419d833a3eb2252c4a509bd1d5e27484950d291d461c8849f27e11c262d68711208a1b242c087928d87128c41786c10d861b3437f91a50f251c0636685ad0f26161c81746f988b2447a371c4330ad11af62e383a509d208c428346bb8d361b1234ac6371c491a4682285d50b0e1f2a347c24303fd1a362d891248d13129423c467d8c6e474233dc4a5206a19e69e590e508f119de8b191288cdf046c0af465d894e446a32ad0130d4119461da86288c9f0ebc7e6464588b24bea31bd1ff09f118be2e485da8c570d24388462989d214120cec19d1f89189e1cb839d00a2100a30cc43d1fc9185e557896d12720c8c533461594821854569831f163518561888315175d184e65e91b48c23316462f854f18b901de03b805b20f504f6212813c81f303e4732460f85920ce41724603a66a0ba22ffd38902a917c62338ffa8b1f08049a2456da07243dc08e90ce8ad7082c366865d0b1e13ea2abc49d071a48322a8c38d082d147e24c8ff88a2f0e0c6624515871a0e2c5dd451388b216fc8d145118326416a286c56b0bd1142e285889b066e2262285c34106762342284c349067a278a258c06926bd105e2d89136800b105c002441d87c63af220dc41b083a25e201ec031007600f46bb445f86fe0eaa21ac193100510761c4898288370e344c144198a5e37da207c25f048d0e9e20c8487074d10367818e07050e3c221ebcdfd1dda0a1c77543d5831201340c343d3815e02dc0f143d18e22161c27c43cf9fb63ef41e18dc686df126c1d292650e190bb609084790b4e117422f931905d90db616790b32645027e026809e86a747d492543518f4a2a2a1a7c34d1fda19bc1b242fb9d5a09541288d8282cf13140b34237805a09fa11ac49f208907d622e938a83d70e5423e41ada77643da0d4c5830afe44920d2c59f0b4e0c2a0cecdab078636d20cac5470a9211420bec4e90ead05961c18be2826b153c2b0412f892a48c207ec383273d03ee1e7815480c316848aa400f805e3fbc98f400d8a924d1a005c5a50b3a0c22003c1af247d00161b783d2800700146ef942f0005001600180b5000a34ac8339422800737a400380031bae14540b24003800a34ac12a800700d204d4001800d1baa01846ec87c10c92) (ReplayFast.packedGroup 6 0x15ae3b081788393215c24f851d0dfa1ab437f81c901fe144e17781788393127c2d6845522b21dc4315872881770cc42b080bb0a26099c0e490f7237515469cd87da839321f43f2848f0a3a1bf42b085130552072407f87f10aa21e543b683450ad620722a8c6fd0d5a11cc1c688608a3b17542df88428a27007443e81c901fe1f9424787f10e8e144c3a144558afe16248d143318662158400e875b0552019c031826d0026007c42f822b08aa123c2b0801d0eb60aa43be87610e5e0d242d7806500c61fb42f1851d02aa03fc0908551105114762b0801d0eb60aa43be872f06920ad443a81b903c21a9222ac561003a0cc43ad8063056a02f403487e518fe1b6a198c06900c600840098455066205dc3f2885709460e749c844558662158428e8455238917de22c8527867a178c346451d803a12b409080d288ab123c1989055207243dc67c80ff02421c8a198c33102f21fc46e5806910410cc62b0806700c6004c00f93ab003a02f40588739062a1cec41a85e90aee065415f4223817a008425983312255055e034806500c6201c6ab880b1d91034e031806502b6123c2b086b502f20bbc81c815704021474069871b067a467c3a640d381a615820e4c56100ca018c0f08154803b158400e824f0042004c00f81c905621df442f8227102a081c2938ffd0bd220a41ce92728393093c03380630026007c29d82fb109208a200ec843003a11542b081e10636018c032815501fe1b0c2df81c927521eea0e4c31b06420724127884921ed07263c188350bd2088c2a381c888ab007422a8853095a16fc42b92e501fe20b42fb915888ab00742b0806500c612b418d883f02b9007600e87f102f20c6c09090390f7d00763f88857093216fc2b080bb00ca018c00e81790d6a04840b581550372115425e8e949093004c00f8849225522de2b080bb02f243dc8dc4849852a089a41fc7bf06ce4eda40cc8531031088e12780b100ce018c009801f057e088c2ba82fa906f1514895483580ce019485341c9a75e093c05e806900ce018c14a855905f647cc29a41c38392029c0e1482588b2122a3b0c56100ca018c0ea8760902b158403380630026007c6f882fa90170f0c6ac467d871a13a433e47f589561f923f8c4a70fcb1584032806303c205723d9c54f0ac51eb65c68eb48f1b17843c6476182320552129c12704a51cfe2d892328e4721b438686fd0d9a1ab4391472b8e8e1cb43a147238402456c41a872d1039158697485608d87128424d88148ac31584405887d06321f4a2b0d2e9101615843e987230a621b0a391c7d301760d6c2b0880b017a019c010801310c20c5c18887610f5a14bc2ad886d04ce1fc48f2834d073a20b475c838d05ee3d32361c3170ec117fe4128eb08ac302ec1ad85d90b9221b42b085ff0fa5158603485611f2e0e943df46a78c5e14da352d1e910ad196e2a3912a8bff019c03285d785ea0bcc757456180ce019428dcdcf1ea9110624a8e2487d72e3475942338b5e47aa074d28f13760d2445b40d38092018c3a58178809316dc232915105de055c0bb8233043e40e45e485a70b42169416982010bc6123c25384a901a64c64024884900ca02c405d86b510ae055404e910503720fac23d885f107e16bc42e9033202a0ed41e184c11ace35240748d3887d70fac15a844087d714742ea80670abe0fac84e851a8a3b16fc2e087be8a371c0c2fa843d0ac111062f1844087d7178c1f5844190761cac2df85d687d70fac38685d50b7e20da1f5c7030bea45f2069cbc905de087c8a885a7263e034c0bb84a9094e08040ab844108f6146c6178bcf143e24341f5838308f90fae044843707d61a9c32d828a8a37055c5e4817709520bbc10f91510b4e4c7c069847b0bc608048428bda87d30e2c1f4447b86760cf4453444185de087c5e491510b4e4c7c0698177094e055c2f190390b5a11042df85c1259a2bd456d89c9119210dc1c5872288830bbc10f8bc922a2169c98f80d302ee123c0ab85e304024114220833b067a22741c588a08883178c822833b067a423c4504399873245442d3812105de11f402b9100884f18447d4440b9e9209546cc439982420bbc14a8ffc861716942d085a703f21492119d1510b42411c2d285a7024240e42db802710e20cd442481f907320ac429d852482ef04848a885a708f1055e090903902ee08cc8a384a702ad08ce8a885a7024208cc23e42bb8716423a084c2bb021237fc6dc42bb9b863ee41dc8fc884670aec090903902ee45442d0904705de080416985a704660e0c02b830b1792102c98f842716aa2cd421b84ff0d9a1ba4158856916bd109e15d812105de40e41858bc907060804251842709462b0484785bf1579109e2e0831b211e2562205c02f0f66109c3f6430b82420bbc02b903902ee454416982330616102c3f2802e884f0c6c39f440b82420bbc02b915105a6169c98f837501a632c2185c12105de015c1c182bb207205dc8a885a1208e080416985a704660c2c4f187ed005e4c7c0698b3511ba0fa621b80890d490c2e09082ef207205dc8a882d30b4e08cc18540d3824240e406981d5031a45b42ff430b80ae0e0c10084a306163d3c017931f07d21b0c25e911c86170c2c3d943e995760c2e2e0908e8577048481c91510b42411c1778201157e2d4415d85c107062d34952908e8577))) (q (q (ReplayFast.packedGroup 6 0x2cac19e88ec91ef0d0c19b88da91e723cc08988f685db0bb415482ed224247749bc821b23ca1db6822876d0942126c5734deb87162ee26f4cf971b460ee47c64de5850202f2599c5a50b42169c1c091ed0a511b0e36190448b0b0e341c58b328a2f126c28b40fd81fa094a1a5c2011ff10bb617685cd059e0904184834b1bc643dc0248201168e16126f1c2cf1bbb173412083091bb70c340d9835885db47749bc82ed009241145a3c49b27fd0bb68ee8b4709361284361884505da2f925a3d379208916162d692130f7641142c285bf168e283c0fe8c149b9f024c0c64dcb82424da49ce46c3a5223fa208ac1150d860bba0f5c2d1022a07ac38d4bbb9f06400c7b849219c9a2dca058c71b0161247648e8345067e2482593cb27136e0cec5254b27868a378a41fc83f25424a4a4edca91067e2e2a46cca85067e2df2450c8a111b20d244ed48a186760cf445048e991d223641a18b2694ab295490e8a6894ab0cdc19f8a5491d30cdc19e88e881f7075407d4b8d98062d0c5c087ff141902c6394802901612b860f091c515b73d940d9815c9157087c8c54897a49e225c19d88aa95a307840af48eb95d6125457a48b991720d1c19f88ea940f057c077815c93bb10942ac459b8b4e16840fc8bba8617166c185483b90760d0419b89dc92ab281c9f08fc71dc525064aa894090872b6c42149ef93de2cea444c5830b8216f4576888915c127be5758bef14121ffc5bb4889a4ee2c1a429c85313de23a2440cb8d11120d044404a3f947e0c549034a3f95a20c7c51f4d39868e0d144404af7970e0c6457b4cf9976e06bc4e3d14f05d5048e9b69166803f048c10f8217003d048e17482ef02461c6a00fc71b003e0baa4e2c9c706820cdc4e249c795720cec4e34bcf863e2b2a4b0d36312c1255618d831912a92f360158728965b206489a49f58a923ff24f7c34913dd27864fa8337068227824fac9f506762cb25d1c58908d52e361a4834312412d46565831f14711e561a38794969b0d241a288aa966b0b241164b29893612845ef4adb866e0d044ed4abf87122f32531c31514c52af63a1852095774e240c6404f809e014c0c649d78e4a06324ddc463096525662f08c5a924f144c430490d83c223561b484e10ac2139a464c1430f4922de05982be90fb17844d4487586422aa2437cddb281921b68ba92c490c31d1c9ce485f898a138a225c44b088a43ca42cc895068625c242bc5e3168504a61aa8128903b0d5440e40d982b603640ac41e3816a02fc0f1485386820d0c4504849a48a2e8a408c8110025210e4f7833b164d20fe19f9292907727c419d8b28906b0d1c8e647db863e2a3a285c50b0fb60cf41a489d6906305640ae8047200120b625390a490530554849847c90430b3c87b93bd061120760e683689033116c078ccb101e212e240ac90f144202245e846f181661bc2028c0510319202e1a188d4900f267c3fac321154d1fc60a4830c825304ec1834115825204523f6c7e508f211dc1c987468fcb11742898747072a11fa2d1c4f50b4613cc3a384788fb70d0c2854125823604920f8c45b03e119be0eb866e8fa31f445c54115822a00ba16bc2d7271d1f4e26184b30ee640941ee923683e316dc94181f08f7f472c54647bb8bc2312a3cac459020a249c236451d859e40e428e82e88f072e7418f8aa08efb4bb418a8ae885db129c176477186924e9233bc1db236e19dca04476d86324aa20fdc1fb04fd1d862d78ee687330acc0604049824201241cc475b824244b23abc12120711d3e0f5802e85570aac06046e38dc61d3a092c125001d1d4630e8f388397057c0ad81cb027d07d62d181f48e9b06bc96a44af8cba046c25381d709c212bc0c3401380263772231c01308c5186e009861a8e8f004c4184677802619da176c01305d91d0e0098e0286db004c1b6473b802641e2389c0130e251ce60098f4e8013004c004400f8026003a397c01326c11cae00991da8e53004c96547258026480a391c01326dd1c6e00993508893004c224470780264d32361c01326311ad600990c08d4b004c8a34671802640822b5c013201d158600990e88aa3004c811451d80261c1a060c013018100be009802e8a27004c7f74331a02614a211dc3910ead088e1008e5a82af0e440ab81128393152480e41798b720b3c22f417787221d440abc5810b0646b427c4113a4da4702069c0ff225902ee05d8e5a817b152404d829a8177379436a40b180264cba034d1c323fe48c2010c39308ed007e00981230225007612193308027004c3fa801c8027004c45b801d02f2004c301814f05dd004e00e87f502f200743fa823b097a21bc05d84a900421efc03480130bb2167c1114013803a1584009801f0a6237c2034c857017a02c441d8453087a216417b8dcb02ad019e1dc8f5a804300743fa80bb0952007411d886f0b6a1f4c71a882d00d2019c0108013073a21840ab838d24f902ee00e87f510ae080431792e502ee03fc421882d10da21848af915880cb13c48eb4063806a144200ec87d0176215c00e81c90e8e12642df85d50dfa1ab403180ff0ce21caa031c87d01760074032806301a612b40ad41c9817621f41988267039215ac2a8851d0a25154605d848f103205dc0bc451d8a3a1bf42d686710aa21c922b5c0bb0ad5072619882670ac20aa405d887d0392) (ReplayFast.packedGroup 6 0x2f2466e93a3023a20bc38d46f58dea1dc4566849f0e191dc619b83230d2633744a0470d96462b3a37acac906860c8c4638cdd128d0a6665e80110bc216b42f98fe70baa0a6437e89c5205d1b0e008894711d22bb22f9c5bf0ba2259447492e08a8322a451983471185088e2a085ad0bc2004411186930e221bfc36185f30be300442e886050be223a43868b068be7150400886c30be60c8c2f082230d261744914820105de03fc5748011208a22240d488e9128d1b0e2d685e10022150411186930e221bfc2e881210d8618144748b07254a1c32361d22904024792349c8c113e517ce5668ac7159e05dc56442238a8200442f085ad0232088c2f986f30cb20c8c9a2820124522b044a68bc926fa27322f9c0110446150419b89c519ba0c8c4a045f1a4d22baa2a0c541002217842d685f10e221bfc18f8a3925b648922f8c33f148915060088223958e2b3c5668acb259e1264111438f8dfa1bfc1c2c6cd07a1004618c801086df02bc161401180222eb21a5c4f90b1a11c2166c4950225020e041807f053508d688289c683a70e0c371409183a60242111c38b17c5004618c801083cb126c59c40d1870644ba027c0af0581004602785e10b82174400881e501a22e143028b7708b212544748b9d0f1a411416293a310a5034618d81e50022013c2e085d10b5a034411a8223059a1bf42ea849512ca27ac5c588e9050a2bda111c4eb06361704111423589d617842e885ad046a0b3437e85d5092a25949d1880b058a17c492842cd8bc20b3422c880b124108d6275822396e62df44b188e916f2153c1b740d183ca004402785c10cb603441a584eb0bc21b3457382351cb503460f285c10696034400881e50cb6088a1a5c6fd25521752166c4eb0bc21b3437a8e5b058a4502111c4eb0d9a1b7c27c838304462c8434987e8846b08042e085ad08b24fcc37a42238d5a1b342f9823483cb00446e580d0802317042e8801114c64f9c902401194c60c543c8878b0f1e297c02788ad0636034425385e10b8217442d6849b11b63fe42ea838307160e3c1c286fd0df611dc2a086cd0fca088c0f282cd0ee20042111c5e109d613e496185ee82cb178442840d1809e1704068831b06963fa42f085d50dfa1b343e481650d86214c3dc88e082cb3fa42ea86fd0d9a088c35685e102ca1b0a3e4c5d10c0a1ee44b1434b81a23fa402785c10bc216b42ea86fd0532142c8174299824217445e491e506961812111cb850f722dca0b2cbc901fe1cb47ab40d1809e17047f48315115a175437e85ad2736291a027c22303ae059408c82eb268a46a40c68187009e169c2d2871b22da055406890eb1902028447483db0ee60ec41c082992255059618a82230b82297c531849b0ba24f9c902811b094e059423f465d86ea12ca2f9c4650f722da2278c1d7031a02548b4865d094e1f2423f4235969a2dda111c5c10be64bbc18d82350baa1bf436686ad09e2297411144f18b8217cc18d8843046b17842e885ad16ea2e0c1a9896708b2046417582ef11d20b141008b93172213c494242238bc217042e88235240a2ddc11182ee908717042f992ef0baa1bf436f86cd11ee2cac4218e5b161608049a292c891ef17042f992ef0baa1bf447b89b3170923de2e885f3063627642e092ef0baa1bf435686fb062a17842d6915901fe210c47b8a5a93b348144b18119179227625b4cb77170a4bd45b44b4da49a2d92595c6ad14bb03fc08c831514ba456452f49b396ce49b45b945f39fd217044d985d50dfa17842f941eb83d60baa4d9c5c10baa1bf436f86cd0236174442184eb1ff21ed407e820107064b2405e924d0a81210e2e8884314c62f2430240fd81fa437221dcbb508762f9a495d27f1256081c4d94a5b94be296c0978a5c91530d0c19f88a892132fdc5578bb891e723cc4844135887a04d2590cb2104e627a2592c43d17852c4e1d28c4096173fe42758be304020e0c05e4b0986860d0444f4ae795ce2482460c343066e230251fcb0b160e2c240328af493cf0ebc1be84768ca3153c328813483d7169c0f5466f894e19da0e2c4a70cdd05de24f8176819f033c0e249df86762d3200ec4f50039183601a8dd885ff16b430640f585fe03d2476c45d263d0f462d783d08afb016c82c41a98afa06a21b6c5b906d919ce0658672869f0cdc1a748db89363312193c5b324c507160cb81c485db0944193426f947e2c4a032c5c300c902f605e826f2215072e17688e90092072c89090f7207240fc10080ff11a622944508e5b0da61acc3968ee88397072c4748049168d072e47488ab10e202c401580490ba2236c08c934511da12b413281ca91db04648e2874d06b9236e47482ed0092236c45288d31646228246dc2a911d1234e469833d1a45234e469833b113d229645283490676236a452c9df067a2292474c2ed11d2123c476850b22aa169c88d84a113b123b610d8cdd23ca12847ab480b9ea6202c4f348e985da23a428588e3207e4d1442189c504024ec2474c2ed043633748f288ed1eae23a4591d3e70b06496a4ecc9d913d20cec59049d986820cdc4ec4ae793d60d2447248f789d623da4f9cab9067a230a473c8e7067a2c924f3cf53164523de22c93ad2619238e47189f306762caa471c341066e277a470c9e90692238a44ec89d11c20d244f3489d86820d0c44e48ed91ee)) (q (ReplayFast.packedGroup 6 0x258c409839706e644ac29183f727ca138a409c59f004e0cb433586010cd218ec40989c713ba404c37788a9031e27ce06281c71c291e3607b878d187d276609e86da938f13cc29191ed0701258e3e3852491a7371c0628e3a846b0bf407b88d3039e07740f08bdd095a0d9c8668fa51f0608d477f934b27be2d249408b5491a740244698963238a250402982fd138b256411382bf005a02d4071839d075604224b1c35f01ee0bf48048bdd095a371c16c919912da3dc4178825521062eea3e2c9870f8a2672469c2fd01ee22847b6896d238a25040298959044e0afc01680b522ea4b9a409c1092026146440988a8914316e481c81ad059e173408790d90fee4714450815d0f7a42fc00e81790a45228616785b9035a173481c8145061a433c444c2950bd11fde5ee84ad1f7a371c1e18fdb0fee210e2108c7e85fb258c87b80f70a66222443888ab01620bbc07f82e90566098415480a9039e07840608bdd07522ccc1c188a117e6234c92840a9855222ac159809d04c209ac299824f06be0b64196866b0c0219a431d90f705d216942d0896d0992471467c80f512ca210c29480a9018a1c5417e496d895a259e56d836892c7099c44448a18bc21f14450841692431aa4177488981ee14ea3e3c37f202e117a0bcc2cf0b7205e41bf9016881705746618f6481ef0d7c3e3868b01ee17642d082e905d6014c6fb871d1fa215542ef878f029e4abc8448891081622247ee9083115122260849013076202d486688a88817014c2aa82d9111209ec20548f184aa3d9c1de8f6e91130b64146840b90264ccc1ce8375115a102c018888890270424809840b102623a2205c25508163dd429e8f68918f09547ba489180da0d72345d009112103de3e380f70a6d199612b82551e520f0c792442b9af235f41da8d7685fb00d4463413992ce3632055c251015503de09c82ef0c0643dc957896505f902ae07b8d651b0a34d40558d6c826335446b18d791af604c46c043a788561f2c12a832d11121994018868b1bde386c1d38e1c8f973c9c1de8f2885fb04e417786030f8e0bf4957442b806a095c05442fd85d216842dc85a50b4e0bf480990f7176e327425d4139924217242ed87c70b721e3c3e591e3255e0bac81c82350b4e16941698f6d027223c42ac85a7085610c425d48f1a1121724294901311e210042f482950a951f2e1b38941023a043c49087c712c602bc05a82af0e86433c113802d22ea1f2a4b3cd89076a362a4b2d08d0ab1258e3e3895b857e256614a912a92830bac07a815492431f1c29b491784aa019e03383c3077a3d62033c0671ec123de0198031000503de69a8d8d0192354c6b28d8b01ee36423e3c78f0f8d071e06581c681530cb4332866b20da180467a806f018a02a47028ded1f96381a475c2f71ad9230e1e183b91d912226196866b0c0233d4428c0c510a1210e6a6832d0cca188442188c3018e071a409c6010cd60cb202bc05500ae0bba3e3c8891fe2093c1af82d911560acc19686670cca19ac303862120da18043e38df70bbe176415488710aaa167c2d0859d013a02c417482eb02a209ec409806d1cbe1cec1c0481391d222a4809881291d3031471c83c31c6d1f1e3e382691123180c0a882ee8f8f22447f882a911d21f1c2a5901c91d301b413390f705de0d7495747c787c222ac15982a9013a093c2008085202602c4016855504ce098417482ef04fe320c0a781450f8e03144288cf50c1a231e01b8e188f8f230c421803d018e25b4046817107ae35ac6b387c71ac5230e6968d3520fe34ba460c0c5115b11d41de8e38915336f46cc853d1b9922461338602911322ac1ce837506ee00ac65848519c220ef470748439a9e35b483f8d608d7f10f435f47a38fee1e8a405cfe31f0a14f47eb44759fa63f0c29e8f7e872711d40f5c39303d51f962a78c1e8f931b5c3554273967609cc50447c5871a490c3dc47bda7ca2774272479184e6282a3c7d3a70956180c8048ae08f1b30246148c4f08b24c0a35fc6bf0ad11e2e9f282fc8ee348d48a18be88edb3fc425580ff04ce0ba487b82c50e5e256458b8c2118a2311c5ff85c709d216bc1c6845920c11cbe3868c0f17d230cc33e8c2a8e370e3497f91d0827301b4803813f02aa04e48fb842103f214a2386c43d0ad21ba4356870d22b2300a386cbe10f0a3052385c891067a256a37acc2b169e178c30246c396ba0cf448b46058b621bcc368838d0be713e42c691a08a2f10e428b45f186d2174e45b835c8a832f2c60a8b1308720e24569451787120e9456944f1823613c224cd1770e861cba14cc5bd0b7e2e1a0d4c1a92089088e2df84992089004696b8cbd0be60a642f0801104462b3c475904506821dc44e64223802232f42f98299044617843b6869303ae04649a28187040245b45338ff88533088c6e58cbf0022088c14c85410bc216b481786fd16a2119e2df92248533129c08d8b510a2e11fa111ccbd002217842d682990446271481787110dfa1b242f887b9197a0a6400885e1044627142d6902f0dfa174456483230d862ba42ea4223853232f411180110bc216b437a871b0c0a2b3457f832309d649443c5894b0e16119c2e993ad274518160088223197a0a6437a871b0ba2127c3c587c50e1a18123c5c5e124524114100858305de03fc346471b95921ef419189470e1b) (ReplayFast.packedGroup 6 0x2b6a0d6c77101ee312448a8c2318022d6c1c684590bc60cf48d04191814e1db425640ab84ce015e02b819101560cb40d690f705d20bbc20582d10a7603b2108d2ab208906b602b8191035a0a3420541ad814e02ac02b903901fe0844053824900ae1dc40c885cd059e06b41af82d9219e2084186817982f2371a124c0ab0a7507e69d0815a8157015c055419180ae02ac0fc90f705d20bbc57082d10a7603b4122819083f307e402b80ab014e14ec3ec839702ca084e9968c5c8423155429d87711fc218443e785d50dfa1ab40b2838308e6300a0fcc05701560a340ae815f03f22b6c85041f98a760a3445040ab8d4e177a02bc48f014e015c87b82e905de0b4407f811d04e2084419a84b1015616842ec830b04920bec4d38985129e263c2e093a8815714ec138805705d20bbc08e90f704220cd425882d105a61c8c0a781450ba212ac1b482bf01c603541748bb70b4e43dc2d085b903f20b44177811d066a1ca41b581fb01fe1694053835f05b214dc10985010f160e9c055427180ae123c1088271014e229417780ff05d20b442d090f70bb2091417d89a7130a21f40d442718a76084402b82e90b42169c87b80a70b7212ac0fc82bf01c60bbc07f82130cca09e43868c4717fe09c4514427997d230ac50b8271871a081c6bb4213932e1c344d2421180ae0bbc108805705d20b442d090f7091e029c2ec87d9048a0bec4d3894f10fa170410942118a76029c25580ff091e316c3868be90d861bd2072d31b0739015e0728057072e0e7401687d9044d039605385b901ca08442e884ad238a07844a082e712b20afc05a80e302120ec422f85cd16320c6c4d44213a08a23cc19e870b06362b0a108c201014e08446118c010e363122108c0e5014e12ac0eec71d0bb2168417580ff0e5e316a072c0e50a7614dc2e482110be2077415f4211a0720b3c9de81450619071e14a901c82cb3ef46e393910786397c7ed413187863ffc7ed40cb9b2e363c6ae87fb1b4102c67ae83b91ec5029e06580a702624024177811d21ee036c03a824f02a2050c2e8835f05b2097c154827d046a09e45ee40a7819602c417490f705a204c405381cb049a09b2053c0cb0ba202c487b82ef05d20b4409880a701db07840a7910302822f7477f8ed91b8e3d1412b8367048a3e948548f70814f0bbc08e82e905a243dc2e8835f048a029c17d8191072e0b8420d91c51e3e38dc6d78bb70e4e3bea053c2ef023a0ba416882d3058a43dc2e885ad06be16e416c824505f6064426491c522561f6407a812d176e0cd48838729016a0354071836b278a166c97083b102120e0c3f188a908ea230405388ad077a17f40b293d71f023dbc77e80ed0c5906465ee84ad1b8e3c847a28f7115b618347d285fb20da1f7a098c0f70195029e0c881c7006a079c1088641026217f4053806e838f071c17b8ea3077a3a820e3c325200619ac70b8601018906460c887cb006a04c4108821304e210341eb87271c4104c632186410c7a17f40e38850815702ac098417985e209ec1818f7104aa2eea058c0cb0ba20d7c16c80f702f2073c0ee81e117ba12b4146824f0396087c10b821b013a234c300866b064a0bc443880b1005604fc76c82f7049a3dc2146c1dd12b505e606580f705b205e4146815d168e371c790824f06be422412d8e3b21061c9c5dd8eff05e245b2146c1790436085c10f80cb0396093c07b85d106be16e416c84ad238a42244a0827b05ce0a341cb90d91fba4ccc89583f709c64f942e788a905e20c94335860111810a362e884ad238a250408782b30396093c07b85b9051a0bb217ec5e90892152a176c5cf0aaa1f1c08485e90a960fbc4548dd3077211d2146c5d1095a47144a0814501ee0d7c16c82f106aa15541468109064a404c33588a90c0223a2146c3250cd61804334863b0992135c39d880b1ba20bb20bcc0cb0b720bf40ae815f140e0b9c029828d238a2b8418290d902f20cb615f80e3214905e657080f7043205e45a39390851b0bf40af8053140e057406580f70ba20d7c16c8bdd1b8e0a3474f90cf1f063dc412a900305e20bcc3258fa4851b281c0af815d019603dc2e88bdd00a60b9c2dc828d1f061fdc1ce90d91fba0dcc7ea832d0a7a1b6c8878fe0865b173432590a085fb032c07b85d1095a47144a08053138903de2e88533039614ea065c0cb05de43dc07b81510f1a09e68e293fd06b908d676c8f7105ee2eea07bc0cb21ee03dc177811d01fe0ba416882fd046a073c0ee81e1029e2f7413c826d10e242f4394824d0752276472a42799e8a371c12b87c4846b0d7c06590f701ee0bbc08e82e905a20bf416c8235049e09b419682b3055209e4334866b049a027431d860112da093c2d285a106be13248e2835d211a259496c818f20260bb64f988a8846b43dc17780ff05d20b441af82d9046a2b8456d8bdd1f4a09147a282ed1ee108d6247824505f61f12065c2fd01ee0d7c2dc8235049e087c10b821b0f1a0acc8e281e1013a402412d894104f60b9c08780cb15c2057418287bd221a1e843088f231c7a37343938f008f43271c279896281970d7c0f091c51282132416c824f065a19a431d82fd01ee051440986110aaa3c8c76f8dcd01961e82409c1e1238a250408782b3013a0bf44e382fd1025271e80b83ab0ab2148a409c4c9049e0d7c2dc82d909e6))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c21d89f904e64de428587110bca1b3c33a8a3f1742312c5ab87ff14410c0e9bc80530022142c17f86110dda317a174c0f1060607f6029801101e2372c17f936503fa372c17f93790a161c4435786c900224d941748201069b48a462e42e985fe0bbc17480ff058a0fbc1d34303895640320fdd3650942394a08ac3dd202903c61e980f1254e04541e9834d189a014c4fc88ab01e207ec806855526f2142c1ab830304f609cc61885e50cea27bc24e847b1f4d0c0e17782e9021e0b44181434d822a014c1e981fb201a117c28593790b5e179433a87110d5e1b2417780ff069a0fbe1c6834a83f704541e983ef189a014c4fc8ff126f2142c1ab81fb04f612c20fdc11507a60fbc626805313f23fc49bc850b06ae16e417485a70b4207ec258cc31087a12c4139c5b119c209cc5f744b18aca11ee1738c4a88bf0804285843ba6f216bc38886c922b62ff43dc8c5487df014c28593790b5e179433a8115091e18141a6cb8d15e103c61e9811526f2014c2858357072e11ec10080f11cae4034226834d07de313421d8c310bca19d46e289ee87df16bc38886c9065a456c2758911186624243518bd281e3014c1e983ef13f2117c92a85a105d605442e4859f0a6204541cb835701e2397c6f440f193f20e5c1ab80f087df0f4c22f848f08f60454029850b26f249542e485af0e221b242d082eb01fe08041f740f182f2404c07843efa2b60fbc2678bfc88bf123c23d9259040204549bc80530a160d5c226850908be15542588c4d0876179433a89ef188a15042a788151c6512c628584b0887716c421d8cee89634de42584509a6f227e4258c32d09d640543028dea88f70f4c17485a124aa11d62dc9328869b27e45ac93f50699117e7f883d285970fbc2d787110d9218143c98bbe83fb2d545868c49059607f221bc303105e008c39443d380a60f4c100850b085a31749148c4e87bb0e2c1c68bbc87a70ba41628115085a4be402993650a160bfc1d387110d9231743dc8c4e83fb2d540fe8a1e874f0e9c505411580a60d5c09091e505d6085c2d385a105a610b4823936507a604544768cb107ba421a1e9c3d3130510b60298010881b214c44e815708172c2447043ef8b0e1634274868d17f90f8e1a4834111dd0f5e22a81a887533e6c7bc853d1f4d0e9e60081fd16810d3627484f9155e0e342c28ad9069a2d921bfcf9d1b420ef47c9436b87422062196c5af21150c2e6d083b91f250c1672d915b18a50c0e4178e59005d0bb63fc882b10aa124442042e78a9e3112146d1b1096909e61c88c0484e32afc5f8423597de0e245e5421188f6142446e41f9978a2f6421b8c3c83230ee479e40ed81da06420f5c0b5057d07763d1939082f307740bc83b907863e420eecf891b360ef47c341cb879e072c1e283c11b85072e6d783c71f71032e21c897680a7014c8d980ca80a7046402941ad8ed2049c0f540cb80a6075408c80ca82633ef49c881311b8d05e66ce83b51b3d014e024805282cb0bdc6ab88c3100a356209cc0af057d04de48b842a81eb362c1db8d8881db03b46c683c51eb503b61e383c11b11039609b90fa80af35fc7a083bd1e7d015602a839c80a7015c0e580f500ae16e40728053023a43dc17482d102720ad417482d101ca43dc2d085d901d904e61af82b1056a0da415c8245176e027417d90e7072e106c096cf1f1df638dc3938dae80a7015c07a80e5056a014a072c2eb0b42176406581cf03c212b40d640cb92820da2029c0f500ae03fc029812d039e07840a781410bbe2f74158905702f2466c84180cb01ca0592065c3070fce15441af82d90a02154c291937307461bbc1d4857b0e52032c2a290d1027206420bcc367025b0b9c087805301ea015c1af85b905620da413d82b9025a177c0ae840b198607740bc8bdd03f2443c2ae843109c907e62ef8bdd214a397c109873b08ea0efc454417985b205e20eec305060607742b882350db50776291801d0f8d04b62dc8057025a03d4158857703ba014c271916b03f1077602b80f5056204b498482e700a616e42bb821103ba08d695e851906fd077602b82b101ea014c0ee42118a46138c2168227005a0eaa096c4ad00ae03d438e8df706d20ac4029812d03bb07740fcc0e5021107762dc8576839740241778047056a41420d6d03903f104e6200825502720bdc1f1897b12e6384c4ba41919b1e3d741e18f6a8273095480183250cd618040628e2b078638b2096d08d076103d602b8575225502c60588d8d0776362a058c3bf078e3d82055c0b11b1d02a605482f705e63aca054d15d1ea1029e6c78f63077a3daa02bc057014e0d7c16c868b0152084c8e2900901b643dc17482ef025a200c07a804702a201d4127826b046902a602b868b014e0d7c16c8771095a02ac07b824f01520ba417782d102860aa413f825f046903de80489208157015c1358057124202a68048057814e02a43c7821300ae47140f0894105524de445280ff180606a43028c48815302a402b80a70ee202ac07b90f705d20bbc13682d101fe09340e58915184630042fb8b5a81ef029c3b880ab095a015c054821b1a4203dc3b888a50422317207bc24f06be0b6417883250cd6180484488d2815702a405381dc80cf019c09c40a980ae02ac0c8878f03c203dc054419180ae02ac17780a70322180c0d6424986ce) (q (ReplayFast.packedGroup 6 0x173e00a8725273116f604a937680a3045c02845a592d60c84532459ba08a163e2f091fd222116167f4831f084d15ee2f08c2486db16b41b686fd0baa15fc94e436d8d5a0db214cc5bf0b7a1f6c14c45658ba24d022aec5d1242d154e74482e31e8d142625185088a832ad419c8b608a7b16fc422452f912e277c1a388988a4716b437b90450d66160c23592111511146616a868e8a17129c59642cb82a20b2a284c49b182513ee46888b2899f22c49cd8a4a8963128423a447b863628d223ac475068e0d1444f4475936e0d24458446995620d1c9518ab0888f0d241a389b488774aec54f443784d62b42213c4a32641023e064808e87c71b9406243dda5520c7c69543ad96960e945ac439382be056c0d3813e86db2e8c817430b803e0c164c4849513250bfe18b8bb28477268c4c4897d0476264a173c30d028a40e2170c46306d90b16266913e84bb371c6a38e3a843f171411891571c9d034e446833d12ad007e06980531bc6007a10bc30b11de0cf459740d381a6007c1738df704ba0bfc06941ad8892100a069c3ad0726034c00f912105c20b1410b821f086e15140d640d3858a080406986110aaa014c00f91210a1614cc69392f90e221b241828c4e85c30eb417043d3a43643fc0c443ada07e007a1d3c43916490b8600f82e10b960b9c1d382c485c3034c00f912107264be4029850b058a080417043a7a6160bfe2e582cf061a051481a42e185fe1bcc17086d11e2e456c627439382420b9a13cc27917b10dee60e8bfb092230d21bbca2b24a2287a185c343066e2372069c0d32242007a15bc0150615097612e90f6835b4a5c15b81ac86670c340a1826c8617009c1ce93948607486c81b84b481a7007c3ab8b4701a50b9e81c801e85a3178c2c48b3704e62d0a069c01f0eae034a162d0f7003d034e00f903f003e0b3c0298ddd00a6142c00f87cf0baa1bf42d686cd205e161c2f185e10f7613ec59e820101a61152142c3a1165908d61f1823513ed09fe8a4916b223908d61f1823484e70e4490091c284c70e448f5416782ce0302129c3c7077e3f7c1d68fd2843710849e941f388f2167c99241ad888e101c7ee8b1a8317462472f857a82c3069c33c40fd82c203f4185417987da0e820b0cf871b360efc7c54127a69e3d9207ec3c5076e367204fce9705ee3c2a00fc01f013e04649a281d7030e45b41328154803f027c00f821b055a014c04f821b06060b9c0b0801126ca4de4013817907060dcc1bb83d30316049c23c839301f905e6029801106ae094c1819365189e0e9c60441618436014c04f85310a5a3374008937902c205e41c181ad03170bfc6278c591b6e0e040f94179843605842a2809f005a337402982e704fe004413985310a5a0d5c2dc8253189e062c604838d20e60ffc1bd8f8702f20a1428182631e99062e7c78f7b071a117a0b0c02d013e086c66e805304fe0044139853105a20e5c09380fd85d6062c1628161189e2d8c07e86cb06660e065988a3085a300441ab8253189e0f749a98f76850b20ec9288c5284e7014c298801126c9086e01682e700a6027c1688381043610ec1398383050a109c2348470884f0d5c7d4427385ce027c21d8381084e09ca238c47b189909ce0298357002209cc92b9154884f027c12982e705a200b410d843b0702014c4fc85af1ca62d649bc838d1f8236dc21381f288d34de4213858f2029117e6008791168110ee04f82672689086e10d8de4850b27e42d78b5926f227946db86d1087616bc379828511c510ee9bc89e10de50e061738381013e014c00883571fe24d941e9837304a62f742568fa487a739548aa438185a2027c02982e700220d5c297936507020f4c1b9910b04a62f742568237189e0ea47c5838d18010e06029809f05ce0b44008852f26ca0d5c2dc8381035a0dd48958ff507ee08dc62f8bdd095a0ea47ce843d18710e06279801b004e00b41ed8463070109c61c68270884f2784471854f1075018603085dc803f205c00f43d3810a0dec00f42e785ce20dc1e943ef8de6105c8d086d108d10f4e02982e70fb245d416043a7871a3e32181c06124a90ba605a855a85cf0b442dc850c85c34be480a8c4e85a3027c66e847485974e24960427ba7f24fea138cc0723b2300a0efc07303be057211ac343114d083e6f0820f1f720eec7d7420f87820edc7e4416582ca019a078c0e30581027e07887d9013d07ee6d18f9f077a3e5a0f4d0fd02b9027e078821b03d2180c02980f1043647945e480ff274616840f49255041e3fc40fd844d072e0b4c2d3835702a205e40a8814f01fe0a0c1279013076202d404f848f03f60e5c1ab8c6104e207ec2aa844d072e0d5c11a827a84e3366c7178ef51a8d08d69bc82cb046a0b9c13842cb85960e347ab427b9b4a3e3c1e18fa0841f12ac30141fb8bf227e47298b590b5e0e346db86d30d921acc2398471093a1624388834311cd07a607887d901e20ab40788bc901fe086c8f2805306ae0e5c0fd8011269207a429986110aaa3f020f4d3a305a2086c45582d90a023cbc141824f05c20a047178f77007607a4107863f0c8241b42fe87c1018a3d344018d9a84e714cc21341fda2661ba20fdc9f926ca394c0fd838d08e61ac435986d10e0a17542c084f881e303c413981fd0956395a139c0f11b96014c17483030956180c100827b0a16) (ReplayFast.packedGroup 6 0x4c1c184ff0da21c0c36d40918236024228fc2a90b1d09ce044820104e6484c45a88bb0a3e234448042738112080490f82732451163e00f858f0b370f7436d86fd0b5e1bbc8c9859a8ddf1ddc8c346db975647520abc01f07ba0224100849502ae1b6a370c86d23da10020abc157230d1b6e1ee92128b1f007c33285cd0a5a0904345812f094e008416a80b7017215641ac83ab001614a216ac4a700420b541ac90ff0276090492f815d00e21c1a16ac2410d024d0c16a8860825f161468e858f025e16bc8218baa8d1f16dc22d882f0f6e1d1c3a7468b803e0b4468e8675811208042c292128ccb174404cc2ad0a65016604c811f072a016232fc65f063e2a6c54886f91509197e5cb8b7d0df22e2a2cec7030bea1bf43668b790b3a2df2321ca85150616760e98db6859b007c14c85650baa1bf418f89b317020b345b84473a7261dcc060434985c611ca19ed15b1172484a131c01f1a3a0cf41a4831f04c507fe2cf859d08ee07fc1c186e0812f0e7402a80968b9f020401380b90b9e4e520e0c0c70381173e2e7839c8c7f05440a991688c6b1b6c098871711a518b6029843b88760aa437745238e22197c19644cf8cca111c1a284ce887710ec13d811b03aa061c8b68159091e477406885d50dfa1b345f184ff15620c544e7443b8e1610ec13d8677091e44a40ed91b9036e409421993172302488a21dc52326f210ec09193a50dfa17542c192ab260619d21fec11b258e0ff4897400da72e00248f6800c8b83045c04b45ad90de0c849754591805a48522c0c5e31135109e3458bd684f70044029827b062a160469587b10d4a109a2c0c27b062a170452c8635117d09ee13d8fe70dde291446783470552160213dc6ef0fae09ec352890d15e2123c2504581948a4f444ea44a3894e128a291c5d10ef9128e596922710590c9e274832686332e6c1a1890484f70aa429740dda0ca4dfa044c08904f6007c06e8323133d09ee06e9327011302245d080dd81ba43dc13d42cd8b7e0b3213dc0891a3a0c6413d44a1871a0db224ac42d063e2d9423d8b66885b29bc23d8a7084f7022413d833d96e20c7c53d427b81ba0cf4216831f0eb609ec54a442d811209ec5c7433d867a037404490f70c5a48621a4ca891a56148a19ec089003e0f7427d4263803e098c13d8b7284c716b4291849514be23941318b86863343dc06ec08901ba258213dc49b09f503a60748315179d03a652f83191471037604485d1003e184a044c27b21ee03743fa8089133e037613d80dd01d243dc1908349067a29621a4c27b21ee03a419088be81d309ec06e80890d1a43dc49f40dd84f643dc1a4832114f60f5c06e827b21ee0d2419080e922222a6c2d6933c81d30ac40744349811225f41a483d7894613ea1a4c0dd0112266a074c08901ba09ec07490f7153e128c6d9921284f7022421686ee81d30c8407484a31335022606e8089121e007c553834718622d5c2f182231835022613d80dd07ae02241a443d7803e09ce213834709462412044c2a901ba09ec2478273003e109c2518a1b0112082c2c390848743082c9584089920a0d1c50d820b01120cb4643871f22990d262518bc684f709ec8b2827b003e22fc1a482a9138509ee154827b09f64f44502427b803e13ec53d427384e603742e8827b04e60e8491c83a104e6243c5fa810507ad0e86139801f154d09ce06e92f10741098e2748263020a09ca1d0c4a10b020d1c1d088f48b03484c27d8bbf05c60f5a291c39106d913ee1c5838f0baa15fc38444cfa426082c33244a1803e0374223ca9f151205dc53d43a182ae23ea06ec2d101b904be8ea88bf14b2293c37e40e98f86484a06ec0dd01d243dc09783a106421a342e8853b072e106c6808b470a450e86553836b894213ec2df85ad1a56175437e8777099d04be06e82d1025e0c844cf80dd05a204bc19082b1083622544af87c3168e2cd44c442d1894e0e84285412f81d243dc55380e921ee0374158893f152a270c53d8a89025e47fc39b40dd85520ad407490f70a5e03741688bd10c5a2fd2168c0e9056a037422382a921ee14bc5a382d10b0215fc2df832d0416284a06ec82d2062129c21180dd06d61d2a223c2a901d243dc2978447094334ac2d6868f23a90b4682292130b0e0b8c168447b871a18fa223ca810c5a29ca074c0e9088e0124377444780a603a423d844706420d1c18a8884888f03a4258892f088e12840ab44b1a51a24d223dc0e908f60c8418a89450c5a251a23dc0e9125e18b4223c47b125903a638680e903c2129c41690310846037409340e9803e0aa42c880e908ea12c432181570b82111c46246438962190c8e045918e4a0c542c88aeb0c5a2b7a2c8c725062a2bc41548725062a2b9446789d50722041410585910c491c9600f8a890c5a29ea38ed23914a109ce2c482728d1f1bf41c784cf07221a3a328c651249a29d206ec0dd08a11c36216870b856a1bbe37793148deb1d9419087b08ddf0c8418d8a44843f13a410f451989ea1462010c45d00411bb696889d68dcb16d46f346cf92722dba361c7b51b6e3152351c47d00b22042347c8af27362922346c3470672221a345cc3b02ee300a0b3d1b70fa6059a33ac5c115e1199650d8a0502ee2832321c77708e918fe25092f683cb12840f2462d89420e241b64603a3f22a0a2fbc7231375))) (q (q (ReplayFast.packedGroup 6 0x44e0eb811b15760712006c757001a16140898299056e044c14c85850016022408d85d502be1bf441f86cd22b62abc16f92dc82271614005811304024b24909411380161744044816726ae1b3c089838b11b6150a0b3c11b0a5a090413682cb03e5057e2ea80d1071d044e2e8899907ae1b3a041c2410b9a059a006c00b0ba200342c2808302be26649ab85bf0225057e2e6824105ae05dc0b3815f03a601440a48dd7060d074e832811b0b9a1d0c1cd861d0a5217dc160843101aa1bb20afc11b2236057c6eb934282ef046c9c482cb031a446c0a38ff282cf046c945847f0b4e1fc42d482c0810748bc33a400d80160a642c285d50dfa1b340e9811b058240142d4400b8016014c00590f70122007c00682010105024600f86a281070c2c7fc90c70e1500360068dcb00150036005805300161f64005801f21ee080481f90390242109c9148f57063221640bb832316e1002e005800d055207841b482af06aa020c0488229011246dc0ab8297052205cc28c8167022e118a114c2af1fee11ca048c00b001a0aa40f0836906aa0abc10085910b1e0a5414986a50262055c1b583210d1a48a428f40838016003415482b103c20da41aa80910106022433b91b709e2123c39587cf0baa1bf438186cd0bea130c81284330ad2090c28a8db681070244005800d055207841b483550a92020c46a872b0892123c3e784e30baa10a437e86a10d9a0e0c3da851e8123002c00681e106d20d5415782a90b22163c14a82930d4a04c404881578bd216640b341318892477c203409184760daa006c00d02ae0cc400582b1026208fc2e8801d0b5a12b41148549012108a62e884ad0b5a0e5c2268fbd1fb6106c28a8321087210b2048cd1f0bd100760ea91a70b6e23fc963811b0122025414785190a26004c41493c30736126430e83011e7100360058157047e04c412e858f0b220cc40ea82b10b5a0abc13985c10452003400e427384ba0cc415885d121c6113486d84ad079d097614992c6835b43ac03a804b080d04c619885d104ba04c40d6808884c7095c1f1413182ae09742d683310ba2164425691df201204c212ec5b71fea09ca11dc321047508fe0ab800b056208fc4d683211569090e43a89a0847f1f3c28485d50e0617d42b1823f0a9e147a11fcaad0642268a0abc2a9001504ee3599274825f173425380210b464afc12187ec8017002c2ae41138baa1c1436387030bea1bf42e886cf0e024cfc15d82df06c6293453440bd87461232005c2ad017a173412082d70662044c00581d7235213c409785c10e862c0c8098715221504be005811309e20e5c097821d00e216f2097c0bd0226002c8d485cd04820b5c1988743157a2c0c21787090555002e08980bd0b3604bc1208331094e008416a938b016e0d64005412f8d16055a089c0bd0b9a090416b83310ba204bc08985490136304409d81ad895a1b947fa413b8b9a07d4945812502c608fa089c12f017a0cc437c85cd04820b5c0fa938302364a2c83281130cba09b2089c5b70c361d4438940bd8aba0ab405e826302264d5c278847a822702f413181d702da0cc4141824f09e20f740898549013645a408684470402167409d863f1df21e249c0413b83ae170412791a902da3ef412e878904be1c8c09d81ac822702f413184f107ba0a6433286db0dfa1b346db85cf0226180a131c299017a0cc413193570936175437e86ad067a16941d285ef24320e3422045ef894e008432745a58b4a0c7c1918936867b022415bc2010e19098e14c80bd06620a0c127826307c2152419e807f010a0adc9ca8403094e0e0c21984eb093638ec2ea83e30f0d13ae3cd87fc867b098c14c833d07ba1b6c37e86cd09d616761c6931289d736dc45c8690888f0a648639312867b0cf402cc21d00b10cf619880bd094e00841d78927047a0854136855505b60e0c19e849b11b64614424433d97121ed436686e90fa21f942b142db88ee232423f426384c60b4405ec0bd0ab90b3616f8aa883a70cf404440bd855a0b6c05e85650532175437e87030bea0b342a4809b0cbe111c0e99132888f1c0c2fa86fd0d9a167418f8642859b0b3422342db817a159419885d10b5e1b6c37e84ad1a42347481740bd825e0ab408d82990b0a175437e87030df61b3436f86dd0bea491c2f084eb1cb61ed41008383017a16bc1c1838b09ee11f422b85ef05b62ac43288a768e1b175437e86cd22b60aec2e7405980e2016219ec2010679173e5b58a748663173c32d83308e172dec191898486174aa4191830a861b413c18646a38b7e2e3c191899288f711ec90c43318662173c158855c8b9f0cc42e8853a8b1f009400a82288a3f47ec558433185520ab42e8858f0a3e15244fa85cf003e0f741e981d722d204342e0809b0a66173412087430276003419881ac87a727d4135809b07c2093c14184ad1fea323c1f18c78827704ec1e983068b1f0aa428f801f0b1e13c41ee86a28e1304ec18387a50605163e2c786f9803e1614351c6db0dfa125493693128ccb0e2c24a458f8ba21994296801f0b0a090428f85af02364e0c2c7865d0db63ff437e8291052e1b340c686a303720e0c27f84f90f6a161c558831f172a0b7c5b693071751197612080712706046c89a814b24be0c1c3d28707206e197494546ef823604ec3a683068b1f007c1008215043a) (ReplayFast.packedGroup 6 0x2462d786f30da2456c0f78aaa80a30034005801f01220374052810900a2042c48d8c3f14622f6c10083e880a348bc027809900a10426088811f048214b43a18b032026206206ec0910016003400f922f0212037204cc5af0de61b44027915b01320e2c50140dda25e0e0c06e871f009e042e48d8ab714620e845ed41098b9a090416b852d0b6e007c0f8826d00e2143455e41018a66007c9178101009e0e0c8a68151058202d41d88108820326fc668404f8b5e013c8f58a248133082c27b879314f102462a58ffc8027116c146400d801a0aa400689f5001a024410a821d0a26046c00993c30e724c142db800b01320ab422685330c2215543878fdf1fb238f45e283e517b1026608d821d042a004c1cd861d06f2144c88d93c30b6e173412085290e1e063413a85f681234b7c006811b003e002c0488099055a2adc2aa86110aa5024608d9249226a16dc12083590bd20c1c0a4829703190036048800d0b6e0ff42f44091801a4b1c1598083a32e116c945400d801a020c0058091146102ee2d38ff3270e1a0205bc23d02bd024625493050fda08f437783592685020e08d800d003e002c89a912f09520e0c1c092f9010604940274083823644d4254800b001a4be41c0912f070646fc08d9135095205b4232824f00160bc404185330aaa18447a38e890416083408583290cda187a027c5af256e47ac555400fa5f2003a006c00b009e003408d9135095228c2027c01f02360374897400d8016013c006405187162f52027d25d003e29ac08d85af225e0e0c97c91eb256e059c555400d803e046c2d79135225e12a41c18a6b25f24adc5598bc5227d002e005800d009e0054012822721ee1bd2027c0510016003400f804f0ba202dc04882130efe34ac0f2820b017502de00a8025003e08ac8db80891c120784011809102561dd40c284330ad21bac37f853d0ba902468db80850a1501460b492f102d20034005801f009e0d7c12782f10202007c04080b9016e075433884ce809f002c006801f00a20054012822b23520224704804e80a3007c006805102d21dec24f801f02d2002c0d48091022506a6006801f02d21dec27585bf0baa1bf4356872d01fe4b420b4ccad00190146400879e801f4adc558400d801a014c0b4800d001e002c0d482250112128c0288d2b06420c12028c00d001e05a400581a9044a02242518050835300340b481e10352123c27084c3098a0e620d4c169001600340078179049e0d7c0d44179905a129c8a681791659074e10581ee83530bc4080c52f2426074c54487af0f56270c19288bf14b20db410682030cce178c1c385eb020206a20e9c1dd242505a6284800f001614bc0b4852f03a6286c50982230bc228b2007c00d001607b400786a50cee123c02841f381c6030422282be80a301445448a95127e0e342df8dab211d014619087c31312264c1c6805083df16bc29141ed801a002c007912906aa0acc06082b50fa6130c2cc82fd2049003e00792f10016003c091921302d207760e982e31426283422a873e82d32a7c54a8a590bc6088a007c00b001a1a9400740518b7e423a007c50903aa046c0c392c70b6e44bc9248169070601441f9911d0de2131c86591970862003c20a87cf25121b0a0e9c34527a1071600f856c8227002c2b281128123159418f922f012105de36686ad2419044e96492131dc202462508a88801b00340898091207e05dc954801f0016175437e81c512e105de006801f022605dc191830482ef002c006801f207e0c8c440809102ed07160e2820724261ddc20541c58eee27a20bbc87d2089044e3ab800d801a0f7436d91e126250036089800d025f16dc873411382264d5c2df8177001a002c2e8853b0936071409785ef074a16920e2c5d50e0617d491785d11332074c49592128227093c005800d0ba2044c25387ed047a0b542998073040207bc0e2933900420ebc2e885330532002c17885d51ee23e0c37e90ad0d9a41b427f85fb07060b6c31a41c5801a129c1008021075e1744299800b02ee48bc90981dd070607120eec2db03b9071627f86cd0dd20c7c558933b09361ecc547407384da01cc16041138b0a08a414c85d50dfa1b342e885330016044c0f9800b02ee48bc13f81ed0416299453081c514bd07b64f889eb13da07161d28d110445044e2c282990baa1c0c2fa86dd0dfa1b340e281ed04021744299811309d236dc1d283830a0e4534897822f02a209b2114c177001a07d62e6824105ae1a3a0bbc00b0ba212bc2c2817726ae16fc0fa892b1ff2185a0fac4af0b0a4d5c19185bf0236034448e869082ef00340bb800b024a12bc2c2829903ea046c06841f58baa1bf43668db7107e1a42092c11b11da1734120852d03ea4e2c16b84f5024905de0bb855c83a70c7c191917d127505de25785850016074c14c85d50dfa1b340bb81f3a426456c41f41eda2b6044a0bbc4af023603440bb41d38016020c00641c58fa20c7c1a8856882ef003400580830532175437e87030d9a17d46db811313e2082c5324113863e2a648be8aa88107046c47685cd010609041ca87071bb61a02006c00b001a044c81f830b0112080420692128227003400583dd092a4b2427d400d801600342538113003e1d6c090931d08fd044e006800b0226022425380dd08ee11fc22e874703da057e9a193870f49)) (q (ReplayFast.packedGroup 6 0xe3418e91d10d621b446ea8ba6824b05dc0008779024905de0ff82b1020100063bc81ff2052172c2ed848f041a0034178893f071a05dc34b86b90db2264c4d18459074a170c24484e91fca0f2c24686290a0e130421f82a5000108464c981091351048e24e8122824b2a2418e8b808227044c092420d801a26220ffc779001a40d4247815f03fe2fb454f8c130407082438d41ff92ae260449985e30419057e81a848f03fe057c1018ab50a8208240f2420d86721812101d035091e048a0afca890412057c19c8b4283ff00344d6800d012226220eec113234104be53f831d16e904968d0858d0ec1048e1c68785087a1a5c9f583cc821716bc09241018202172c08585da82230694358410b859e172c0e282e68203048c0888779040640a42e585db091e003410681ff02160c742d781dd06820404544410b825e2e041c6871b14be2e1c1a2810a841b24742d781011311080e00682bc83ff07fc18e8a8b0e3629fa0ffcb750e362e0a0eec9b90e3626da097c9e90e3627aa091c5cb206a123c823812f00a6077409181e58b5e04020eec053164e057e9148c02825f014c088c00d1b6904061c68124810b24140828bec80cf094403340738016079202cc66122b5003600f800d010a1d9c1548085003e00343b38733001634748d4938300e604041c680588203202419f87a8810b02149d3800d014b002c43f4085801a02bc05c811124ba114c00580a5010a01fc0138015003e04bc0ff839d0802057c080881b0cfa20ca080c1dd0fba178c21e810082bf208c426800f02bd07fe3bc8110825f1e9c434883d0fd613a42f182c9195a209c1c681f48223003400580a510d6007c3d487ef1082170c27485af0bc632b441582ed0221029620c887e801b007c00580a5274e003409782a903d904be005801f014a4e9c097800c830b0e342d78da7030a28c20fac49302cd07c62d790150e220b8c36486af069504d6274813482131164249925a801b002c00680a5274e302497c8da70c09029605281090552007c09141ed83ca270419d8a5683cb0d1419c89e283530e340d4416383aa170208fc4591069042605282a9001a007c084811f02c607761c6815e823f007c5448bfd141a0376105915b0da20372084c00d0016007c2d78ff117ba302497c87110d5e47441c68a9325f20422027c44d072e12b402740a58016007c08f80a524ba0ab453541858416049208fc185071a047a0d4c4e90d29066604d83d302763f320c2c00d014a047c92e801f00162f7497c8109156d047e00680a524ba047a097cab7067e2eca052c00d014a04bc1c6801f00e504d6105832c825f0294006812f071a2fb421e8857020104be052838d001a301a032c0650269044622c82dd0e7d02de30d812e814b044400680b7003e061420c80a4830b007c52a4111816e044420c815f030a08cc2f1867d168906166068493203e18140b4c6b10b0e3b920b3c4590b86164a0b1c1630cfa304a0b1ca99181a2854105871a82bf16bc08987110d5e1bcc36884f90b1a49d209dd01302c61012097c26d00e21d0c55e92bf0a4a04f41b9865482230034088812f17da10f45fe8be51b6e125c9888fe4825f2fe4274801f150a13e4368903b167d04a621e92b28223106405b40dda0762d0a05bc00d003e002c08880b701ba024454e833f173104961f785870b1246b427e411f80163022088c00d0016044461f800d0b5e044c37986d117ba17ca089c5870b1218dc93a4111a4a23002085c49d021236dc2c4813b0da504262d7841705c60fba080c5af227d03765bf833f150d02de5d7833f15650196373806480b3016420c801f014b01cc052867d0122304a052c01f01222e4c19f8a98812310f43c2874080e72e0419f8a8880b3106400f88d913b6124c71286b10da21c6c6db82cc80a344cc3a0404fa6922f740fc8fb480433ccc79a83bd0855003e1c58b00801b0034253800f002719dc0bc400f802604bc0074013801a002c009804f00b2129c01087070fda08f410a93a705aa15543088533075e3f4c7f0826d016e4e74048814303fe3b7c2428c22809f003400984a709e20a12009c00d0016003c25387ed047a4e9c16a853300e6099429984a708b61dcc8a6855b0c223f841298dcc801f003425782d0801b014415a80510552013c005824f05e201441af832b0cce1a7c00680130ef2003c2aa861107c21de4299827f1fa6104c7ec83db07b21d1c11e81290731003e088811f0ef21d0c10882410b9a003c94c80a4801f007c1c1800e814b1b84294901310861002027c051056a0144154800b00a21de412782f106be0cac333869f001a007c00983e111da4be40fa85330aaa18441d78fd3225e104c1c1853f08d2013a009c051001a002c3bc80a50b9a090416b812902d6004a05dc19916c5024608f87470e0e08f4199405180a227d402882ad001602443bc80a58aaa1134299861103f23f7a048c00d01220444347800d0122090405d8285028a0c0c1834091801a024400f800b0ef247c406885af25f247ac62c409180160264006801f23e244bc1c1925118b90146005805124ba007c62e925314610146028800b001a1de40fa80a501fe007c91792f9012208040788100814b116c00f922f226a23b423e84a9075e0e0c299804f1a224dec62c409989524032007d251001e0dda028c77900a1) (ReplayFast.packedGroup 6 0x7c0a28b9f26aa0b0a020c99f0082313a033d0390019009e0068027003a007c027c001133e0254020c3231741009e0068027003e40e408090f6804f00342e5801f207205dc87b401d80a60036000804f001a4e9c033400d809e0004041804f008200040068067000216d481a848f1fea306c3dd8aa716ae2fd45e883390c890036040800d009e01043bc80270039020602780010106013c020800100ce37dc1588536801b013c000808301020032033c807189d00360278001100e02542e58041000240d42479047001a1c743dd81c90dee1acc03380f31815019e0528067013640f2052c85d01370e9c626404f8002013c92e80b681030ac4020404f8082000404d80a501760204000844d17ba013c25681030b7e175437e86ad17ea4bd45e84103872e302c5ef922d178103ce5e192f517cd029605d80810832000405240bb80021de405bc0bb238d020602080810002026e15493a7238d02060008c4d0002010404082a90a92026c09d811501e6040c24b83d3023a12b409085cd0482149416b84f3016d0486000810301e6125c2a48199074a1e0c621411d93ea010208ac001183600046188001083231140328c4a8103000405d8081238d040e3df8c1881e72a5c6174081800202ec3bc80f3185a305c5f88aa31216020422c81050a4e2d4a079c0011862243c60d8aa717422fd421e886681770aa4020c0010176482c00080bb0082004c594930f0f76472482240d181b6424a061d16b22920ebc1be84b2817701049d380948027129c00940a5983631345fa8bd10a2e3112020c041000230c204ac001189d01060008aa70082000460d8a21068a313c3dd822281072e849078aa6810312748b040419bee16d402085750bd101fe875807382a20632020d035091e172c0009047001a4c3c3dd8041189a30c435f8067858a3132020cc3123d23132012c439185900564878aa7020a2fd2006c5b10b662a02005c7230805000600580010149002e00a800b001a40e4087811d0a3a00b4170400d801617340128015059e00340209039038a497c1848141028a112c273404180a60af2005c01500e6196c000800b002a003402080672072048481f8535040201fc8cc85550c22231c8048dcc80ff4be404089a72306261a012c01500fe43dc10c82212072009408782e0804b005487b903901fe0004020800b207e048410092f9042e0092040c96f0686224a03fc06704020004020800b002a40fc11a92290002002c62e40738002005481f800b0082019c10092f9046a0cb42748c5880cf43dc00a404180a60052012c5af065a1c442c684e90d5e2fec1bd846c802b0004006800b0082020400a802300fe1d7c3d4858f04120c744048025236e078439880f9195a04aa020c00100162adc0068001242e0094000800d00164be403382b10d4a0abc041853b00e6010414a815680e70ac410480731355020e01281e100ce0da41aa800100164be400680bb0d4a0ac429d808300821644844829502620452020cccf1fea0102041c20905c625744498991130e1164249852680cf00940f0835f09920004006800b044a4cdc033881d095e07cc27180830127130c2a8408382da14ec0f582bf1e0e0104a1380c30126070c1f08d831c3e18e4018940480cf002c000802503da05e40c28c0880834d241cb8f3a804b003400092170002002c55b80250002003400582b1266e07b41a6402785720ac49638ffd0a8a020a012c0010016009455b401d84ba14ec00e40258082009c01280670016000497c81d5001a02544d58b5f04120ce480a81ef241209e204ac00b0002025419c8b62812b002c006800103aa4be40398209202a07bc07f9169269101ce2d7898712ba0ce42c081f10dd20e0c1c886e312f5019e96388ff012a116c08d8001001a002c23e853b20ca07e422691131d060b8c7a140418002003490b40258002002c01292f90b5e02ec38886af0de61b4402089030aae23e2020c001001602ec00689af0412500c0f740258016000497c8001001601048f781ef004a4052020c001001a002c10489ae804f009c000800b156d009e00682bd004e000403380730016000497c835f001a4cdc17880d11ca205b42d781ef0de60cb480a80410cb213b427784e90206317c3748653051215a4145907d07861824079825882070cac3ac875d130e199c08185ea81a300040058a3080cf009c0058001001a019a05cc105130d019e99b85af03da4be40f792290de619640338289231a117a033ca0b020a229a013c00b00022adc005800103da00341128a31266e14ec66881d3256e009607f80d08003172c2ed80250002014c2e59039028a377c4b440258ef20034000858f017202bc0138015004a37dc03a83ab073a04940af9029048e15e4033813682bf00043bc93a702be206c4198109109d04963a2874902121d4a000d3a7000104062e590290bb6051409240018b96176c080800121ee14740169039023a043c2e5800d028a0b840924177824a051429b85dc825f12444c44125859e0c32000c1010b9600343bc81ff2052176c247800105620494097838d02ee2a2c54c8111a3a20e942e1811082ef0e3418e8b93170637548ff91d0825f265433e898a824b04bc4c04001824a05dc00081ff0b96176c2479029041a2a541c691d10d622ab41d285c303490836814831d171e)))) (q (q (q (ReplayFast.packedGroup 6 0x29e99983830abe17a410a817d014d08561fb844c82fb0bdc7658d5d074a140c1de817d1835082610493c28427177c87e80aa83e70bdc1268f62833740d410a81e1024d03d605585df206a08540f090fd024d03be81a8afd01560e0c0f28b0f09d213e4369869d01de2c1424b861881df40d43eb890c815707942ed859f206a02ac57e8b0f0cfa03b623b8af08157176c2cf80ab03ca0564317903501da306c274847717ca12741c6924309f103b62af843d092e0e9403280ed1f8a0ebc1d8822b005602fc7b5813f05ee3b42076c3a5092e397c7d68477045e0e3462540ab85b240d42ed81e5062602ac2cf847701da03bc33b81e9132608a444a8493042503be02381e920a103b6609819b186102ae2af81e502b218bc2ef903503e602ac1d783b1005602fc09f815b047a0572055c0ed01ea08fc05582f30a0603f432580ef1ce6290473e423f84c214da07ac0f50156098412540f585ee140c7658d59078a3aea055c0ab01ea0f141df8f5883e718bc2ef806705d2067421281f308a503b6076823f1f9e3efc1dc8dc8847f08fc7d883bf1b6108fe1db83c51b7503b61d78e5f076208ac01580bf01da04fc17b8ec71db60f0476b423d83aa45144bc422b875e00b412641e984d6177a0f2c5db0b3e07cc0f482230c5e08f41158345183e311461b820b092e079423b8bfc847b18bc4d18223206a18bc1898b1483d307a41c1822302b218bc81a823f047a311211fc2230c5e0d14513423d847a1894513423d847a082c513423d8daa198c17282c7162907a615481e8847707544b341e98bbe18bc6698536836b06d42ed859f08ee177c0f081e8846b2c5418989a284570aa451341f3842a40d40f081270bbe09ac0f941b58bb6167c344903521ca06d410a422380a618bc556421583c218bc2ef903509ca188c4b3421383c21cd4568916d0429056631781590bb6168407f82eb04262ab20acc22b042603fc3178159043b244c0828bfc8427084c11185db01fe167c23c8be48427084c72b822301fe176c2cf821d08f22fb4117cc0700ca300a10ec21301fe0872115c0ff2559084e11182130bb6168407f82eb0b3e11e4114c98906262a22111c0ff044604141148159120108a62ed85a101fe0bac0ac84650cfa0052113c459154e1af43e492748447176c2d080ff05d62a5433e8aa6843b10dc2ef41d3a06a07548d5896701b6074a10bc31313590856875884a8427176c2d080ff05d640d4522859f0426233c082847915e1084e07f8159a06a46ac0ea815903660d72009cb470a12004c04d402985522872011c13f0052008c00b8bcc84233164000862d012908364e6862d13a5082601480230fda435209bc001026e2bea103c5bf27cd0816000861283ff00045d24199833215720fcc00111ad07ce25593a709ce138409390011062005c83441f19b4609547aa41a380020d4a0cdc67d17d906560ca800112964bf4499419580024f04566831d147505ee2d9927a82e34ad42b1416b98f6055e68783b919fd043e0ab8a4281d726c4494891f04162532072cdb5133e28841028aa681af06241ea80d7032903260008614818b04641ab81c501924d747a880c51b4205340a180a91d66221408780e502d6009c32d90aa81cb3bdc8d7871919363de2062c0c926ba03fc1ab81c501ca06e40a0910301523acc77b89430d262214837836520321a0c3008631018a05ea072c06b06ae0714064935d1ea20b6478c80e501d6174420e815d221a46ba075c0c926ba0d5c16c81c51ea23c640728e31018a180433580eb01520ca2075d35d06ae38c488691af1a8e0a0c85590e481cb422494c8f310506039430640c986ae0714064819b02e207cc0a080ea82e307141ab819b03e2032408c81b90bf2068c6c782571e5642240ae8e27221a05c477841a384a20bcc12a8ab91afe420c6cb832f1ad244340ae419b81920d5c0e2814301d702a456b40c98d520d5c0e281f106c2043c0f9814102320d840f98e65019203ac87a8f7081d7095487a8dc681930d840f980df01d6094412a8d7f1ad2371c84481a3019234f2075c36103e6037c18b8f6b1b1e3bc475580cd00b601e40cd906f1ee241dc0d1829f1ee503260cd8079062e0a8c12a8dc91aba36fc20880eb019241c20f9cf1104aa35ca0f8cf5104aa36820f7cb1d162a153c58c41d985fe2c7a0e9c075002e011c3258158838b07140fb8ad4838b18bc125419587f6065489d41a5992e17a20ccc001087612c20c2c49301d105e6189817780022c7a0afc3ed00fa1134832839727861f8c8a540b1800246e200ec37f016200720abc8cd020a2bba027c04f07d504de1908a3882630c4c18d8a928257264418a893081d300040748a9325e62bea090c1d502420da4000908c824b175c28d4121a35606dc09040b1878e0efc7c840a78162029a090d117073104760ec80c0822b08946678103924a040c55293371381040e4ce8aa5143d040625587810bbe172429b40f3895619da02bc05727de0f1c1dd8d7881771ad414d40b7800202963168010813700040084095800209ba041d0131cbe4ccc1ff40818416081c521801f12a1019e2879188809f12043d6402781660b0a00ecd9d0776367a006c99f04222622000c00d0002218a006c00d003e007401380670a56013a033c00d003e00740278027001a019c00e85cd0bb6) (ReplayFast.packedGroup 6 0x6b61db83b9050616d42db9349011206b41438ccd059631a20d6cce9059631b20cdccc9050e33920c8ccc7050e338a0bcc11521e20b0a0bbc5b717da389460541758b7206620b9c5b52815050e000814310e220e2081c1990206332a0b7c5e70359050e2da85b9040904de2da85b915c504c60eb812b92f20152048c5b50b6e16e48e380c9245602440d141158b6a16e408a41258b6a15543088d28824706640814111878633fa085cc6b18e6140c63e40f5a056083205dc29d05423c5205bc49d0c0901962cb888a80c301942f6404180ca15f201cc9af001f003c01c824f000207da007c041063602dc55b800f0072093c000810909520712007c0b7001e2ad405d8041016e0c6c55b8a89001a12ac0308aa6817702dc020831714d9011e3258154807300e4007824f0a76003c1278039008e12a43534047801e011c02083171762011c02083171702011c007824f0202010418b8b9b008e010418b8123174101860918a9e808f011c05b8053001e2ad405b8053001a12ac54f8109016e2a9c0918a88808f00e4007824f0a7500e6007804100720bcc0238061017640240f840bb801e011c12780010ba50186127904905f5011e020803905ee0944007831b016e093c02382fb1d4a051c0a180db0f323c1c177814b001a01848758e611c3e0a6c0ba8173117901867308f07103e387c0ba818d1179011e14a803904aa402463d85e8807300e40358ead19be222401c806b049e3ab41128053001e093c000802706b600e40358041024a093c0078027057a0dbc7568317016e02ec536403980820c5c05b803914da00e40208001008e0184000916c80c300e46c980410636000477980f5028e050c7898e6706ae05bc7aa93650bf2052c03040f580720104000804786ae049201cc0531b26010418b80b7049e43ac7148047001a052c0a981511d5e3c4c733819301ce031c0ba803920c5011e6c980db049e364c8758e29008202dc18d90db00ea04440238f13031a399c0ba88bc8177000410c822127b61ca2007c00f00a602ec020831b05fd02ee0208317174240a40208317174e010418b8b8f0082003c0be83171702010435e87c923a1003e02080b7062e29b40078041016e093c05d8539001a04242558a9f155a2a541138a88817740a407a400f808202dc18d800f20522ada007c24f0002092c0208317016e29b412780bb0a8e089417d80db00ea011c06890eb0a8a010405b831b225e05cc088810b18b22a8411189bd001e052c3b7411185f601041b38147024902ee02080b706360c5c12780bb0562089480e810324c23162085c24f046208947968e291cce220c78940bb94ca08c452f818b10f502de1908130808301041278001016e014c04d81d90f0212ac0be8afd0b422bc424980c505d502de1278001148a06640984041800201042e88131148a00040208b0502fa2bc424e80b7163a40a458a8b0f071a044457e4041849e05dc05d824f008102ee0298198816f093c00080b700a606640988a43021204da05bc24f0176010602080b702ed02ee000810b02f2064405d812b15fe2fb456e87770dd24fb2095c191025504de09b8a9e8323042c0008a4502fb454c823417980022c1424b815980022bf205dc0bb0b92411c0008b05025700040958af0826f000409b40bb849e000412580bb00a6291205dc55f049e14dc2af824f00020af401390bb23ce21e41d888f102b243ac80480db017505666dc8dc3087a237a09bca37024628f2098c1790217042c189800102122c3c578820315f904ae0918b0e82170c4c18e800115ad0426254800c81eb093c0cc80f506262ada07ac24f033205da077c20b021503b6163822c817302e449e40eb81d604c409540eb800204dc4a440aba38e0e34915407b803e14b429882b50129019603d80ab0f5e007c3b18065062e2032055c07b00ca0c4440640a787e244ea03dc0010fa901e6255800c80cb014c3f987af00f201ec88c4021804210ac1e1819080b328443168a0e80af3c3470383e71e1d0036029800d152a177c02b80530a62003449f805700a600340f29035148a2a9c1d2821f0562270a02bc05303ca003454a805700b22a7c0328ab080b300345538a9503ca06d433e8a8880af014c55a800d801a01640758217184e029c02b8493092e2fb40f4819a80af003405385df00ae07941178bed04d6066a02bc1e501d60b1c02b80ed001a02aa076c4e9071a33f40fa40eb801a016481a8b1c814f015c8a2400d8bbe0034298899f001a40d41898b0e801b176c2cf80570bbe14c405384770019029e81a85db0b3e015c1898b1915fa0424076405785b2177c31780a70a6243f49998cd3044a40742b980e500ad029e05380ab80b23132053c059206a029c58e82b1206a177c053853121fa18bc99982d9044a03ac2bc8056814f0e0c2ef8313014e14c40e985df0a62334c69c81e510fa08ca053c1e509d20e0c02c8159014e13f436a86630c1e2d82053c059062626b410582a9145d01662ef80ab21fa029c055838303ca05f40ea8059092e24041a38c1b09d215ec3b0405981de03d40be81d502b207941638313120a266c1a38c3100b2082c1548a1a82fb40d44b340a7a06a084c4b3821301ea03bc055838303ca06e405383131336264c21e86190d761352053c1cf03ca18bc81a85b5041204fc05382610bbd)) (q (ReplayFast.packedGroup 6 0x16e433f805e802700fc12780090b6e0e5c009826704c2019c87780450086140406140458b6e0e5c004801321de501c01f82670b6a0f0c9a48d170112000403d8010808733dc6638cd71a06033432340138b6e0e5c00480130436010a009c5b7072e020401f80050b6a16e487882b50026026c5358a0b14224be4322403f8012165c2ca803f01c605cc7ff8e5f084200b402284510ae214840008244808b16dc2da8009007e37cc0b980811a3e12b407190130fd20afc004803f1ffe05cc2da90130b6e37cc0408d1f095a1fa42cb802d0842397c07181430b2a05d40bc80010e5609149cb8520807f002480985e7007e05dc09d403f807e16dc1cb80438222346201fc0090b6a16dc2f385b90a7643c4112810302760e5c010c01302463212009c0050b6a16dc4fd8a0313fe280410389fc801300142da85b70b72002400980211a0a1f841e383971a1e342c1f0853b095a157c878856f099208946898cc9022a104401a808e8043004c00480050b6a16dc2dc83bd0772346467b853b072e43c41f08225022a098c6654013801205cc0078012801300140a185b5049e004c13382610042332466c803f0af214cc64f8501001204f49e781d107c232dc1f1860d008a322c2fd828f20da50c4672403f849e004c13380211992098466c81e70b72000401a80050b6e179c68287e1019a0e5c86a806f07c217ec2fe83e30c4241b43208c8b0fbe00fc89c8ced1926189c32589790302329483f8cae8043093c009826104ce00142da85b70bce16e41de83bf077200846658cf719b6345c01a839721aa000425683e107c6132402591390c4e018409f8ca705ee010c343814f03ae471c64a827b021d010e653806b0b6e16e465c8155008610d2030c4c90b72000403585b7031e074465c84e30f3a0644021c16d12f100861dc83bf077a093c0098267000a050c2da85b70b7215e464f854d00124f3c1f083e3008a0aa48e380c9245607f42b3401380d600142db8157072e0f842d583f907c63242002c5970b2a16dc2dc8283000a19fc112900923be099c12d92bf075e05aa002c283002602441278021008601147ff90131be6397c00d850100be318c6348c7118ea44ec1f08c7b04c2019c6358c7d046e203c63680050c91017e0228fff003637cc071824f0b6a16dc030805f0102347c25684d709ba32446928cc1013a4d9c0cb816d01e20d7c82d4081878a33fa02fce5f0a023ffc00d842101c6179c130857900ce43bc4218237027602740b684c901c6093c0a1808101e244a40ed839921e606bc02f408181c619cc1af82c080c300dc01a8cc680bf32d465980bb193208e46554045808601142bc89dd193d0116648871702d5010e135825f0102010c6488045014d010e2da85b70bce333c6488cdf1a1e345438b805f03ce0dc467f83b700860182040c25f04d6165c2ca84211cbe427c290402181220204010826b1a31008604080130122012c14180a318ee34141df8d191a2e098401040818026024402582830266028c2d580910506004c0258133014609840c180218b6e16d4256848f01220a0c009804b014603542dc8001030a4a6404e8873002e00840c891bd09c6471c0a4827b02ca02020c8c4d926b5061604882830026012c05180d50b2e16542da85b70b7249c425e8121221248ac8e380e90a5211641c687550421060e06a85b50b6e16e40ce90d510e600041c9823b0306139c09384cb0345028e06a85e7202640441ff80a10146006c02683af217216d42db9271095a072c829852d058104ce2f38907271204cc8098177a0220ffa099c25f04d6165c2ca85251a1e09ac2da85b70bce16e41dd8d1f095a054493881a5024204cc04bc3a50129012e2db85e7191a025c64483970276100c6458375077a0e740258c62812f0f0c648826b18c5024600982830b6a16dc048809702ee036c87e90eb02de32246469349078202241658c8e82ef0a0c0098091022a16d42dc814b824631a208ac5b70bce040c64683bd0786322c644813b072d040e2da85b9020616d42dc83bd07860f1c08a81231991045606a85b50b6e179c809901107fe33ec05080a3095a006c85c9270812f346464890eb0b5631ec808811081230a0c0b980908027004c141827c812316e40cc811480fb08dc7ff407b895a048493840619a3e12b40a884d709ba052c0d28d25198232a40cb80e7090e0182005c5b70bce346463d83b519fe0e5c86a87890096002a009c5e7010e16dc0c883970276066c00980d100f60ef403e8287199e05cc665407d99d605cc673407b98da0a1c63440138bce021c2db8191072e04ec0cd81430b6a16e4009848f17ba24340c2922a8027004c2f385b7072e04ec03e807b0b6e43541cb8599105e32c41ce83df07b2012c2d58559193d01ee00085b50b72166403d407d800216d42dc859900fa01ee15a936501d20c0c67983a500f501f600085b7072e179c03e840306ea0e7404b816303ae024203ec1430b6a1664071807d09660484805856109ae4d946784013800247741c185b90026004405282b503f2175437e87030d5a17d42b48433087a05dc0f091c510be0d720c8c0870bce06440da813b035a066a0dac2830b6a16dc2dc93490026000405291dd0f764c3c82241ad8322021c2f383b9035a101c0e2828719d606d463641c5999e31a40dac26b02e5) (ReplayFast.packedGroup 6 0x1cec88e40238212004200fc43d0195002e000805f0052008c005806d106e113a005c033004e01240058023017e0ec400f81fb0cb614da019c023003e014c85540278022014c00f9029004e008e011806100160114650803300b200cc0dc806680670044025801f0016014c0be80451d4e01ec7208e97001e25c44a9895f1326262417c849108b23acc0a98d5500660104269848a80830cdc26084bf06ca0d3c342829d0d8e21dc020407b8022012c022800b1d2e007c007817d00a6053c055812f1325012e007801f0052266a022c045003e002c0dc804b05ee335402c8067891e01240ae4059802206e4014801f001e05f4029804902aa03fc08c805913162fb4069873e80b3007c4b881bd1129012e0078952808b007c007895300220164022817d00a6002c01480a905ee027c0a98d87029e078c17782eb2162169c169804b097649bc8098f4d077217fa02cc011008a007c007817d001600a402c809f0022007c014800f02fa016402981e324d60e7c241897f093a262a02cc949129612444a34045803e04649a28045091e0362022c01f001e254c014800b001e046402280e722aa0b4c2d3816d05b202a417b809f02a6361c033817f00b1019e47b81071c4501160228e6280cb06bc88191b880c3007c0fb405f80a60d5a014c00b0022012402987810b9212ac0008357001e05f400f810100520e5c20d8f8b1b360efc1e38f871cbe3e2202ecb4b1ca60eb4249902680b312e425a842924d64d6a025d10d1cca0552024c01f01ed002e0298001003e002a022c2f7001e000400f89528073176c008c011007100fe34b869907090046000803f0106023c02c804500ca00441c1925101290046008808b0b661794331912f01fe012a01fc049002300e4049807b00720ce42f1806700220b6401f82a900b900fe2f185b306720b242f2866300ce004417280a30102018402f4011807e00e40108010809702940254067812a0ce42f180b700cd00fe064803e80bb003c075806100b900fe16c808f007e022c04a85b30de61b4427f838d00cd00fe01f80950416020404582d9011e02dc03e40d19c4a0c3c7f240af88ae12ca043c0b5015e021c6e740c98072020e00782a90105031623084b28127014c02240918986137a043c1cd02390186249873e804301e40488021010e007c022810500c102460628066810f0314010805300f2003c04880868043000407f938503b60084271803b00360fec9c480fa8043048407f802101864e12010c0ff0042076c0c381b1236e024a010c1db0042138a062c0ff0e41030e00d80d5052e0afa05dcd4f077a3a6a05cc311155902ae00f80c48113003c04440a780024a7a052c2e50147082c04a409d983e248c4c681351261026e072876a812f2d2c1d68e53108e27e2032c2c9058e019201cc039040900460088bea812b00446274039802200e2048c0110171023e00881ec8117004497c408980220caa043c0111125020e00889ae81030044505407d8022286203dc01116c5019e0088c0880cb004456240618022246a02fc01114210176008898680b3004462e404b802228c2022cab7002300040084043954e007c4cf403b8cde0aa4009803b001e106a01dc66f00260e5c15480f303b61324141816d06be0ac429d8f1f0386006c31c8607052e38dc063808b007600c479d90091b5d00fe000803f05b2081201fc1d7237244a405f81b7035e006c06b90248073007c01c4005800a4902014c00521cd00860028576803700142f44011813600443169278802700147fa401180a618b4553400b801e4d72004c00f1359001600985b5000a0024130941080130014004804518f5001600980050b6a16e400580112312006c687800100420aa402c83a504222872010c5b50b72025c074401b802616d42b785328023002c0098009000a050c2da85b70022099c135852d18d231ac000801b05520acc10682f705e6319c63790e1049215ac8de84ac80370004009854d001216d42db85b90192471c91580e908b20e342498c7110ca4354233801b14860b8c0b8846e8037000400482f705e6319c3258c6e8023002c00980090286165c2ca85b50b6e16e429292bf18f6337c217802b06e6509c67f801100360aa4055401b8002002463d80db000a16d4160820d039e0bdc1b4864b19510046000800521e20ad40088136801700242cb85950016008495f8c7b00364142005c013001216d48c485391a1e31ec875910f0015004e00485b50b72010c009853918f634a406d80750032006c20783af19be343c281819918b1004e004801304c200fa009c0430bce004c1358029031601740924029802609ac02180050b6a16e46878d2919be140c04a82110051004e02e8043001216d42f38c590026020c0854043801200142ca85b50bce1404021804b049e099c130826b0a5a019463e8c6918d6404c0f3880f18ea192432b827718da0174009813b20220a3c03e83fe80bb000400285b50b72004405282a901e9012e0218021801216d42dc81730a7643c4112814b0b7208942da80db01a243ac0b78020808b000440140438012165c2ca852124ce010c0228c7a802700242da85b70025011606d807500360172021c009007f097c63d4013872e4d246384009801216e401f82a90b6a0812004c0090bce404c009813b20220ffc7ff8087007e))) (q (q (ReplayFast.packedGroup 6 0xa2001c02f0046000c603802300062f940088031087a000c01180210552002c0038475001200342478bfd1fca00fc5fa4003806200bc00380031232001c21e890100220024003800d091e034448940038022000c01082a9000200a42d9800d091e4ed411686af0b160b1c31589d4800700440188021055200bc004800700520034247800b0006228c1a486b10da21a6c00283a5079210f448c40059b6e23f2001c0110052003424793b50d621a6c355810500620084154802f0002002401a80170afe160c2dd85d9000610f40098c4c800700441008031005e0084020800d091e0f34035805b0036000c74c8ebf03761834036844d0bf64dd4130813d000a3b0c7548ec71d7a0a940564003802200340a280031ce9006e01082a90002001c005802306be43548768155056609848b6864b10e6006a01ac035002200a4006848f276a1ac434d86d1006200241e4803b00221ab4360800d091e121c2684035805200c401082a9005e10f4517820b1899005e0088029001a123c9da86ab0d6e00c401780230012001c0058035006e005c21e815512f20ebc05d84cd104a309a01bc0110052003424793b50d621a6c36886b300420aa40118009000e002c1e683c900d600dc0aa8c1f12f236dc02a8a0f194605ea01ac0110052003424793b50d621a6c3688021055200240a28035079200dc01dcc1f1b6e306a01bc00900520e94513820b188900d60088029001a123c9da86ab0d6e0414018802f001210f4613803708b202f2018c0110082008c5f68009001a123c018402f856a008200bc011001a05440108017005e0ad401a4037806e0e9462b4037a04e133472e403580420aa401a8037070631340088001000e00a4006848f004628bc58e8c071232082c0764037806a31340118c07071a39ea01ac01100460104004800d091e10f45f68031986e30c40d48c12805f09ac01040178042005c21e82b5003d00860078993001e008c4c4802f001e001c01080110d561adc35886dd08b200942e382f1001e0024014800d091e08d41d2848d05ee4a544cf402f8022003c0174025801e00044a94021802200a4006848f004900260088ff1205200240088ff10046003c010803100662622018c011001e3fc4017c079133500860088ff1001e267a00fc0070052008c60381051231005e01080070052008c04240038022001c006801701c2137400f824f056a136c22981530292053c2048421084a00c40178e871a9639fc72380010772224473c8e6f0f9a067c15380028063004400b800d09ba007c00381b9086600a42d9848f00160aa429793790062041442e89048063004401180290b660034247885d17d900be008801701c2003426e801f056a114c210814f0292054c0188001112200ba018c001002200c41dc801f002e038400684dd056a114c2128409000e053c0a48ff1049e008c44882a904fa00d401b8e6b1cd239c472087cd05420684001c077000500de17a82f31c861e5c71f4035962a0e9457e40318022005c070800d09ba007c15a8453084a10840a781491fe239147408001112239b417a81ee805f35246a18d4505ea4312012ce2523a60e34447401f8022003400b80070052003c346887d004613740dc84330b66123c42e8bed1316047c4464017801e004400b82b5056240a443e800b000e14bc04e8007005222544af82c9002200a4006848f0016008c07287951311005e0088079002d006e07c8e0112aa1f7c179864d0cd6022200bc06d0161004e1058a23064e2742003c1d5000e004c0058225038e0042009c01300020da415982a921361cf2003c007002e0aa40618011001a005c00f818d028a001c009803b055205b40078023072e11341af801a803f004400b82a900fe003200bc0110026003400b938900e5005e000800706d2005c2e9401b935a106c00f801a802f001c0098041089a0da400b8023072e004409080411fe2093c0b680290b6600341af800101f60514012802f006200dc01a8cbb1c223c146a382df041644fc6264035a0b614440cb8ed2806300046e08d3b1afa356c6b88197007a031c0df885b0c760a1c3348d9501123fac17b8d8c805f0004020800b06be0f0c017907d1a6234cc6a08d3f1a5a09842668d3505ee272a017c6090c1619a431e8089005e35d46a7826111d500be067905d0326357a012c02906be006c0178d371aee36b46b7803d032e133442d81c104160092017c02f006a00c470c402f819a0ef4000806f0bfa1804303863d0cd602240178e991e36383417b91490456015c046402f8a2229f4761401b9b523c7475f80631e69005e06a80a1002e0134000804680270da40098121016206bc0c4801b07ea12da009c011002601e413e8163000e002c0f582bf116e04e4043810d044a01146fb8537098e146401783db0189011600985f1000f004495382b10002004400391ab0a6240a4125835d0366003c011800b044a0e5c20d809b12a5001e0088df705620cd48d582b9211a43cc0088df72356075415882b9056a40a4125800b044a001c17d802308360e5c1af8155022e0284032812c800f00440ea91ab1bee0ad400690eb02a2001c8dc40298052002c553404180f20042014c029056a002c007893e805300440058079153e00a4019800b00462a22019c011087a0034247838d00a100a60058ab4804f) (ReplayFast.packedGroup 6 0x1c0368f64800f000c09384e0800b002c02984330006139c000800c8007000402580530aaa000c003908d0012012c02980110842008c002804d076e3e62008c003000e4234004804b00a6003c1e08005809a008c7d340038006014c0058005001b006c21e8ab5163a0c440144005801a001c001800900a606e400784db083e001400d84d50d821ab4057846a801b0024005805d008d000e01c85bb000e423400480bf0096002c023800500ba0034008820907061e241cb813f0726093422180710152137c39184bd08620a048138003074a0ea4588401183ae010c004800500220e341c4826b000e0024025802b033a110c5e8401183ae0034005804b00860024023805d000e42347c58011028e00ac030400d80160024098814d000e423402581d70056018407e4009800e012c029800b002e0034000908d02c20054004859f08f20534023805f003a136c0274015800e44d408d8058801b001c005800d002a10cc0008047012200c200ac0070042003a006c04b002e001c05f805300163424686800102c20064006802f163a291419f913e801b010c000800702c2003408d801184d6056a006c43301220162003c001000e0584031800724d6116c74a911b00a20122003c02d0002012c029800b0762001c006801523ee136c0eb81d100b6167c0238005074a0064019838d1f5a004425940339a1a116451e88351195006676582f5007a3e4a00ac00d0016014c0258001005a001c1d8801900663b2c0f9800b00a6012c0218001001a003c0168007076200540eb826b006d00ce1d28046802b2c7421e8bed15e606a457f400d805a012c029800b183e00cc002838d001a47dc0078e250d621abc3688027002a0cfc1e84015953e10f4554400d8096307c0058053008600040028033071a00b400383b103ae07440ef8015001e00dc0a68269001a1dd4060400d872e003473b82e31e6d00de005815b0256067200ac1d70016014c025800508b200cc1c6802d0866136c8988697079a01ac0ad897900aa3b047dd84870791001e1d881470282069c09f8209033a47dc0eb80071cee011c7d683a5043a2ab2003c007000a0e3400a83a5006700dc0194015802a39f2016c001001601940d38056800f00b41c6800680af011c249803100ae0012032c0010016011c018806383a2016c0ef859f27260302023c047008101762498004805b010457a83111519006601683b30031011e57e8311152900ae023800b075e00ac4bc839280331e240288019033a01d40ce826b041d014606d80010166037c7b2404d809a0e34028400380060172030c003012d017e00183ac8023057c008405b8f02004202cc00303c5015e33d801080a7395c0084051800627e2026c0031ca5012e80680108093000c5294047a06a0042022c4ab0021010e2ef80108083000c5c7403f80062e0201ec00306b500ee0018a6c8067000c5ce402f80062b5a014c003176100960018ba0802712a4008400f801e001401480250622002c00940258022007c00780290002002c0028a450952026419f8afd002e2c541d28d071f8a125c00d8b0f0f0208cc2cf9126801f00a4012800f00160c4449f80111fe200a40128311001e010c005802f005200941888ab5155a0e349598db6805f00440018029004a0c44007800b0a62177c156848f00862a54964838d08b2346c8d040258002002c5228159092600cc22c80250abe00a40078001001600ec017403380223fc40ac849300022c540198b0e804b003c0008025129200440008025007a14c41568af513920e3468d92b6807b000457c80258002009458e82ad092600a419f8001161e27541c680ee80772534494838d067e077201bc001160e0c445504033871a0342014c003006a00cc0148b8e806b004400185c900164ae40ff4033802218bc0018033174e2e845c783a51f8a4ccc00b8fb5071a2e02019c0110006002c01985c9201a1e040ca8497171d00ce019800300222e3c2498b81092e00041df83a5090a2e4c3c093c90356167c33c8479029a356a019c01100062e3c2498b81002e000401884a5035619e47648ad70006000417a90d71f2100c624b801a805f0044001800b02020652014c0110006123c2548b8117420e3471286b10d363f94013c003174d008e1388470804302fc05a8423004d007e001800b03fd006e0058003014e2a7a00bd33313cd004e0018011002602640ff4013954e2ab400884e900262ad454a85c30952005c54f87810b3e0e9423b838309f21b2c36b85050a9e2ac200bc0110952005c1c1914c802f13a40098ab5025213e2009c011000612a472b81fe801b29d421c8aa88013406c008400780062e04000800b26010016001800b00024caa001c0110046010400181b9000a2fb4006848f000e10f426a913d0d89001e011802f180e0016008800d0082123c0028009002e001c1c4838d18622f440e48012802f010460980331835001e71280070d6100260208009186e00cc62240078d361b446db8fe5087a30c2002c011001a000c0a78153037200bc0008021049e00240038029091e007c48c8b1d18ae31346138347058e17141c684e900d2116411685930c66082c1f18c648007000c002838d0062008415480138046001c014800b002a306c8ac86b314421eec0bd400580420aa40118a0d17ea00240118bfd01ba)) (q (ReplayFast.packedGroup 2 0x2600180130012000c247800f161e06a4578400f800e0c44005c0090006123c0058aa700262a240d48a94801b0e340894009800e00d400580b91629001e02080350006123c005802f004e00ec01282c709d2004c01f8459071a11ac0b48166800b0114001c01f0002000c135804280070014007800300a6) (ReplayFast.packedGroup 0 0x2001c005833f000a000c0048c1b0036123c009800d17c9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27502 : (runProg 6 (evenMask 217) (s27502,get4 s27502 0) p27502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h93 h94 h100 h107 h109 h110 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27502 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4444,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5264 u117 117),Z864,Z864⟩,⟨(R Z1972 u110 110),(R Z5784 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3355,Z6923,Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4904,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5376 u114 114),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2194,Z6030,Z2194,Z2194⟩,⟨Z3614,Z7157,Z3614,Z3614⟩⟩,⟨⟨Z447,(R (R (R Z5028 u63 63) u107 107) u127 127),Z447,Z447⟩,⟨Z1381,Z5489,Z1381,Z1381⟩,⟨Z2613,(R Z6623 u52 52),Z2613,Z2613⟩,⟨Z3861,(R Z7397 u52 52),Z3861,Z3861⟩⟩,⟨⟨Z683,Z5150,Z683,Z683⟩,⟨Z1706,(R (R Z5616 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u57 Z2939 57),Z6803,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4252 u63 63) u127 127),(R Z7680 u52 52),(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R (R (R Z5302 u63 63) u114 114) u127 127),Z907,Z907⟩,⟨(R u71 Z2010 71),(R (R Z5811 u107 107) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3422,Z6959,Z3422,Z3422⟩⟩,⟨⟨Z296,(R Z4931 u114 114),Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5403 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2256 36),Z6199,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3670,Z7208,Z3670,Z3670⟩⟩,⟨⟨(R u76 Z482 76),Z5060,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1409 28),(R Z5511 u93 93),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2661,(R Z6695 u52 52),Z2661,Z2661⟩,⟨(R Z4068 u93 93),(R Z7484 u52 52),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u7 Z723 7),Z5184,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5642 u63 63) u114 114) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2957 121),Z6852,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4290 u114 114),Z7790,(R Z4290 u114 114),(R Z4290 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4616 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z952,Z5324,Z952,Z952⟩,⟨Z2054,(R (R Z5853 u114 114) u117 117),Z2054,Z2054⟩,⟨Z3489,Z7044,Z3489,Z3489⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4952 u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u88 (R Z1232 u87 87) 88),(R (R Z5425 u93 93) u114 114),(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,⟨Z2408,(R Z6342 u52 52),Z2408,Z2408⟩,⟨Z3759,Z7268,Z3759,Z3759⟩⟩,⟨⟨(R u76 Z573 76),(R Z5088 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 Z1515 62),(R Z5549 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2741 u54 54),(R Z6729 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨(R Z4136 u93 93),Z7557,(R Z4136 u93 93),(R Z4136 u93 93)⟩⟩,⟨⟨(R Z780 u12 12),Z5206,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1829 36),(R (R Z5719 u107 107) u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u57 Z3022 57),Z6875,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4342,(R Z7817 u52 52),Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 Z1003 88),Z5345,(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5939,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3568,(R Z7093 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z369 71),Z4980,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1300 28),Z5459,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6457,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3805,Z7293,Z3805,Z3805⟩⟩,⟨⟨Z599,Z5116,Z599,Z599⟩,⟨(R u28 Z1612 28),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6764,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4186 u63 63) u127 127),Z7613,(R (R Z4186 u63 63) u127 127),(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨(R u76 Z803 76),(R Z5232 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1924,(R (R Z5757 u107 107) u117 117),Z1924,Z1924⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6895,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4394 u93 93),(R Z7851 u52 52),(R Z4394 u93 93),(R Z4394 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4464,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R Z5271 u114 114),Z879,Z879⟩,⟨Z1977,(R (R Z5788 u63 63) u127 127),Z1977,Z1977⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩,⟨⟨Z267,Z4908,Z267,Z267⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z5381 u63 63) u127 127),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2210,Z6070,Z2210,Z2210⟩,⟨Z3620,(R Z7172 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5043 u114 114) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1389 u92 92),(R (R Z5495 u114 114) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2640,Z6637,Z2640,Z2640⟩,⟨Z3868,Z7411,Z3868,Z3868⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5156 u63 63) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u36 Z1723 36),(R (R Z5621 u107 107) u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2943 57),Z6810,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4260 u93 93),Z7771,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z914 u114 114),(R Z5307 u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u71 Z2018 71),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3430,(R Z6969 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z305 7),Z4937,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u88 Z1219 88),Z5409,(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R u76 Z2284 76),(R Z6226 u52 52),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3696,Z7219,Z3696,Z3696⟩⟩,⟨⟨Z486,Z5073,Z486,Z486⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5516 u93 93),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2665,(R Z6710 u52 52),Z2665,Z2665⟩,⟨(R Z4086 u107 107),Z7496,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5189 u63 63) u117 117) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1803,(R Z5647 u117 117),Z1803,Z1803⟩,⟨(R (R u121 Z2964 121) u125 125),Z6858,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨Z4308,(R Z7796 u52 52),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4652 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,(R Z5329 u93 93),Z967,Z967⟩,⟨Z2071,(R (R Z5858 u114 114) u117 117),Z2071,Z2071⟩,⟨Z3500,(R Z7051 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z338 7),(R Z4957 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),Z5433,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,Z6374,Z2454,Z2454⟩,⟨Z3763,Z7273,Z3763,Z3763⟩⟩,⟨⟨(R u76 Z579 76),(R Z5093 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 Z1520 62),(R (R Z5557 u93 93) u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2818 126),Z6741,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4156 u107 107),(R Z7576 u52 52),(R Z4156 u107 107),(R Z4156 u107 107)⟩⟩,⟨⟨(R Z784 u12 12),(R Z5213 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5738 u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u121 Z3046 121),Z6880,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4352,(R Z7825 u52 52),Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4700,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1012,Z5349,Z1012,Z1012⟩,⟨Z2145,Z5974,Z2145,Z2145⟩,⟨Z3583,Z7109,Z3583,Z3583⟩⟩,⟨⟨(R u1 Z392 1),(R Z4985 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5466,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u57 Z2509 57),Z6478,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3827,Z7303,Z3827,Z3827⟩⟩,⟨⟨(R u109 Z632 109),(R Z5121 u114 114),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5602 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z6775,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,⟨(R Z4200 u93 93),(R Z7621 u52 52),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u1 Z817 1),Z5237,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R Z5770 u117 117),Z1937,Z1937⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z6899 u52 52),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,(R Z5283 u107 107),Z888,Z888⟩,⟨(R u7 Z1987 7),(R Z5800 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3384,Z6941,Z3384,Z3384⟩⟩,⟨⟨Z287,(R Z4917 u117 117),Z287,Z287⟩,⟨(R u88 Z1106 88),(R Z5387 u107 107),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2243,(R Z6094 u52 52),Z2243,Z2243⟩,⟨Z3647,(R Z7186 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z470 76),(R Z5047 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1395 28),(R Z5499 u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2646,(R Z6647 u52 52),Z2646,Z2646⟩,⟨Z3876,Z7419,Z3876,Z3876⟩⟩,⟨⟨(R u7 Z707 7),(R Z5163 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5632 u114 114),Z1729,Z1729⟩,⟨(R u57 Z2947 57),Z6815,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4264,Z7777,Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4594 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R Z5312 u63 63) u127 127),Z926,Z926⟩,⟨(R u71 Z2023 71),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3452,Z7005,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z319 71),Z4942,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u88 Z1223 88),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u109 Z2336 109),Z6294,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3712,Z7258,Z3712,Z3712⟩⟩,⟨⟨(R Z515 u12 12),(R Z5079 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1469,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1469,Z1469⟩,⟨Z2710,Z6716,Z2710,Z2710⟩,⟨Z4116,Z7535,Z4116,Z4116⟩⟩,⟨⟨(R u71 Z746 71),Z5193,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5651 u63 63) u127 127),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6862,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4312 u63 63) u127 127),Z7802,(R (R Z4312 u63 63) u127 127),(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4662,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z972 28),(R (R Z5334 u93 93) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2079 u100 100),(R Z5863 u117 117),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3506,Z7059,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z361 71),(R Z4966 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z5438,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6395 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3780,Z7283,Z3780,Z3780⟩⟩,⟨⟨(R u76 Z587 76),Z5100,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1578 u63 63),(R Z5570 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2850 u63 63),Z6750,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4172,Z7601,Z4172,Z4172⟩⟩,⟨⟨(R u76 Z791 76),Z5219,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1893 u45 45),(R (R (R Z5742 u63 63) u114 114) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3071,Z6885,Z3071,Z3071⟩,⟨Z4364,(R Z7830 u52 52),Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4712 u117 117),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1030,(R Z5364 u107 107),Z1030,Z1030⟩,⟨(R Z2161 u46 46),Z5998,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3593,Z7144,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4990 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R (R Z5472 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u57 Z2518 57),Z6586,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3831,Z7328,Z3831,Z3831⟩⟩,⟨⟨Z654,(R (R Z5126 u63 63) u127 127),Z654,Z654⟩,⟨(R u1 Z1672 1),(R (R Z5607 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u88 Z2914 88),Z6788,(R u88 Z2914 88),(R u88 Z2914 88)⟩,⟨(R Z4218 u107 107),(R Z7628 u52 52),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩,⟨⟨(R u65 Z845 65),Z5242,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,(R Z5776 u114 114),Z1954,Z1954⟩,⟨Z3326,Z6905,Z3326,Z3326⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4562,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z5296,Z895,Z895⟩,⟨(R u7 Z1995 7),(R (R Z5805 u107 107) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3390,Z6951,Z3390,Z3390⟩⟩,⟨⟨Z292,(R Z4923 u93 93),Z292,Z292⟩,⟨Z1121,Z5398,Z1121,Z1121⟩,⟨Z2248,Z6174,Z2248,Z2248⟩,⟨Z3654,Z7194,Z3654,Z3654⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5055 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1401 28),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2656,(R Z6682 u52 52),Z2656,Z2656⟩,⟨Z3881,Z7457,Z3881,Z3881⟩⟩,⟨⟨(R u7 Z716 7),Z5176,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u100 100),Z5636,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2952 121),(R Z6827 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4278 u107 107),Z7781,(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4608 u107 107) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z942,(R Z5318 u107 107),Z942,Z942⟩,⟨(R u36 Z2042 36),(R Z5848 u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3470,(R Z7029 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z326 71),Z4947,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u88 Z1228 88),(R Z5418 u93 93),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6330,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3718,Z7264,Z3718,Z3718⟩⟩,⟨⟨(R u76 Z522 76),(R Z5084 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1507 62),(R (R Z5542 u93 93) u107 107),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6724,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z4126,Z7543,Z4126,Z4126⟩⟩,⟨⟨Z758,(R Z5199 u107 107),Z758,Z758⟩,⟨(R u36 Z1822 36),(R Z5713 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6867 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4328,(R Z7810 u52 52),Z4328,Z4328⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4672 u63 63) u127 127),Z87,Z87⟩,⟨(R (R Z993 u24 24) u52 52),(R (R (R Z5339 u63 63) u93 93) u127 127),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R u57 Z2086 57),(R (R Z5868 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3531,Z7070,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4973 u93 93) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z5454,Z1288,Z1288⟩,⟨Z2487,Z6422,Z2487,Z2487⟩,⟨Z3786,(R Z7288 u52 52),Z3786,Z3786⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5109 u93 93) u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6757,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4181,Z7605,Z4181,Z4181⟩⟩,⟨⟨Z798,(R Z5225 u93 93),Z798,Z798⟩,⟨(R u109 Z1899 109),Z5750,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6889,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,⟨(R Z4380 u93 93),(R Z7842 u52 52),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4726 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5371,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2185 u110 110),Z6014,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3609,Z7149,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z430 65),Z5019,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1350 28),(R Z5478 u107 107),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6611,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3854,Z7367,Z3854,Z3854⟩⟩,⟨⟨(R Z675 u46 46),(R Z5142 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1695 65),Z5612,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u88 Z2923 88),Z6799,(R u88 Z2923 88),(R u88 Z2923 88)⟩,⟨Z4242,Z7656,Z4242,Z4242⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5246 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1963,Z5780,Z1963,Z1963⟩,⟨Z3341,(R Z6915 u52 52),Z3341,Z3341⟩,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4446 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z871,Z5266,Z871,Z871⟩,⟨(R Z1974 u110 110),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3357,Z6928,Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4905,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z5377,Z1076,Z1076⟩,⟨Z2196,Z6031,Z2196,Z2196⟩,⟨Z3615,(R Z7165 u52 52),Z3615,Z3615⟩⟩,⟨⟨Z450,Z5040,Z450,Z450⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨Z2632,Z6626,Z2632,Z2632⟩,⟨Z3862,Z7398,Z3862,Z3862⟩⟩,⟨⟨Z689,(R Z5151 u114 114),Z689,Z689⟩,⟨Z1712,(R Z5618 u107 107),Z1712,Z1712⟩,⟨(R u57 Z2940 57),(R Z6804 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4254,(R Z7683 u52 52),Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z911,Z5304,Z911,Z911⟩,⟨(R u71 Z2012 71),(R (R Z5812 u107 107) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3425,Z6962,Z3425,Z3425⟩⟩,⟨⟨Z297,Z4932,Z297,Z297⟩,⟨(R u7 Z1146 7),(R Z5405 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2259 36),Z6203,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3675,Z7210,Z3675,Z3675⟩⟩,⟨⟨Z483,(R Z5064 u107 107),Z483,Z483⟩,⟨(R u28 Z1412 28),(R (R Z5512 u93 93) u107 107),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2662,Z6698,Z2662,Z2662⟩,⟨Z4080,(R Z7488 u52 52),Z4080,Z4080⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5186 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5643 u117 117),Z1765,Z1765⟩,⟨(R u121 Z2961 121),(R Z6854 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4294,Z7791,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,Z5325,Z958,Z958⟩,⟨Z2058,(R Z5855 u114 114),Z2058,Z2058⟩,⟨Z3493,Z7045,Z3493,Z3493⟩⟩,⟨⟨Z334,Z4953,Z334,Z334⟩,⟨(R u88 (R Z1233 u87 87) 88),(R (R Z5427 u93 93) u117 117),(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,⟨(R u109 Z2429 109),Z6350,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3760,Z7269,Z3760,Z3760⟩⟩,⟨⟨(R u76 Z574 76),Z5089,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1516 62),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2744 u54 54),Z6731,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z4150,(R Z7559 u52 52),Z4150,Z4150⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5207 u63 63) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u36 Z1831 36),(R Z5732 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u57 Z3032 57),(R Z6876 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4346 u114 114),(R Z7821 u52 52),(R Z4346 u114 114),(R Z4346 u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1006,(R Z5346 u114 114),Z1006,Z1006⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5954,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3570,Z7098,Z3570,Z3570⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4981,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u28 Z1302 28),Z5462,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6462,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3823,Z7294,Z3823,Z3823⟩⟩,⟨⟨(R Z621 u45 45),Z5117,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1618 28),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6765,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,⟨(R (R Z4187 u63 63) u127 127),Z7614,(R (R Z4187 u63 63) u127 127),(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨Z808,(R Z5233 u93 93),Z808,Z808⟩,⟨Z1925,(R Z5759 u107 107),Z1925,Z1925⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6896,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4396 u93 93),(R Z7852 u52 52),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4466 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5275,Z882,Z882⟩,⟨(R u7 Z1981 7),(R (R Z5796 u107 107) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3376,Z6937,Z3376,Z3376⟩⟩,⟨⟨Z268,(R Z4912 u107 107),Z268,Z268⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5383 u107 107),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨Z3642,Z7175,Z3642,Z3642⟩⟩,⟨⟨(R Z466 u12 12),(R Z5044 u114 114),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1390 u92 92),(R Z5496 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2643,Z6638,Z2643,Z2643⟩,⟨Z3873,Z7414,Z3873,Z3873⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5158 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u36 Z1724 36),(R Z5622 u107 107),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2944 57),Z6811,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4261,Z7772,Z4261,Z4261⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4584,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u114 114),(R Z5308 u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2019 71),(R (R Z5839 u114 114) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3441,Z6974,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z314 7),(R Z4938 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u88 Z1220 88),Z5410,(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨(R u76 Z2287 76),Z6234,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3707,Z7223,Z3707,Z3707⟩⟩,⟨⟨Z491,Z5075,Z491,Z491⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5517 u93 93) u117 117),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2697,Z6713,Z2697,Z2697⟩,⟨Z4110,Z7497,Z4110,Z4110⟩⟩,⟨⟨(R u71 Z740 71),Z5190,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5648 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2965,Z6859,Z2965,Z2965⟩,⟨(R (R Z4309 u63 63) u127 127),Z7798,(R (R Z4309 u63 63) u127 127),(R (R Z4309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u87 87),(R Z5330 u93 93),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2076,(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),Z2076,Z2076⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z339 7),(R Z4960 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R Z5434 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2459,Z6382,Z2459,Z2459⟩,⟨Z3775,Z7274,Z3775,Z3775⟩⟩,⟨⟨(R u76 Z581 76),Z5095,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1553,(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),Z1553,Z1553⟩,⟨(R (R Z2821 u114 114) u117 117),Z6745,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z4162,Z7577,Z4162,Z4162⟩⟩,⟨⟨(R u76 Z785 76),Z5215,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R Z5739 u114 114) u117 117),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z3048 121),(R Z6881 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4356 u117 117),Z7827,(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z4704,Z141,Z141⟩,⟨(R u88 Z1015 88),Z5350,(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨(R Z2157 u46 46),Z5978,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3585,Z7137,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z398 1),Z4986,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5467 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u57 Z2512 57),(R Z6486 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3828,Z7307,Z3828,Z3828⟩⟩,⟨⟨(R Z646 u93 93),Z5122,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,Z5603,Z1659,Z1659⟩,⟨(R u88 Z2908 88),Z6778,(R u88 Z2908 88),(R u88 Z2908 88)⟩,⟨Z4212,Z7623,Z4212,Z4212⟩⟩,⟨⟨(R u1 Z823 1),(R Z5238 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5772,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3319,Z6900,Z3319,Z3319⟩,(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4542,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z890,(R (R (R Z5284 u63 63) u107 107) u127 127),Z890,Z890⟩,⟨(R u7 Z1990 7),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3385,Z6942,Z3385,Z3385⟩⟩,⟨⟨Z288,Z4919,Z288,Z288⟩,⟨(R u88 Z1114 88),(R Z5388 u107 107),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u36 Z2244 36),Z6142,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3649,Z7189,Z3649,Z3649⟩⟩,⟨⟨Z472,(R (R Z5050 u63 63) u127 127),Z472,Z472⟩,⟨(R u28 Z1396 28),Z5501,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2648,Z6650,Z2648,Z2648⟩,⟨Z3877,(R Z7421 u52 52),Z3877,Z3877⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5164 u63 63) u107 107) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z5633,Z1743,Z1743⟩,⟨(R u57 Z2948 57),(R Z6816 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4272,Z7778,Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4596 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,Z5314,Z938,Z938⟩,⟨Z2030,(R Z5843 u117 117),Z2030,Z2030⟩,⟨Z3454,Z7008,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z320 71),(R Z4943 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 Z1225 88),Z5415,(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6298,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3713,Z7261,Z3713,Z3713⟩⟩,⟨⟨(R Z517 u12 12),Z5081,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1470,(R Z5532 u93 93),Z1470,Z1470⟩,⟨(R (R Z2713 u100 100) u114 114),Z6717,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨(R (R Z4118 u63 63) u127 127),Z7539,(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨(R u71 Z748 71),Z5195,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),(R (R Z5652 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6864,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4314 u93 93),(R Z7806 u52 52),(R Z4314 u93 93),(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R (R Z5336 u93 93) u117 117),Z973,Z973⟩,⟨(R Z2081 u100 100),(R Z5864 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3509,Z7064,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z362 71),(R Z4969 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),Z5440,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6414,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3782,Z7284,Z3782,Z3782⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5101 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1579 u63 63),(R (R Z5574 u93 93) u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2857,Z6751,Z2857,Z2857⟩,⟨(R Z4176 u117 117),Z7602,(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩,⟨⟨(R u76 Z795 76),Z5220,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1894,(R Z5743 u117 117),Z1894,Z1894⟩,⟨(R u28 Z3081 28),Z6886,(R u28 Z3081 28),(R u28 Z3081 28)⟩,⟨(R (R Z4366 u63 63) u127 127),(R Z7832 u52 52),(R (R Z4366 u63 63) u127 127),(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1032,(R Z5367 u114 114),Z1032,Z1032⟩,⟨(R Z2162 u46 46),Z6002,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3594,Z7145,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z424 65),(R Z5008 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1346 28),(R Z5474 u107 107),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2547 121),(R Z6594 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3833,(R Z7330 u52 52),Z3833,Z3833⟩⟩,⟨⟨Z657,Z5138,Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5608 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2916,Z6789,Z2916,Z2916⟩,⟨Z4228,Z7629,Z4228,Z4228⟩⟩,⟨⟨(R u65 Z847 65),(R Z5243 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,(R Z5777 u114 114),Z1957,Z1957⟩,⟨Z3331,Z6909,Z3331,Z3331⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,(R (R Z5297 u63 63) u127 127),Z901,Z901⟩,⟨(R u7 Z1996 7),(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3413,Z6952,Z3413,Z3413⟩⟩,⟨⟨Z293,Z4924,Z293,Z293⟩,⟨(R Z1127 u94 94),Z5400,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2250 36),Z6178,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3656,Z7195,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5056 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1403 28),Z5506,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2658,(R Z6683 u52 52),Z2658,Z2658⟩,⟨Z4050,Z7461,Z4050,Z4050⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5177 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5637 u63 63) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2953 121),Z6848,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4280 u107 107),Z7783,(R Z4280 u107 107),(R Z4280 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4610 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,Z5320,Z943,Z943⟩,⟨Z2044,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2044,Z2044⟩,⟨Z3471,(R Z7032 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z327 71),(R Z4948 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u88 (R Z1229 u87 87) 88),(R Z5420 u93 93),(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6331,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3722,Z7265,Z3722,Z3722⟩⟩,⟨⟨(R u76 Z525 76),Z5085,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1509 62),(R (R Z5545 u93 93) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6726,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4130,(R Z7544 u52 52),Z4130,Z4130⟩⟩,⟨⟨Z773,(R Z5202 u114 114),Z773,Z773⟩,⟨(R u36 Z1823 36),Z5714,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z3018,Z6868,Z3018,Z3018⟩,⟨Z4330,Z7812,Z4330,Z4330⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4674 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z997 88),Z5341,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3534,Z7073,Z3534,Z3534⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4975 u93 93) u117 117),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u28 Z1290 28),(R Z5455 u107 107),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2489,Z6430,Z2489,Z2489⟩,⟨Z3787,Z7289,Z3787,Z3787⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5111 u93 93) u117 117),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5582 u93 93) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6759,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z4182,Z7607,Z4182,Z4182⟩⟩,⟨⟨Z800,(R (R Z5229 u93 93) u114 114),Z800,Z800⟩,⟨(R u109 Z1902 109),(R (R Z5752 u63 63) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6892,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,⟨(R Z4382 u93 93),(R Z7844 u52 52),(R Z4382 u93 93),(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4728 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5372 u63 63) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2186,(R Z6022 u52 52),Z2186,Z2186⟩,⟨Z3610,(R Z7150 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5020 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5479 u107 107),Z1358,Z1358⟩,⟨(R (R Z2582 u52 52) u54 54),Z6614,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3858,(R Z7375 u52 52),Z3858,Z3858⟩⟩,⟨⟨(R Z678 u46 46),Z5146,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1698 65),(R Z5613 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2925 u128 128),Z6800,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨Z4244,Z7659,Z4244,Z4244⟩⟩,⟨⟨(R u65 Z854 65),Z5258,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,Z5781,Z1966,Z1966⟩,⟨Z3351,Z6918,Z3351,Z3351⟩,(R Z4434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4450,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z875,(R (R Z5267 u63 63) u127 127),Z875,Z875⟩,⟨(R Z1975 u110 110),Z5786,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3372,Z6932,Z3372,Z3372⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4906,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1081,Z5379,Z1081,Z1081⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨Z3618,(R Z7168 u52 52),Z3618,Z3618⟩⟩,⟨⟨Z459,(R (R Z5041 u63 63) u127 127),Z459,Z459⟩,⟨Z1386,(R (R Z5493 u63 63) u127 127),Z1386,Z1386⟩,⟨(R Z2634 u52 52),Z6634,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3863,Z7406,Z3863,Z3863⟩⟩,⟨⟨(R Z699 u94 94),(R Z5153 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1715 36),(R (R Z5619 u107 107) u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u57 Z2941 57),Z6806,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4256,(R Z7685 u52 52),Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z912 u114 114),Z5305,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3427,Z6963,Z3427,Z3427⟩⟩,⟨⟨Z298,(R Z4933 u117 117),Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5406 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,Z6206,Z2280,Z2280⟩,⟨Z3677,(R Z7213 u52 52),Z3677,Z3677⟩⟩,⟨⟨Z484,Z5071,Z484,Z484⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5514 u93 93),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2663,(R Z6702 u52 52),Z2663,Z2663⟩,⟨Z4082,Z7493,Z4082,Z4082⟩⟩,⟨⟨(R u71 Z733 71),(R Z5187 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1773 36),Z5645,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2962 121),Z6855,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4302,(R Z7792 u52 52),Z4302,Z4302⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u87 87),(R (R Z5326 u63 63) u127 127),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2064,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2064,Z2064⟩,⟨Z3495,Z7046,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z335 7),Z4955,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5429 u93 93),Z1235,Z1235⟩,⟨(R u109 Z2431 109),Z6366,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3761,(R Z7270 u52 52),Z3761,Z3761⟩⟩,⟨⟨(R u76 Z576 76),Z5091,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1518 62),(R (R Z5552 u93 93) u107 107),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2812 126),Z6739,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4152,(R Z7562 u52 52),Z4152,Z4152⟩⟩,⟨⟨Z782,(R Z5208 u93 93),Z782,Z782⟩,⟨(R u36 Z1833 36),Z5736,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z3033 57),Z6878,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4348 u114 114),Z7823,(R Z4348 u114 114),(R Z4348 u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4694 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 Z1008 88),Z5347,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨Z2136,Z5959,Z2136,Z2136⟩,⟨Z3581,Z7100,Z3581,Z3581⟩⟩,⟨⟨Z387,(R Z4982 u107 107),Z387,Z387⟩,⟨Z1313,(R (R Z5463 u63 63) u127 127),Z1313,Z1313⟩,⟨(R Z2505 u128 128),Z6466,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3824,Z7295,Z3824,Z3824⟩⟩,⟨⟨(R Z625 u45 45),(R Z5118 u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5598,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6766,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,⟨(R (R Z4188 u63 63) u127 127),Z7615,(R (R Z4188 u63 63) u127 127),(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨Z811,(R (R (R Z5234 u63 63) u93 93) u127 127),Z811,Z811⟩,⟨Z1928,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1928,Z1928⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6897,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,(R (R Z4398 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4467 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,(R (R Z5276 u63 63) u127 127),Z883,Z883⟩,⟨(R u7 Z1984 7),(R Z5797 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3380,Z6938,Z3380,Z3380⟩⟩,⟨⟨Z269,Z4914,Z269,Z269⟩,⟨(R u88 Z1103 88),(R (R Z5384 u107 107) u114 114),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2213,Z6082,Z2213,Z2213⟩,⟨Z3644,Z7179,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z467 76),(R Z5045 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1391 u92 92),(R Z5497 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2644,Z6639,Z2644,Z2644⟩,⟨Z3874,Z7415,Z3874,Z3874⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5159 u107 107) u114 114),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u36 Z1726 36),(R Z5623 u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2945 57),Z6813,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4262,(R Z7774 u52 52),Z4262,Z4262⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4586 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z916 u114 114),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u71 Z2021 71),(R Z5840 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3445,Z6977,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z317 7),Z4939,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 Z1221 88),(R (R Z5411 u63 63) u127 127),(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6245,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3708,Z7224,Z3708,Z3708⟩⟩,⟨⟨Z493,Z5077,Z493,Z493⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5518 u93 93),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2699,Z6714,Z2699,Z2699⟩,⟨Z4112,(R Z7499 u52 52),Z4112,Z4112⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5191 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u100 100),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6860,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4310 u63 63) u127 127),Z7799,(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u87 87),(R (R Z5331 u93 93) u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2077 u100 100),(R (R (R Z5861 u63 63) u114 114) u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z341 7),Z4964,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1251 57),Z5436,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2463,Z6386,Z2463,Z2463⟩,⟨Z3776,Z7275,Z3776,Z3776⟩⟩,⟨⟨(R u76 Z583 76),(R Z5096 u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1554,(R (R Z5566 u93 93) u114 114),Z1554,Z1554⟩,⟨Z2825,Z6748,Z2825,Z2825⟩,⟨(R Z4166 u114 114),Z7597,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩,⟨⟨Z787,(R Z5216 u114 114),Z787,Z787⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5740 u114 114),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u121 Z3059 121),(R Z6883 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4358,(R Z7828 u52 52),Z4358,Z4358⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4706 u63 63) u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1020 u92 92),(R (R Z5351 u63 63) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2159 u46 46),Z5982,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3586,Z7138,Z3586,Z3586⟩⟩,⟨⟨(R u1 Z405 1),(R Z4987 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1339 u94 94),Z5468,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2515 57),Z6574,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3829,Z7320,Z3829,Z3829⟩⟩,⟨⟨Z652,(R Z5123 u117 117),Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5604 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2910,Z6780,Z2910,Z2910⟩,⟨Z4214,Z7624,Z4214,Z4214⟩⟩,⟨⟨(R u65 Z840 65),Z5240,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1951,(R (R Z5773 u63 63) u127 127),Z1951,Z1951⟩,⟨Z3323,Z6902,Z3323,Z3323⟩,(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4554 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z891,Z5293,Z891,Z891⟩,⟨(R u7 Z1992 7),(R (R (R Z5803 u107 107) u114 114) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3386,(R Z6944 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z290,(R (R Z4920 u63 63) u127 127),Z290,Z290⟩,⟨(R u88 Z1115 88),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2245,Z6150,Z2245,Z2245⟩,⟨Z3651,Z7190,Z3651,Z3651⟩⟩,⟨⟨Z476,(R Z5052 u117 117),Z476,Z476⟩,⟨(R u28 Z1398 28),(R (R Z5502 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2649,(R Z6666 u52 52),Z2649,Z2649⟩,⟨Z3878,Z7422,Z3878,Z3878⟩⟩,⟨⟨(R u7 Z713 7),Z5173,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R Z5634 u117 117),Z1756,Z1756⟩,⟨(R u121 Z2949 121),Z6824,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4274,Z7779,Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4598 u107 107) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,Z5316,Z940,Z940⟩,⟨(R u36 Z2035 36),Z5845,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3458,Z7011,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z322 71),Z4945,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u88 Z1226 88),(R (R Z5416 u63 63) u127 127),(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6302,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3715,Z7262,Z3715,Z3715⟩⟩,⟨⟨(R Z518 u12 12),(R Z5082 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1472,(R Z5540 u93 93),Z1472,Z1472⟩,⟨(R Z2714 u114 114),Z6718,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨(R (R Z4120 u63 63) u127 127),Z7541,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨(R u71 Z749 71),Z5197,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1819 36),(R Z5711 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6865,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4316 u93 93),Z7808,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z978 28),(R Z5337 u93 93),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2082 u100 100),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3517,Z7068,Z3517,Z3517⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4970 u93 93) u107 107),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u121 Z1276 121),Z5441,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6415,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3783,(R Z7285 u52 52),Z3783,Z3783⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5102 u93 93),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1585,(R (R Z5575 u93 93) u114 114),Z1585,Z1585⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6755,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4178,(R Z7603 u52 52),Z4178,Z4178⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5221 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1895 u45 45),Z5745,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6887,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R (R Z4367 u63 63) u127 127),(R Z7838 u52 52),(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4722,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1044,Z5368,Z1044,Z1044⟩,⟨Z2177,Z6006,Z2177,Z2177⟩,⟨Z3596,Z7147,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5011 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1347 28),(R (R Z5475 u107 107) u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3835,Z7362,Z3835,Z3835⟩⟩,⟨⟨Z663,(R Z5139 u107 107),Z663,Z663⟩,⟨(R u65 Z1692 65),Z5610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u88 Z2917 88),(R Z6791 u52 52),(R u88 Z2917 88),(R u88 Z2917 88)⟩,⟨(R Z4232 u114 114),(R Z7632 u52 52),(R Z4232 u114 114),(R Z4232 u114 114)⟩⟩,⟨⟨(R u65 Z849 65),Z5244,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1960,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1960,Z1960⟩,⟨Z3335,Z6911,Z3335,Z3335⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4566 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,(R Z5298 u114 114),Z902,Z902⟩,⟨(R u7 Z1997 7),(R Z5809 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3415,Z6956,Z3415,Z3415⟩⟩,⟨⟨Z294,Z4926,Z294,Z294⟩,⟨(R u7 Z1141 7),Z5401,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2253 36),Z6182,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3658,(R Z7200 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u76 Z480 76),Z5057,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1405 28),(R (R Z5507 u63 63) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2659,Z6690,Z2659,Z2659⟩,⟨Z4056,Z7463,Z4056,Z4056⟩⟩,⟨⟨(R u7 Z720 7),(R Z5181 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5638 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2955 121),Z6849,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4286,Z7787,Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4612 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z945,(R Z5321 u114 114),Z945,Z945⟩,⟨(R u36 Z2047 36),Z5850,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3472,(R Z7036 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z329 71),Z4950,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u88 (R Z1230 u87 87) 88),(R (R Z5422 u93 93) u107 107),(R u88 (R Z1230 u87 87) 88),(R u88 (R Z1230 u87 87) 88)⟩,⟨Z2401,Z6334,Z2401,Z2401⟩,⟨Z3756,Z7266,Z3756,Z3756⟩⟩,⟨⟨Z531,Z5086,Z531,Z531⟩,⟨(R u62 Z1510 62),(R (R Z5547 u93 93) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2735,Z6727,Z2735,Z2735⟩,⟨Z4132,Z7547,Z4132,Z4132⟩⟩,⟨⟨Z774,Z5203,Z774,Z774⟩,⟨(R u36 Z1825 36),Z5715,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u57 Z3020 57),(R Z6872 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4332,(R Z7813 u52 52),Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4682 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,Z5342,Z1000,Z1000⟩,⟨(R u121 Z2117 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3564,Z7075,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z367 71),(R Z4977 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1291 28),Z5457,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2498,Z6434,Z2498,Z2498⟩,⟨Z3789,(R Z7290 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5113 u93 93),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6760,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4183,Z7608,Z4183,Z4183⟩⟩,⟨⟨(R u76 Z801 76),(R Z5230 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u109 Z1908 109),(R Z5754 u107 107),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z3121 u92 92),Z6893,(R Z3121 u92 92),(R Z3121 u92 92)⟩,⟨(R Z4384 u93 93),Z7847,(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4730 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5373 u107 107),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2187 u110 110),Z6026,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3611,Z7154,Z3611,Z3611⟩⟩,⟨⟨Z436,(R (R Z5023 u107 107) u114 114),Z436,Z436⟩,⟨Z1378,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1378,Z1378⟩,⟨(R Z2585 u54 54),Z6615,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3859,(R Z7390 u52 52),Z3859,Z3859⟩⟩,⟨⟨Z679,(R (R Z5147 u63 63) u127 127),Z679,Z679⟩,⟨(R u65 Z1700 65),Z5614,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2933 57),Z6801,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4246,(R Z7665 u52 52),Z4246,Z4246⟩⟩,⟨⟨(R u65 Z856 65),(R Z5259 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1969,(R (R Z5782 u63 63) u127 127),Z1969,Z1969⟩,⟨Z3352,Z6919,Z3352,Z3352⟩,(R Z4436 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4458,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,(R Z5268 u107 107),Z877,Z877⟩,⟨(R Z1976 u110 110),(R (R Z5787 u63 63) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3373,Z6933,Z3373,Z3373⟩⟩,⟨⟨Z247,(R Z4907 u93 93),Z247,Z247⟩,⟨Z1082,Z5380,Z1082,Z1082⟩,⟨Z2207,Z6047,Z2207,Z2207⟩,⟨Z3619,Z7171,Z3619,Z3619⟩⟩,⟨⟨(R Z461 u12 12),(R Z5042 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1388 u92 92),(R Z5494 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2637 u52 52),Z6635,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3866,(R Z7409 u52 52),Z3866,Z3866⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5155,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1720,(R Z5620 u107 107),Z1720,Z1720⟩,⟨(R u57 Z2942 57),Z6809,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4258 u93 93),Z7769,(R Z4258 u93 93),(R Z4258 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4580,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u114 114),(R (R Z5306 u63 63) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u71 Z2016 71),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3428,Z6967,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z304 7),Z4935,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2281 76),Z6214,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3679,Z7218,Z3679,Z3679⟩⟩,⟨⟨Z485,(R (R Z5072 u63 63) u127 127),Z485,Z485⟩,⟨(R u28 Z1416 28),(R (R Z5515 u93 93) u114 114),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2664,(R Z6709 u52 52),Z2664,Z2664⟩,⟨Z4084,Z7494,Z4084,Z4084⟩⟩,⟨⟨(R u71 Z736 71),(R Z5188 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R (R Z5646 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u121 Z2963 121),Z6856,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4304,Z7793,Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4650 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u87 87),(R Z5327 u93 93),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2070,(R (R Z5857 u114 114) u117 117),Z2070,Z2070⟩,⟨Z3498,Z7050,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z336 7),Z4956,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z5432,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6370,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3762,Z7271,Z3762,Z3762⟩⟩,⟨⟨(R u76 Z577 76),Z5092,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 Z1519 62),(R (R (R Z5553 u93 93) u107 107) u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2813 126),Z6740,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4154 u107 107),(R Z7566 u52 52),(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩,⟨⟨(R Z783 u12 12),Z5209,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1836 36),(R (R Z5737 u63 63) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u57 Z3034 57),(R Z6879 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4350,Z7824,Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4698,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1009 88),(R Z5348 u117 117),(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨Z2138,Z5962,Z2138,Z2138⟩,⟨Z3582,(R Z7105 u52 52),Z3582,Z3582⟩⟩,⟨⟨(R u1 Z389 1),Z4984,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R Z5464 u107 107),Z1322,Z1322⟩,⟨(R (R Z2506 u110 110) u128 128),Z6474,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3826,Z7298,Z3826,Z3826⟩⟩,⟨⟨(R u109 Z629 109),Z5120,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u88 Z1640 88),(R Z5599 u107 107),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),Z6772,(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩,⟨Z4192,(R Z7616 u52 52),Z4192,Z4192⟩⟩,⟨⟨(R u1 Z814 1),Z5236,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,(R Z5768 u114 114),Z1931,Z1931⟩,⟨(R u126 Z3204 126),Z6898,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4400 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4516,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R (R Z5279 u107 107) u114 114),Z885,Z885⟩,⟨(R u7 Z1986 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3382,Z6939,Z3382,Z3382⟩⟩,⟨⟨Z270,(R Z4915 u114 114),Z270,Z270⟩,⟨(R u88 Z1105 88),(R Z5385 u107 107),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨Z3645,Z7185,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1392 u92 92),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2645,(R Z6646 u52 52),Z2645,Z2645⟩,⟨Z3875,Z7417,Z3875,Z3875⟩⟩,⟨⟨Z705,(R (R Z5161 u107 107) u117 117),Z705,Z705⟩,⟨(R u36 Z1728 36),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u57 Z2946 57),Z6814,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4263,Z7775,Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4588 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5311 u63 63) u127 127),Z917,Z917⟩,⟨(R u71 Z2022 71),(R Z5841 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3446,Z7001,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z318 71),Z4941,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u88 Z1222 88),(R Z5413 u117 117),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u109 Z2334 109),Z6266,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3710,(R Z7225 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R Z514 u12 12),Z5078,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R Z5519 u93 93),Z1461,Z1461⟩,⟨Z2701,Z6715,Z2701,Z2701⟩,⟨Z4114,Z7531,Z4114,Z4114⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5192 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5650,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6861 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4311 u63 63) u127 127),(R Z7801 u52 52),(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4660 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R Z5333 u93 93),Z970,Z970⟩,⟨(R Z2078 u100 100),(R (R (R Z5862 u63 63) u114 114) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3505,Z7056,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4965 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),(R Z5437 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2472,(R Z6394 u52 52),Z2472,Z2472⟩,⟨Z3778,Z7278,Z3778,Z3778⟩⟩,⟨⟨(R u76 Z585 76),(R Z5098 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1574,(R (R Z5568 u93 93) u117 117),Z1574,Z1574⟩,⟨Z2826,Z6749,Z2826,Z2826⟩,⟨Z4170,Z7598,Z4170,Z4170⟩⟩,⟨⟨(R u76 Z790 76),(R Z5218 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1871,(R Z5741 u114 114),Z1871,Z1871⟩,⟨(R (R Z3069 u107 107) u127 127),Z6884,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨Z4360,Z7829,Z4360,Z4360⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4708 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1023,Z5363,Z1023,Z1023⟩,⟨Z2160,Z5994,Z2160,Z2160⟩,⟨Z3589,Z7142,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z415 65),Z4989,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5471,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u57 Z2516 57),Z6581,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3830,Z7325,Z3830,Z3830⟩⟩,⟨⟨Z653,Z5125,Z653,Z653⟩,⟨(R u1 Z1666 1),Z5606,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u88 Z2911 88),Z6785,(R u88 Z2911 88),(R u88 Z2911 88)⟩,⟨Z4216,(R Z7625 u52 52),Z4216,Z4216⟩⟩,⟨⟨(R u65 Z843 65),(R Z5241 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1953,(R (R Z5775 u114 114) u117 117),Z1953,Z1953⟩,⟨Z3325,Z6903,Z3325,Z3325⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4556 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,(R Z5294 u117 117),Z892,Z892⟩,⟨(R u7 Z1993 7),(R (R Z5804 u107 107) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3388,Z6947,Z3388,Z3388⟩⟩,⟨⟨Z291,Z4921,Z291,Z291⟩,⟨(R u88 Z1118 88),(R Z5397 u114 114),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u36 Z2247 36),(R Z6162 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3653,Z7193,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1399 28),(R Z5503 u117 117),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2651,Z6674,Z2651,Z2651⟩,⟨Z3879,Z7453,Z3879,Z3879⟩⟩,⟨⟨(R u7 Z714 7),(R Z5174 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5635,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2951 121),Z6825,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4276,(R Z7780 u52 52),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4602 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,Z5317,Z941,Z941⟩,⟨(R u36 Z2041 36),(R (R Z5846 u63 63) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3469,(R Z7014 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z324 71),(R Z4946 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u88 Z1227 88),(R (R Z5417 u63 63) u127 127),(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6322,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3716,(R Z7263 u52 52),Z3716,Z3716⟩⟩,⟨⟨Z519,Z5083,Z519,Z519⟩,⟨(R u62 Z1504 62),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6723,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4124,Z7542,Z4124,Z4124⟩⟩,⟨⟨(R u71 Z751 71),Z5198,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1820 36),Z5712,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6866,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4318,Z7809,Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4670 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z984 28),(R Z5338 u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2083,(R (R Z5867 u63 63) u127 127),Z2083,Z2083⟩,⟨Z3519,Z7069,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z364 71),(R Z4972 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R (R Z5442 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2485,Z6418,Z2485,Z2485⟩,⟨Z3784,Z7286,Z3784,Z3784⟩⟩,⟨⟨(R u76 Z594 76),(R Z5108 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6756,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4180,Z7604,Z4180,Z4180⟩⟩,⟨⟨(R u76 Z797 76),(R Z5222 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1897 u45 45),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3105,Z6888,Z3105,Z3105⟩,⟨(R (R Z4368 u63 63) u127 127),(R Z7840 u52 52),(R (R Z4368 u63 63) u127 127),(R (R Z4368 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4724,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z5370,Z1046,Z1046⟩,⟨(R Z2183 u110 110),Z6010,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3606,Z7148,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z428 65),(R Z5017 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1349 28),(R Z5476 u107 107),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2570,Z6610,Z2570,Z2570⟩,⟨Z3840,Z7366,Z3840,Z3840⟩⟩,⟨⟨Z669,Z5141,Z669,Z669⟩,⟨(R u65 Z1694 65),(R Z5611 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u88 Z2920 88),Z6798,(R u88 Z2920 88),(R u88 Z2920 88)⟩,⟨Z4236,Z7652,Z4236,Z4236⟩⟩,⟨⟨(R u65 Z851 65),Z5245,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1962,(R Z5779 u117 117),Z1962,Z1962⟩,⟨Z3337,Z6912,Z3337,Z3337⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4568 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,(R Z5301 u114 114),Z904,Z904⟩,⟨(R u71 Z2007 71),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3418,(R Z6957 u52 52),Z3418,Z3418⟩⟩,⟨⟨Z295,Z4927,Z295,Z295⟩,⟨(R u7 Z1143 7),(R (R Z5402 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z6198,Z2254,Z2254⟩,⟨Z3663,Z7207,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z481 76),Z5058,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1407 28),(R (R Z5508 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2660,(R Z6694 u52 52),Z2660,Z2660⟩,⟨Z4064,(R Z7466 u52 52),Z4064,Z4064⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1763 u114 114),(R Z5641 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2956 121),Z6851,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4288,(R Z7789 u52 52),Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4614 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z947,Z5322,Z947,Z947⟩,⟨(R u36 Z2048 36),(R (R Z5852 u63 63) u127 127),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3488,Z7040,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4951 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u88 (R Z1231 u87 87) 88),(R Z5424 u93 93),(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,⟨Z2406,Z6338,Z2406,Z2406⟩,⟨Z3758,Z7267,Z3758,Z3758⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5087 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 Z1513 62),(R Z5548 u93 93),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2740 u54 54),Z6728,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨(R Z4134 u93 93),Z7548,(R Z4134 u93 93),(R Z4134 u93 93)⟩⟩,⟨⟨(R Z779 u12 12),(R Z5204 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1827 36),(R (R Z5716 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z3021 57),Z6874,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4334 u107 107),Z7814,(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4686 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z1002 88),(R Z5343 u107 107),(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨(R u121 Z2119 121),(R (R Z5872 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3566,Z7078,Z3566,Z3566⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u28 Z1299 28),(R Z5458 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6442 u52 52),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3803,(R Z7292 u52 52),Z3803,Z3803⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R (R Z5114 u63 63) u93 93) u127 127),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1606,(R Z5584 u93 93),Z1606,Z1606⟩,⟨Z2878,Z6761,Z2878,Z2878⟩,⟨Z4184,Z7609,Z4184,Z4184⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5231 u93 93) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1920 u117 117),(R (R Z5755 u107 107) u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6894,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,⟨(R (R Z4388 u93 93) u107 107),(R Z7848 u52 52),(R (R Z4388 u93 93) u107 107),(R (R Z4388 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4732 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5375,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2188 u110 110),Z6029,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3613,Z7155,Z3613,Z3613⟩⟩,⟨⟨Z440,(R Z5027 u107 107),Z440,Z440⟩,⟨Z1379,(R Z5488 u114 114),Z1379,Z1379⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6622 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3860,(R Z7393 u52 52),Z3860,Z3860⟩⟩,⟨⟨Z680,(R Z5148 u107 107),Z680,Z680⟩,⟨(R u65 Z1701 65),Z5615,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2938 57),Z6802,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4248,(R Z7671 u52 52),Z4248,Z4248⟩⟩,⟨⟨Z859,(R Z5262 u114 114),Z859,Z859⟩,⟨(R Z1971 u110 110),(R Z5783 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3353,Z6920,Z3353,Z3353⟩,Z4442⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27502 ok27502)
