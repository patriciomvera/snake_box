import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s40032 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918820090991050759) (lf 999903577189629984) (lf 155653)) (node (lf 88859811120685952352403462) (lf 810733700873879580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 100062672142390) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 1130496976098770982) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000834017446539126980612) (lf 100059450884107) (lf 8781650074967428808752) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 131952938975276) (lf 62126769446957) (lf 62126769446957)) (node (lf 65427317907527) (lf 8265060184905422045248) (lf 65427317907527) (lf 65427317907527)) (node (lf 208914994790460) (lf 1130525566756962392) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 83418980732527781374738436) (lf 123154631229530) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115739) (lf 15033172058) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 8855446078252865290324) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 8560262102494514708488) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 8855256894083166552088) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295802051) (lf 1008900880974168108) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777063) (lf 1130534357481406472) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211631) (lf 7010456383720266088468) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1597587) (lf 12080734260) (lf 7969849213937586257956) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 85769020981276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 9150503894947532996662) (lf 7449731143) (lf 7449731143)) (node (lf 958563) (lf 138000118448170) (lf 958563) (lf 958563))) (node (node (lf 385035) (lf 6040272907) (lf 8191327250706466537534) (lf 385035)) (node (lf 1080969475564863632) (lf 112162400469046) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16577716439) (lf 9150548936441364922432) (lf 16577716439) (lf 16577716439)) (node (lf 3350935) (lf 666607517010395144) (lf 3350935) (lf 3350935))) (node (node (lf 117110136283269) (lf 1117019160754192486) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094009373) (lf 7084360466799689891884) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340878) (lf 1080981565830152278) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309887) (lf 8191020978444014092300) (lf 3309887) (lf 3309887))) (node (node (lf 6375612447) (lf 918817893981454360) (lf 6375612447) (lf 6375612447)) (node (lf 126458200178887) (lf 8855256909476329340980) (lf 126458200178887) (lf 126458200178887)) (node (lf 66528037642343) (lf 1130534357749841932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473785) (lf 999880487445200916) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 16107044871) (lf 855777393057972266) (lf 10000375941)) (node (lf 97318390292645) (lf 954848888949997596) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965201) (lf 1035933474257109050) (lf 7583965201) (lf 7583965201)) (node (lf 1859763) (lf 891817187676307518) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 1008911876090232839) (lf 1044943972181082182) (lf 2214731789)) (node (lf 12148162708) (lf 16107044922) (lf 12148162708) (lf 12148162708)) (node (lf 53332287332377) (lf 8855392030659290234956) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 765686708812726280) (lf 3244303) (lf 3244303))) (node (node (lf 117658348617874) (lf 105563317338136) (lf 117658348617874) (lf 117658348617874)) (node (lf 1581121) (lf 864785690750566444) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 1117015860944126048) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473749) (lf 855760899175350284) (lf 3473749) (lf 3473749))) (node (node (lf 87045020344130017658339344) (lf 1080947480969560088) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973254153) (lf 7822338320538517733428) (lf 5973254153) (lf 5973254153)) (node (lf 13355938164705535475786) (lf 1130500273828397082) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506559) (lf 8781623037976501747732) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10201669764) (lf 94567328989228) (lf 855780691592855600) (lf 10201669764)) (node (lf 7449468971) (lf 8855473069064303984668) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486509076) (lf 126450683035706) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986667575) (lf 1130522267014070342) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 963886874261880843) (lf 1071984262045827152) (lf 5570256915)) (node (lf 4362526773) (lf 13691076684) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930329) (lf 8855473095452583051340) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211553) (lf 7969876220142187741192) (lf 3211553) (lf 3211553))) (node (node (lf 50029725442067) (lf 774702705905336344) (lf 50029725442067) (lf 50029725442067)) (node (lf 5570650179) (lf 7896125292435443646508) (lf 5570650179) (lf 5570650179)) (node (lf 15571108004) (lf 1130480481410842632) (lf 15571108004) (lf 15571108004)) (node (lf 3375457) (lf 882782498147827724) (lf 3375457) (lf 3375457))) (node (node (lf 12013887651) (lf 136349911810076) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 8855401024664405458996) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960551) (lf 138001997414432) (lf 7449960551) (lf 7449960551)) (node (lf 83572212580376) (lf 891797393983979546) (lf 83572212580376) (lf 83572212580376))))) (node (node (node (node (lf 286739) (lf 963856087935844363) (lf 972885277557686304) (lf 286739)) (node (lf 100067236438178) (lf 8855247889082935050268) (lf 100067236438178) (lf 100067236438178)) (node (lf 120960038027404) (lf 7822284278442500816950) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129454063665) (lf 1130511269750145062) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 954863185889493046) (lf 7969876249829001691198) (lf 112711552868493)) (node (lf 11216124835161333678096) (lf 105565196386356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311441748167) (lf 9150503900445091135552) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986864191) (lf 1130534363923857512) (lf 7986864191) (lf 7986864191))) (node (node (lf 99516339626131) (lf 9329000538) (lf 99516339626131) (lf 99516339626131)) (node (lf 11584834534455804051482) (lf 16643981402) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832738461) (lf 9150621005030519259220) (lf 14832738461) (lf 14832738461)) (node (lf 3178809) (lf 5682263784414951669772) (lf 3178809) (lf 3178809))) (node (node (lf 10478020867438799912972) (lf 1008889885857628184) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14295801989) (lf 1008900881645305900) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526567) (lf 1130493675819008012) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457393) (lf 693635711844433940) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 1138746) (lf 7969849215037097885734) (lf 872488965)) (node (lf 94569476931722) (lf 7896071240443822080028) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 9150539923744552026166) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 1130531061228175402) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 7114014727) (lf 7969885260326791331908) (lf 1302673)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1080969471202115648) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 693629111553441800) (lf 3383707) (lf 3383707))) (node (node (lf 7822230218758660702340) (lf 85772107743256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592311) (lf 810742496966901804) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926440472734) (lf 123152416637018) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293511) (lf 6125012663782550487052) (lf 3293511) (lf 3293511))) (node (node (lf 1302683) (lf 954846689926742040) (lf 1302683) (lf 1302683)) (node (lf 7047012421) (lf 98963160514612) (lf 7047012421) (lf 7047012421)) (node (lf 16175145191) (lf 1130496974890811412) (lf 16175145191) (lf 16175145191)) (node (lf 3375485) (lf 8191120062033862934548) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 882798990822244394) (lf 13221666949)) (node (lf 792728653582860428) (lf 963856088204754972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 112156226453562) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 1130522266477199422) (lf 958549) (lf 958549))) (node (node (lf 3288473609) (lf 105562445267008) (lf 8560289158177139441734) (lf 3288473609)) (node (lf 4228309043) (lf 117660629778496) (lf 4228309043) (lf 4228309043)) (node (lf 8120967257) (lf 8486466156383682871372) (lf 8120967257) (lf 8120967257)) (node (lf 3227925) (lf 7305703361494888349704) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 10201284632) (lf 1253401) (lf 1253401)) (node (lf 4362592289) (lf 1008900880973905964) (lf 4362592289) (lf 4362592289)) (node (lf 1859683) (lf 1117024657037197418) (lf 1859683) (lf 1859683)) (node (lf 3408215) (lf 76971182915596) (lf 3408215) (lf 3408215))) (node (node (lf 2617548835) (lf 98966515908636) (lf 2617548835) (lf 2617548835)) (node (lf 7047094281) (lf 8855355988668131672116) (lf 7047094281) (lf 7047094281)) (node (lf 13355938164155175485482) (lf 1130514567479771162) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 702645114081869848) (lf 882790193923620890) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 106507) (lf 98965375107124) (lf 7305793455477668479024) (lf 106507)) (node (lf 11879702699) (lf 9150666010240467468316) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 1035951066443415610) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 138002265931850) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 116555346771979) (lf 8781695136252470034526) (lf 14161191059)) (node (lf 8120705079) (lf 14227816532) (lf 8120705079) (lf 8120705079)) (node (lf 1117012018962530456) (lf 963886874530332756) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3162407) (lf 891787498379329544) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 7896017195049270280216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 8855355984270085161004) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1130493675550572552) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 7969885229540465754124) (lf 3490145) (lf 3490145))) (node (node (lf 10773132750418740527108) (lf 7084324429206577840156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113263322349706) (lf 1080962874132348980) (lf 113263322349706) (lf 113263322349706)) (node (lf 110620845065368920025317422) (lf 138003608223776) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 83572212711448) (lf 1071941381092147226) (lf 83572212711448) (lf 83572212711448))))) (node (node (node (node (lf 1138821) (lf 1008892087766876188) (lf 1044943972181000224) (lf 1138821)) (node (lf 1035927981531652258) (lf 7822239228152575868956) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465227) (lf 8486367065097252634678) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488242360368) (lf 1130525563401519142) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112711552966797) (lf 100064887128118) (lf 7969885257028256448574) (lf 112711552966797)) (node (lf 106114751766673) (lf 12080332852) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415303) (lf 8486457142587358347328) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652350) (lf 7231754255613330292744) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 99516339658901) (lf 1035951068926492768) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124085) (lf 136354475212896) (lf 4094124085) (lf 4094124085)) (node (lf 6510338139) (lf 117654858448982) (lf 6510338139) (lf 6510338139)) (node (lf 3359035) (lf 6272559594774731063308) (lf 3359035) (lf 3359035))) (node (node (lf 86321998758028) (lf 7896071238244798824472) (lf 86321998758028) (lf 86321998758028)) (node (lf 6912925767) (lf 1116987273641803820) (lf 6912925767) (lf 6912925767)) (node (lf 131407143297191) (lf 1130507969470382092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 765693303332274196) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 14362435670) (lf 891803991053746214) (lf 1409392645)) (node (lf 33538393350187) (lf 864776897476165660) (lf 33538393350187) (lf 33538393350187)) (node (lf 1071978770998051014) (lf 100062672404534) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056439) (lf 1130512369932877872) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 136348770959418) (lf 972885277557784644) (lf 1433739)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 1035933474525855808) (lf 6510288983) (lf 6510288983)) (node (lf 3293449) (lf 891787497707929608) (lf 3293449) (lf 3293449))) (node (node (lf 14429659283) (lf 702645110793535512) (lf 14429659283) (lf 14429659283)) (node (lf 106115691372719) (lf 8855247897879028072492) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 1080990361923141722) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391821) (lf 7305604284502109274124) (lf 3391821) (lf 3391821))) (node (node (lf 1826975) (lf 8855392002071987912728) (lf 1826975) (lf 1826975)) (node (lf 5436399625) (lf 7822284277342989189172) (lf 5436399625) (lf 5436399625)) (node (lf 136355549880550) (lf 1130512368053829652) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473789) (lf 882786896194338836) (lf 3473789) (lf 3473789)))) (node (node (node (lf 319495) (lf 94567328596012) (lf 7969903260431649685546) (lf 319495)) (node (lf 96768634421388) (lf 1008892084881145884) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916691) (lf 116554273030202) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130534361105285182) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 963882476215304203) (lf 1044946171204337738) (lf 5436219409)) (node (lf 65425170161703) (lf 12885770304) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762043093) (lf 1035940071327088716) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293467) (lf 855758701360300040) (lf 3293467) (lf 3293467))) (node (node (lf 5972959257) (lf 131951596797976) (lf 5972959257) (lf 5972959257)) (node (lf 12953567408) (lf 7527136367765052981292) (lf 12953567408) (lf 12953567408)) (node (lf 1859747) (lf 138000118751274) (lf 1859747) (lf 1859747)) (node (lf 3359067) (lf 7305676342096147333132) (lf 3359067) (lf 3359067))) (node (node (lf 6644129827) (lf 112160655638556) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 8265096207105371308084) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194637) (lf 1130531060154433562) (lf 7584194637) (lf 7584194637)) (node (lf 810731505138958360) (lf 972862187813208090) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 1155211) (lf 954862082686615563) (lf 7969885249331675054128) (lf 1155211)) (node (lf 11745452199) (lf 105564659515436) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573217476) (lf 1080990361923141690) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147497) (lf 1130534361910591562) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013756563) (lf 117653784674315) (lf 12013756563) (lf 12013756563)) (node (lf 8120606745) (lf 131955623329876) (lf 8120606745) (lf 8120606745)) (node (lf 52232909840411) (lf 8855401042256591503444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 8781541966586139164680) (lf 3309863) (lf 3309863))) (node (node (lf 711654513434574986) (lf 9150395792063801491480) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235342531) (lf 8265096202707324796972) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365607) (lf 1130507969201946632) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424615) (lf 1044912086343876620) (lf 3424615) (lf 3424615))) (node (node (lf 99517413499013) (lf 8264916049926136627228) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 8855473082258443518004) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436235950) (lf 1130496975964553252) (lf 131957436235950) (lf 131957436235950)) (node (lf 774704907143184412) (lf 909820588183601184) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 130849266335776) (lf 1204363)) (node (lf 58827831894059) (lf 918820090991296540) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 918834385582129206) (lf 5302214727) (lf 5302214727)) (node (lf 132507124957360) (lf 1130507971483648042) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7527046286980976582794) (lf 112159514787898) (lf 7969903271426765963326) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 131953475846196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038163) (lf 8265105220901695832128) (lf 14967038163) (lf 14967038163)) (node (lf 3195139) (lf 6051198663690790535176) (lf 3195139) (lf 3195139))) (node (node (lf 117110136316053) (lf 1117015860944044043) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362575917) (lf 16107044970) (lf 4362575917) (lf 4362575917)) (node (lf 6376087583) (lf 1008923971389489238) (lf 6376087583) (lf 6376087583)) (node (lf 3506491) (lf 7305577262904345001996) (lf 3506491) (lf 3506491))) (node (node (lf 120956816359564) (lf 7896125281440327368728) (lf 120956816359564) (lf 120956816359564)) (node (lf 127008023109831) (lf 7822239241346715402292) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 76973666336780) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375481) (lf 891794094777696276) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 15033524320) (lf 8560262118987189125158) (lf 9463472261)) (node (lf 59926672416805) (lf 8486421093999130017820) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583965261) (lf 9150666024534118629430) (lf 7583965261) (lf 7583965261)) (node (lf 2056419) (lf 1130525564072607792) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 954868683447631936) (lf 8560262135479863541828) (lf 1695919)) (node (lf 3557072917) (lf 737338) (lf 3557072917) (lf 3557072917)) (node (lf 5973401625) (lf 1116998268758081600) (lf 5973401625) (lf 5973401625)) (node (lf 3260685) (lf 7231871349203642138632) (lf 3260685) (lf 3260685))) (node (node (lf 12282224787) (lf 94568200896536) (lf 12282224787) (lf 12282224787)) (node (lf 105565935550622) (lf 7527091331768779194412) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457315872) (lf 1117024657037197402) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342673) (lf 8191048000041778364428) (lf 3342673) (lf 3342673))) (node (node (lf 53328528777233) (lf 8486466127796380549144) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973352517) (lf 8486367063997741006900) (lf 5973352517) (lf 5973352517)) (node (lf 59930564976683) (lf 137999044313114) (lf 59930564976683) (lf 59930564976683)) (node (lf 3383707) (lf 1044916484390387732) (lf 3383707) (lf 3383707)))) (node (node (node (lf 84122371432581) (lf 94567328858156) (lf 8191327239711350259754) (lf 84122371432581)) (node (lf 4228259887) (lf 1116978477548650524) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 117653784674362) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 1130525565414785092) (lf 974935) (lf 974935))) (node (node (lf 96766755176584) (lf 1035940073810214988) (lf 1044953867785797712) (lf 96766755176584)) (node (lf 12819292327) (lf 117661435084876) (lf 12819292327) (lf 12819292327)) (node (lf 136903762043033) (lf 8486511192379956658252) (lf 136903762043033) (lf 136903762043033)) (node (lf 3473693) (lf 8781505937789120135176) (lf 3473693) (lf 3473693))) (node (node (lf 119307280490633) (lf 7895981166252251250712) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581232) (lf 864785693569187884) (lf 1581232) (lf 1581232)) (node (lf 15638225061) (lf 138001997799494) (lf 15638225061) (lf 15638225061)) (node (lf 3490139) (lf 7969786150348663422988) (lf 3490139) (lf 3490139))) (node (node (lf 15235063971) (lf 123155772080156) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 9150539922645040398388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 138000118136864) (lf 62129856929895) (lf 62129856929895)) (node (lf 918817891967762443) (lf 8781415875692177211418) (lf 918817891967762443) (lf 918817891967762443)))) (node (node (node (lf 1155085) (lf 98965375369268) (lf 1071953475720052784) (lf 1155085)) (node (lf 16040452263) (lf 11543461932) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573102740) (lf 1117024657037197370) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712122584) (lf 138003608223824) (lf 16712122584) (lf 16712122584))) (node (node (lf 46731190542357) (lf 1035945571368353878) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405189058732671000) (lf 126458199326806) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1558297154224209946) (lf 1080980466318393428) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375405) (lf 999873890375827464) (lf 3375405) (lf 3375405))) (node (node (lf 1286173) (lf 819738701105381400) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 963864884297777196) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 137997836746760) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3441003) (lf 8781623033578455236620) (lf 3441003) (lf 3441003))) (node (node (lf 810742502000967812) (lf 6715425576528734748700) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12249124497688531386436) (lf 864791188308705334) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407076245678) (lf 137999715794980) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235573788) (lf 999895880608120864) (lf 85771235573788) (lf 85771235573788)))))) (node (node (node (node (node (lf 286725) (lf 918820090991050763) (lf 1071961172301299744) (lf 286725)) (node (lf 100617059360931) (lf 8264952078723155656732) (lf 100617059360931) (lf 100617059360931)) (node (lf 121509793800333) (lf 1080963973643714614) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913457) (lf 1130500274633703462) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95117487743109) (lf 864791188308672523) (lf 8781695110963702595632) (lf 95117487743109)) (node (lf 11215908654132681342992) (lf 136350985551916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 8486421113790339317824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056413) (lf 1130534362850115672) (lf 2056413) (lf 2056413))) (node (node (lf 86321931657363) (lf 126453166162010) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638576050203) (lf 15435874394) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 9150593983432754987092) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 8781623031379431981064) (lf 3309873) (lf 3309873))) (node (node (lf 10478020867438799962132) (lf 9150404799263056248856) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14295867589) (lf 1035922479141044268) (lf 14295867589) (lf 14295867589)) (node (lf 135805324288199) (lf 1130484879725854732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3285391) (lf 7231817312605183361044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 12214255627) (lf 972867685371740196) (lf 1597603)) (node (lf 96218878664867) (lf 1080949679992553500) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449862223) (lf 7896161326730020814902) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 972870985852846122) (lf 958547) (lf 958547))) (node (node (lf 385055) (lf 9328869434) (lf 8560262132181328658494) (lf 385055)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 1008911876090445888) (lf 16577650887) (lf 16577650887)) (node (lf 3449251) (lf 7969660047360073564168) (lf 3449251) (lf 3449251))) (node (node (lf 6641530511650192507012) (lf 131950724382826) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 1117010363385987158) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 8559955859918876213260) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 8855355973274968883224) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575865442498) (lf 9150404814656219037748) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161895) (lf 1130488178797658132) (lf 7584161895) (lf 7584161895)) (node (lf 3506553) (lf 1071938082556870676) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074117765) (lf 16107044875) (lf 7969849217236121141290) (lf 11074117765)) (node (lf 97318390292621) (lf 8486457122796149047324) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298487312) (lf 105560230330426) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1728691) (lf 1130512370872401982) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1008911876090232843) (lf 1071965570347958342) (lf 3288473613)) (node (lf 99517749035156) (lf 16643981370) (lf 99517749035156) (lf 99517749035156)) (node (lf 8120901717) (lf 9150539935839179931724) (lf 8120901717) (lf 8120901717)) (node (lf 3260687) (lf 8560054936911655288840) (lf 3260687) (lf 3260687))) (node (node (lf 117659959230610) (lf 112160387203096) (lf 117659959230610) (lf 117659959230610)) (node (lf 4362592317) (lf 954857684640153644) (lf 4362592317) (lf 4362592317)) (node (lf 15101313244) (lf 9150666047623862812768) (lf 15101313244) (lf 15101313244)) (node (lf 3490133) (lf 882782497342226444) (lf 3490133) (lf 3490133))) (node (node (lf 87046201075363972919820304) (lf 8855446045267516456984) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7046995977) (lf 7896125296833490157620) (lf 7046995977) (lf 7046995977)) (node (lf 13355938164705535475754) (lf 1130507970409906202) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 9328607239) (lf 747682203089240090) (lf 9328607239) (lf 9328607239)))) (node (node (node (lf 10201727113) (lf 1080958476085461003) (lf 7969849220534656024624) (lf 10201727113)) (node (lf 4228243495) (lf 9150620974244193681436) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 7114276922) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 1130525565549002822) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220755) (lf 963886877818667092) (lf 8560289168072744091736) (lf 1220755)) (node (lf 3691421721) (lf 131955086458956) (lf 3691421721) (lf 3691421721)) (node (lf 1117015867454570708) (lf 1080976068272013388) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244321) (lf 8191237149027105013768) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 9150359763266782461976) (lf 50031738724379) (lf 50031738724379)) (node (lf 6644392003) (lf 918828888023990316) (lf 6644392003) (lf 6644392003)) (node (lf 127558517031076) (lf 1130484879457419272) (lf 127558517031076) (lf 127558517031076)) (node (lf 3408225) (lf 8560172032700990390284) (lf 3408225) (lf 3408225))) (node (node (lf 15235113123) (lf 6641602571436743295004) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 9150548929844295155764) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960527) (lf 138002265882656) (lf 7449960527) (lf 7449960527)) (node (lf 1008889885857349639) (lf 7969885237237047148570) (lf 1008889885857349639) (lf 1008889885857349639))))) (node (node (node (node (lf 548883) (lf 85767946993675) (lf 999906875724562464) (lf 548883)) (node (lf 126455515504802) (lf 9150395794262824747036) (lf 126455515504802) (lf 126455515504802)) (node (lf 990904631520952460) (lf 7896071254737473241142) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312605488510992464) (lf 1130512369261789222) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95118293049477) (lf 100061598367755) (lf 8191237178713918963774) (lf 95118293049477)) (node (lf 106114751783085) (lf 112162266251316) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564384979) (lf 7896161332227578953792) (lf 14564384979) (lf 14564384979)) (node (lf 7986733119) (lf 5460866824533992112136) (lf 7986733119) (lf 7986733119))) (node (node (lf 117108525670547) (lf 131948912263175) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455803985946) (lf 126458870415456) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1008927826794610844) (lf 1080980466318524500) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227961) (lf 666609712812425228) (lf 3227961) (lf 3227961))) (node (node (lf 86322065875085) (lf 1116976278525132824) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 9150593961442522431532) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127008828350631) (lf 1130494775330652172) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 7969687075554907602964) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 12885426187) (lf 8560145025396877279270) (lf 1409359877)) (node (lf 95668988559498) (lf 864776896402423836) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972615) (lf 963870381855916086) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 1130534359763107882) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 7114014731) (lf 8191246189211708604484) (lf 1433745)) (node (lf 12282405043) (lf 126456051843126) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 1116998268757950528) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 693629114774667272) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957683957892) (lf 7526974227183351070744) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341815) (lf 8264952087519248678956) (lf 4228341815) (lf 4228341815)) (node (lf 122609909481630) (lf 1080987063388209242) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408201) (lf 6272586616372495335436) (lf 3408201) (lf 3408201))) (node (node (lf 12819095707) (lf 8265096191712208519192) (lf 12819095707) (lf 12819095707)) (node (lf 4765294601) (lf 1080962874132086836) (lf 4765294601) (lf 4765294601)) (node (lf 16712016103) (lf 1130500273425743892) (lf 16712016103) (lf 16712016103)) (node (lf 3391869) (lf 792714903646765076) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 16644137080) (lf 891806190077001770) (lf 13221798021)) (node (lf 96768634470564) (lf 8265105201110486532124) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107619411) (lf 1008918473160097850) (lf 6107619411) (lf 6107619411)) (node (lf 958517) (lf 1130525565012131902) (lf 958517) (lf 958517))) (node (node (lf 5435957257) (lf 1080969471201902603) (lf 8781650087062056714310) (lf 5435957257)) (node (lf 4228309031) (lf 12885639232) (lf 4228309031) (lf 4228309031)) (node (lf 6510288921) (lf 8855401037858544992332) (lf 6510288921) (lf 6510288921)) (node (lf 3195163) (lf 792708306576998408) (lf 3195163) (lf 3195163))) (node (node (lf 2214797333) (lf 123155503644696) (lf 2214797333) (lf 2214797333)) (node (lf 35738356162593) (lf 94565114003500) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 137998105485324) (lf 7181492323) (lf 7181492323)) (node (lf 3424599) (lf 972854491231813644) (lf 3424599) (lf 3424599))) (node (node (lf 2885984291) (lf 100066027552796) (lf 2885984291) (lf 2885984291)) (node (lf 7047159817) (lf 9150503893848021368884) (lf 7047159817) (lf 7047159817)) (node (lf 7584194667) (lf 137999044706330) (lf 7584194667) (lf 7584194667)) (node (lf 10200743947) (lf 891797393312579610) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 221195) (lf 864790088797028363) (lf 882802289357127728) (lf 221195)) (node (lf 11879702695) (lf 98967589650476) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 123152416636986) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781943) (lf 1130522267282505802) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 116557561544788) (lf 1269907) (lf 1269907)) (node (lf 8120623129) (lf 123159530176596) (lf 8120623129) (lf 8120623129)) (node (lf 1117015867454570648) (lf 8265105231896812109908) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211559) (lf 7969885227341442498568) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 8264952076524132401176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 9150503889449974857772) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 1130494775062216712) (lf 61029942616135) (lf 61029942616135)) (node (lf 3514795) (lf 8560199054298754662412) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499043) (lf 7822194192156302082076) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 1116991671688183860) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 127551201411104) (lf 132507192058063) (lf 132507192058063)) (node (lf 1116976279800709144) (lf 8191327230915257237530) (lf 1116976279800709144) (lf 1116976279800709144))))) (node (node (node (node (lf 1204357) (lf 85769020735499) (lf 118753162035232) (lf 1204357)) (node (lf 1400875) (lf 8264961085922410414108) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 864791191127326774) (lf 5436465223) (lf 5436465223)) (node (lf 13577312604388730732592) (lf 1130531060959739942) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6346382602072256233604) (lf 105557411708939) (lf 8191246185913173721150) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 123157382692916) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384967) (lf 8855392024062220468288) (lf 14564384967) (lf 14564384967)) (node (lf 210014640521278) (lf 8559919828922833928200) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108525703317) (lf 123152416636939) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124077) (lf 15435907174) (lf 4094124077) (lf 4094124077)) (node (lf 6510338135) (lf 1080981565830021206) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 6493920523659648335884) (lf 3391803) (lf 3391803))) (node (node (lf 120956816408724) (lf 8855301930079440338968) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217821735768159698950) (lf 9150666019036560490540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 1130511268005314572) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424627) (lf 792714901499150356) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 737291) (lf 972868784883367974) (lf 2483134469)) (node (lf 26941055131661) (lf 8855301932278463594524) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 1080963973643976758) (lf 6510223439) (lf 6510223439)) (node (lf 2023651) (lf 1130514568956166192) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 918839882200645643) (lf 999906875724660804) (lf 1695883)) (node (lf 12282388627) (lf 12885426234) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 8855473088855513284672) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 74772159660040) (lf 3178765) (lf 3178765))) (node (node (lf 12282224793) (lf 8486204919017992585240) (lf 12282224793) (lf 12282224793)) (node (lf 106115691372703) (lf 9150395803058917769260) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 1117019159478976602) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457357) (lf 7453178237092054122508) (lf 3457357) (lf 3457357))) (node (node (lf 14966841503) (lf 9150539907251877609496) (lf 14966841503) (lf 14966841503)) (node (lf 7047159879) (lf 7896071253637961613364) (lf 7047159879) (lf 7047159879)) (node (lf 61030211084387) (lf 137998642053140) (lf 61030211084387) (lf 61030211084387)) (node (lf 3506557) (lf 891794095449096212) (lf 3506557) (lf 3506557)))) (node (node (node (lf 581639) (lf 864785690750451723) (lf 972870983906623530) (lf 581639)) (node (lf 1433647) (lf 1035913683048022044) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1008922871206674490) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 1130512371275055172) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 112156226453515) (lf 8560262138778398425162) (lf 9731940489)) (node (lf 105015642841255) (lf 131954281152576) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441764505) (lf 112157300310092) (lf 119311441764505) (lf 119311441764505)) (node (lf 3375389) (lf 7969849198544423469064) (lf 3375389) (lf 3375389))) (node (node (lf 10268876937) (lf 136349643374616) (lf 10268876937) (lf 10268876937)) (node (lf 12953567408) (lf 7822284272944942678060) (lf 12953567408) (lf 12953567408)) (node (lf 15504007363) (lf 138000521404464) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 7453250294686092181516) (lf 3391835) (lf 3391835))) (node (node (lf 11208532131) (lf 116558702215196) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 8486457135990288580660) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194605) (lf 1130534358689366042) (lf 7584194605) (lf 7584194605)) (node (lf 83572212318232) (lf 7010528444612839030810) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1269899) (lf 954862086377865268) (lf 972874282441506864) (lf 1269899)) (node (lf 12819226795) (lf 112161729380396) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573217428) (lf 1117019159478976570) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121032793) (lf 118755108257872) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161240211) (lf 117657073041494) (lf 14161240211) (lf 14161240211)) (node (lf 8120705049) (lf 136353669906516) (lf 8120705049) (lf 8120705049)) (node (lf 50033349713947) (lf 9150548947436481200212) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 909801896888844296) (lf 3195179) (lf 3195179))) (node (node (lf 86871888846986) (lf 7527091320773662916632) (lf 86871888846986) (lf 86871888846986)) (node (lf 14161633475) (lf 954857686116761644) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780391) (lf 1130511267736879112) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457383) (lf 1071933684510752780) (lf 3457383) (lf 3457383))) (node (node (lf 12148121765) (lf 774704904928591900) (lf 12148121765) (lf 12148121765)) (node (lf 59928551710789) (lf 9150620987438333214772) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080995317645164718) (lf 1130507971080994852) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 810733698323546123) (lf 855780690384781344) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 1335435) (lf 11543085067) (lf 999917870841004064) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 954848888547131420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 8265060179407863906358) (lf 6375989323) (lf 6375989323)) (node (lf 16175186096) (lf 1130511270018580522) (lf 16175186096) (lf 16175186096))) (node (node (lf 7527046286980775231620) (lf 116553870163979) (lf 972881979022901310) (lf 7527046286980775231620)) (node (lf 1080969475564880044) (lf 136351522422836) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134471) (lf 8486466149786613104704) (lf 14430134471) (lf 14430134471)) (node (lf 3219847) (lf 6272559592575707807752) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626117) (lf 1117015862219309152) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 16643981418) (lf 4362575901) (lf 4362575901)) (node (lf 105784551419033653416149022) (lf 8855446079352376918102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522875) (lf 7453151215494289850380) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 918817892907712536) (lf 1302559) (lf 1302559)) (node (lf 117661570228418) (lf 7896026217641687826484) (lf 117661570228418) (lf 117661570228418)) (node (lf 9076870068535266164902) (lf 137998105182220) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408249) (lf 909808493555613716) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 8560289140584953397286) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 918820093004709916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 954868679756480570) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 1130531061630828592) (lf 2056403) (lf 2056403))) (node (node (lf 927837191354318986) (lf 963875879145439243) (lf 8560199086184591867974) (lf 927837191354318986)) (node (lf 93091568025196665124454420) (lf 15033172026) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882073) (lf 9150666030031676768320) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 7305658325498614562824) (lf 3293453) (lf 3293453))) (node (node (lf 14429905043) (lf 98966247473176) (lf 14429905043) (lf 14429905043)) (node (lf 105565935485086) (lf 8264961094718503436332) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401054597152) (lf 8855473106447699329120) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375445) (lf 8781343810401557757964) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293661) (lf 9150548914451132366872) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047094341) (lf 864790091615698996) (lf 7047094341) (lf 7047094341)) (node (lf 61030076801099) (lf 1130493676758532122) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408255) (lf 1071938082557263892) (lf 3408255) (lf 3408255)))) (node (node (node (lf 83572548509828) (lf 1008900880973791243) (lf 8560262121186212380714) (lf 83572548509828)) (node (lf 7449485359) (lf 1008892085552283676) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623812) (lf 1008923970718318650) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974903) (lf 1130534361507938372) (lf 974903) (lf 974903))) (node (node (lf 1204243) (lf 112159515033676) (lf 1071975465952673872) (lf 1204243)) (node (lf 16577454263) (lf 13690945612) (lf 16577454263) (lf 16577454263)) (node (lf 136904298930389) (lf 1008918473831350348) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490077) (lf 7305793433487435923464) (lf 3490077) (lf 3490077))) (node (node (lf 118757524668552) (lf 774702704831594520) (lf 118757524668552) (lf 118757524668552)) (node (lf 1597507) (lf 8855301941074556616748) (lf 1597507) (lf 1597507)) (node (lf 15235326117) (lf 138002266234954) (lf 15235326117) (lf 15235326117)) (node (lf 3539291) (lf 7453340366678639755276) (lf 3539291) (lf 3539291))) (node (node (lf 11476983971) (lf 126454307012636) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 963869282344288308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 138000520839200) (lf 7584211051) (lf 7584211051)) (node (lf 918817896196046872) (lf 7453340374375221149722) (lf 918817896196046872) (lf 918817896196046872)))) (node (node (node (lf 42334217805837) (lf 1008905281906409524) (lf 8191327243009885143088) (lf 42334217805837)) (node (lf 16040583343) (lf 123156845821996) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 7822338327135587500096) (lf 1761367) (lf 1761367)) (node (lf 136905708339416) (lf 138004279394384) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 46732801155093) (lf 117654858416139) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405189058732654616) (lf 14362165334) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 1558295504352788506) (lf 1117009263874228308) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 1044909887320621064) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 8264961083723387158552) (lf 18143888236565) (lf 18143888236565)) (node (lf 5704884293) (lf 963864885371519020) (lf 5704884293) (lf 5704884293)) (node (lf 128108608643271) (lf 1130522262853320712) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457387) (lf 8781695091172493295628) (lf 3457387) (lf 3457387))) (node (node (lf 10846928735012479320070) (lf 810733698726395932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124497688531386380) (lf 954863182198292534) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1974385) (lf 1130525563267301412) (lf 1974385) (lf 1974385)) (node (lf 864776894657298439) (lf 882809985133166624) (lf 864776894657298439) (lf 864776894657298439)))))) (node (node (node (node (node (lf 548869) (lf 918820095219302428) (lf 891820483057057824) (lf 548869)) (node (lf 127005875298467) (lf 8486313007608072929308) (lf 127005875298467) (lf 127005875298467)) (node (lf 120960038027460) (lf 1116992771199549494) (lf 120960038027460) (lf 120960038027460)) (node (lf 62129856716849) (lf 855775196517744678) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293082253) (lf 864791193341919286) (lf 7305793463174249873470) (lf 95118293082253)) (node (lf 11216124826914795126800) (lf 100067638165556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856315822162) (lf 918839884214009920) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2048220) (lf 1130531064717836382) (lf 2048220) (lf 2048220))) (node (node (lf 99516071190675) (lf 7114276871) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439015923739) (lf 868442) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 1035944469642133588) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 8560289124092278980616) (lf 3391797) (lf 3391797))) (node (node (lf 10478020867438799962124) (lf 954846689523875864) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 117111747289221) (lf 94565114265644) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608413863) (lf 1130488178260787212) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375473) (lf 7305604288900155785236) (lf 3375473) (lf 3375473)))) (node (node (node (lf 873787397950750852) (lf 12214951990) (lf 8191327236412815376420) (lf 873787397950750852)) (node (lf 783720904639398026) (lf 1116978477548388380) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 954863182601158710) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 1130522265135022122) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 123151745236999) (lf 8781623061066245931070) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 1035933474257322048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 8191020976244990836744) (lf 3482023) (lf 3482023))) (node (node (lf 7822122132367603810436) (lf 136348770959466) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738356244535) (lf 7822230229749414133804) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340830) (lf 9150666042126304673878) (lf 123160269340830) (lf 123160269340830)) (node (lf 3547567) (lf 8781316788803793485836) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 9150503878454858579992) (lf 6375596059) (lf 6375596059)) (node (lf 5436399685) (lf 864790088797077556) (lf 5436399685) (lf 5436399685)) (node (lf 8121032807) (lf 137998641659924) (lf 8121032807) (lf 8121032807)) (node (lf 3187075) (lf 7010528441314304147476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 16107266160) (lf 8191210146121038413866) (lf 13221601413)) (node (lf 95119232770189) (lf 8855392004271011168284) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1080969471201902650) (lf 1728595) (lf 1728595)) (node (lf 1126035161941164210) (lf 1130514569895690302) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5435957261) (lf 1008911878976176192) (lf 8560262136579375169606) (lf 5435957261)) (node (lf 12148048020) (lf 112163071557696) (lf 12148048020) (lf 12148048020)) (node (lf 5973385241) (lf 963882476483821644) (lf 5973385241) (lf 5973385241)) (node (lf 3293455) (lf 7010555456314998652936) (lf 3293455) (lf 3293455))) (node (node (lf 117659959279768) (lf 116558433779736) (lf 117659959279768) (lf 117659959279768)) (node (lf 35738356260913) (lf 963864884029112364) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101313240) (lf 1117019159479009382) (lf 15101313240) (lf 15101313240)) (node (lf 3539285) (lf 891789696731185164) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972919787536) (lf 9150593950447406153752) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7047159889) (lf 918833286070501428) (lf 7047159889) (lf 7047159889)) (node (lf 13355938164705535279146) (lf 1130511268944838682) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 702645106632753159) (lf 765696601867157530) (lf 702645106632753159) (lf 702645106632753159)))) (node (node (node (lf 83572548509828) (lf 1116987274916986924) (lf 8191210149419573297200) (lf 83572548509828)) (node (lf 7449468967) (lf 1080949679992946716) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785989) (lf 131948912263226) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 1130531063107223622) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 116554273030155) (lf 8781650096957661364312) (lf 10403094675)) (node (lf 8120623157) (lf 136353133035596) (lf 8120623157) (lf 8120623157)) (node (lf 1008925627905638552) (lf 1117004865827848268) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277089) (lf 8560172030501967134728) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 7527082313574408159256) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 8265060173910305767468) (lf 13356277955) (lf 13356277955)) (node (lf 15168209060) (lf 1130488177992351752) (lf 15168209060) (lf 15168209060)) (node (lf 3440993) (lf 7453376395475658784780) (lf 3440993) (lf 3440993))) (node (node (lf 8338730055520019054755) (lf 6715389547731715719196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532298) (lf 1035926877187555380) (lf 113263389532298) (lf 113263389532298)) (node (lf 7449960495) (lf 7852392480) (lf 7449960495) (lf 7449960495)) (node (lf 1008889885857349643) (lf 7969903251635556663322) (lf 1008889885857349643) (lf 1008889885857349643))))) (node (node (node (node (lf 548899) (lf 85771235835932) (lf 108857020432416) (lf 548899)) (node (lf 126456052375714) (lf 819740897981153308) (lf 126456052375714) (lf 126456052375714)) (node (lf 120960037978252) (lf 864791190053584950) (lf 120960037978252) (lf 120960037978252)) (node (lf 13577312605488510992432) (lf 1130514568285077542) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112710479093893) (lf 100064886997046) (lf 8781532989073698357310) (lf 112710479093893)) (node (lf 132503030849709) (lf 116560312827956) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 954868680159297600) (lf 122610110881991) (lf 122610110881991)) (node (lf 7449862207) (lf 5682227753418909384712) (lf 7449862207) (lf 7449862207))) (node (node (lf 117110136283283) (lf 131948912263179) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584825526706189451290) (lf 15033253984) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826911) (lf 1117009263874359380) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 6051198665889813790732) (lf 3277113) (lf 3277113))) (node (node (lf 121506572230797) (lf 7527136356769936703512) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 9150620983040286703660) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 1130496974353940492) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506545) (lf 8781343814799604269076) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483101701) (lf 12886040640) (lf 7305793449980110340134) (lf 2483101701)) (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 9150548930943806783542) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 855780694075883568) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 9329000506) (lf 8560181070686570725444) (lf 1695889)) (node (lf 12148170915) (lf 12214681654) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 8855446067257749012544) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 855758700152094728) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957885309060) (lf 7822122132363240767512) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228341807) (lf 8486313016404165951532) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 1117015860944044122) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 7010456379322219577356) (lf 3195211) (lf 3195211))) (node (node (lf 14966579355) (lf 8486457120597125791768) (lf 14966579355) (lf 14966579355)) (node (lf 5973352519) (lf 1116991671687921716) (lf 5973352519) (lf 5973352519)) (node (lf 136905372803303) (lf 1130507970007253012) (lf 136905372803303) (lf 136905372803303)) (node (lf 3416479) (lf 7969786154746709934100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 810742500255236140) (lf 7969885246033140170794) (lf 7231862348606289805445)) (node (lf 96768634470540) (lf 963856089278496796) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430150867) (lf 112157300195386) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 1044939575007182910) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1116998270033264704) (lf 8781695123058330501190) (lf 3288604689)) (node (lf 7986405415) (lf 123158187999296) (lf 7986405415) (lf 7986405415)) (node (lf 8120901657) (lf 9150548943038434689100) (lf 8120901657) (lf 8120901657)) (node (lf 3244315) (lf 7231979435594699227144) (lf 3244315) (lf 3244315))) (node (node (lf 1677893641) (lf 126454038577176) (lf 1677893641) (lf 1677893641)) (node (lf 4362575921) (lf 1080958476085575724) (lf 4362575921) (lf 4362575921)) (node (lf 1892579) (lf 16845283360) (lf 1892579) (lf 1892579)) (node (lf 3473751) (lf 7453232280287582666764) (lf 3473751) (lf 3473751))) (node (node (lf 2886000675) (lf 10469457948) (lf 2886000675) (lf 2886000675)) (node (lf 12101532535098593296452) (lf 7896161325630509187124) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7315742797) (lf 1130522264061280282) (lf 7315742797) (lf 7315742797)) (node (lf 10201686040) (lf 909811792090497050) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 352267) (lf 864790093830291508) (lf 7969876242132420296752) (lf 352267)) (node (lf 12819243183) (lf 100067101294636) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 1117015860944044090) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 1130525565817438282) (lf 16577650871) (lf 16577650871))) (node (node (lf 1466515) (lf 1080980466318344203) (lf 1466515) (lf 1466515)) (node (lf 4362510361) (lf 126458065109076) (lf 4362510361) (lf 4362510361)) (node (lf 1117015867454554264) (lf 8486466160781729382484) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227943) (lf 8191246156226359771144) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 8486313005409049673752) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 7896161321232462676012) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 1130496974085505032) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359079) (lf 8781559983183671934988) (lf 3359079) (lf 3359079))) (node (node (lf 11611185315) (lf 7895981168451274506268) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 8486511179185817124916) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058031) (lf 138004279394336) (lf 132507192058031) (lf 132507192058031)) (node (lf 10469212171) (lf 8560262112390119358490) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1335429) (lf 85771235967004) (lf 122052099571744) (lf 1335429)) (node (lf 32438747504683) (lf 8855256896282189807644) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 8855301946572114755638) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074417) (lf 1130534359494672422) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7526974222789667537028) (lf 105562444922938) (lf 8560181067388035842110) (lf 7526974222789667537028)) (node (lf 132503030833297) (lf 126455917625396) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577667287) (lf 9150539929242110165056) (lf 16577667287) (lf 16577667287)) (node (lf 210014103650366) (lf 5682263782215928414216) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 99516071190661) (lf 123154631311456) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124061) (lf 131956831289446) (lf 4094124061) (lf 4094124061)) (node (lf 6510338127) (lf 1117010363385856086) (lf 6510338127) (lf 6510338127)) (node (lf 3440955) (lf 7010429357724455305228) (lf 3440955) (lf 3440955))) (node (node (lf 120956816408716) (lf 9150449835259330035736) (lf 120956816408716) (lf 120956816408716)) (node (lf 127007486173379) (lf 7084369478396991160372) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394278) (lf 1130512367516958732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506547) (lf 855765297221861396) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630618117) (lf 1138778) (lf 1071947978161913894) (lf 4630618117)) (node (lf 59926672416811) (lf 9150449837458353291292) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192783) (lf 9150593966940080570422) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 96764875636784) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 918839886428602432) (lf 1044942872669454404) (lf 1433759)) (node (lf 819754100241744018) (lf 14227767354) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287348761) (lf 9150620994035402981440) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195149) (lf 999873890375434248) (lf 3195149) (lf 3195149))) (node (node (lf 14429708441) (lf 8855139800492854706200) (lf 14429708441) (lf 14429708441)) (node (lf 864796144030826654) (lf 819749694074175532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332287299617) (lf 131948912394330) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490125) (lf 693631313797922828) (lf 3490125) (lf 3490125))) (node (node (lf 35736342732825) (lf 963853889181499416) (lf 35736342732825) (lf 35736342732825)) (node (lf 5973270537) (lf 864790090541957172) (lf 5973270537) (lf 5973270537)) (node (lf 61030211084363) (lf 1130525562193559572) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539325) (lf 7969885233938512265236) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122313) (lf 864785695783780396) (lf 1044928579018293290) (lf 1122313)) (node (lf 3288719403) (lf 85769021243420) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1035944469373550650) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 1130514570298343492) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 112159514902604) (lf 8781623067663315697738) (lf 11879456909)) (node (lf 12819292339) (lf 136352327729216) (lf 12819292339) (lf 12819292339)) (node (lf 136904298930391) (lf 1080976068271882316) (lf 136904298930391) (lf 136904298930391)) (node (lf 3391773) (lf 8191210127429340741640) (lf 3391773) (lf 3391773))) (node (node (lf 14563877013) (lf 7527046284777389129752) (lf 14563877013) (lf 14563877013)) (node (lf 1581246) (lf 8265006130714777223212) (lf 1581246) (lf 1581246)) (node (lf 15504007331) (lf 138001460928574) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 8191120057635816423436) (lf 3440987) (lf 3440987))) (node (node (lf 11476967587) (lf 117658213859356) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 954862084163272756) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 137999715434528) (lf 7315497005) (lf 7315497005)) (node (lf 864774695634010123) (lf 765696604417376282) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 1400971) (lf 963869282075574283) (lf 999895880608383024) (lf 1400971)) (node (lf 16040452267) (lf 116559775957036) (lf 16040452267) (lf 16040452267)) (node (lf 972894631594852500) (lf 131948912394298) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13872496543863466164312) (lf 138003205521488) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 1008923970718318603) (lf 1220629) (lf 1220629)) (node (lf 1405158271735988248) (lf 14362034262) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1558297154224275530) (lf 1008922871206723668) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 8560199052099731406856) (lf 3309867) (lf 3309867))) (node (node (lf 85772310036618) (lf 7822239225953552613400) (lf 85772310036618) (lf 85772310036618)) (node (lf 15235375299) (lf 8855392013067104190508) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1130512367248523272) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 8191327223218675843084) (lf 3359083) (lf 3359083))) (node (node (lf 11611185285) (lf 8855211860285916020764) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 1116991671688314932) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436039342) (lf 1130512369127571492) (lf 131957436039342) (lf 131957436039342)) (node (lf 810733704162213916) (lf 96762392346656) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1597579) (lf 11543863340) (lf 1044953867785797664) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 85767947239452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 918834386655871030) (lf 7449731147) (lf 7449731147)) (node (lf 132507124957360) (lf 1130512369530224682) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 253969) (lf 116557561364538) (lf 999903577189777470) (lf 253969)) (node (lf 1080961229026328720) (lf 12214288438) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068487) (lf 963875880487796800) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 7010429355525432049672) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 126453166194790) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 136355548954736) (lf 4094074925) (lf 4094074925)) (node (lf 123710025162959) (lf 9150593984532266614870) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244351) (lf 666609716033650700) (lf 3244351) (lf 3244351))) (node (node (lf 2214846491) (lf 8265060162915189489688) (lf 2214846491) (lf 2214846491)) (node (lf 126457663250626) (lf 819754094268170292) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076870067985174806694) (lf 1130525561656688652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424633) (lf 81369229426708) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 15436177510) (lf 7010555475006696325162) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 9150503880653881835548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7584096337) (lf 105559156588602) (lf 7584096337) (lf 7584096337)) (node (lf 2056371) (lf 1130534360165761072) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 105559156588555) (lf 972886377069412422) (lf 1187857)) (node (lf 99517816152213) (lf 15435874362) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 8265096220299510841420) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 747672310303211528) (lf 3162383) (lf 3162383))) (node (node (lf 14429905055) (lf 100065759117336) (lf 14429905055) (lf 14429905055)) (node (lf 864796144030826654) (lf 8855256905078282829868) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212121) (lf 9150621011627589025888) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391829) (lf 747674506507845644) (lf 3391829) (lf 3391829))) (node (node (lf 53328528744465) (lf 1008889885857890328) (lf 53328528744465) (lf 53328528744465)) (node (lf 5436383241) (lf 8855301945472603127860) (lf 5436383241) (lf 5436383241)) (node (lf 61030076604459) (lf 1130494776270176282) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441023) (lf 8191327227616722354196) (lf 3441023) (lf 3441023)))) (node (node (node (lf 83572548509828) (lf 1008900883859898412) (lf 8781623050071129653290) (lf 83572548509828)) (node (lf 3154468903) (lf 9150593952646429409308) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623764) (lf 1117010363385823290) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798679) (lf 1130514570432561222) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 1080976070084001868) (lf 1044957166320730192) (lf 1812111379)) (node (lf 16577388711) (lf 123158993305676) (lf 16577388711) (lf 16577388711)) (node (lf 123709622493337) (lf 8855446073854818779212) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522845) (lf 7453367386077380771848) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 8264916047727113371672) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 9150449846254446313516) (lf 5033730115) (lf 5033730115)) (node (lf 15637979301) (lf 16845283408) (lf 15637979301) (lf 15637979301)) (node (lf 3277151) (lf 7969849200743446724620) (lf 3277151) (lf 3277151))) (node (node (lf 12013854883) (lf 10469851164) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 8265105214304626065460) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584211047) (lf 138001460477984) (lf 7584211047) (lf 7584211047)) (node (lf 954846689523597323) (lf 7969849208440028119066) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 80999653353768227677749252) (lf 98965375500340) (lf 8560262124484747264048) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 126455380754476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 7896125303430559924288) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712007896) (lf 138004682096720) (lf 16712007896) (lf 16712007896))) (node (node (lf 46732801187861) (lf 1117010364661170262) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638710399003) (lf 131955757547606) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765570287405265141786) (lf 8486511196778003169364) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178801) (lf 1071931485487497224) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 8486322012608304431128) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 8855401020266358947884) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643239) (lf 1130525561388253192) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506539) (lf 6125012668180596998164) (lf 3506539) (lf 3506539))) (node (node (lf 10847144907794593103878) (lf 7084360458003596869660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124496039062568972) (lf 100061598400566) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856946257) (lf 1130531060825522212) (lf 62129856946257) (lf 62129856946257)) (node (lf 864776894657298443) (lf 104458973855776) (lf 864776894657298443) (lf 864776894657298443)))))) (node (node (node (node (node (lf 286731) (lf 954848888546885643) (lf 107757508788256) (lf 286731)) (node (lf 127005875364007) (lf 810733701947621404) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713499443340) (lf 7527136373262611120182) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129722499121) (lf 1130507971215212582) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112710479126669) (lf 918834388870463542) (lf 882809985938522174) (lf 112710479126669)) (node (lf 91882494649641645491191824) (lf 12080070708) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104419557713788998) (lf 8855355995265201438784) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986864223) (lf 1130534363252768862) (lf 7986864223) (lf 7986864223))) (node (node (lf 117108257235091) (lf 7114276875) (lf 117108257235091) (lf 117108257235091)) (node (lf 11584834534455804051498) (lf 16107044954) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832803997) (lf 8855473099850629562452) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 8781695088973470040072) (lf 3522869) (lf 3522869))) (node (node (lf 10478020865789331144716) (lf 83568923983896) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758931077) (lf 1116987273641672748) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526599) (lf 137998104789004) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408241) (lf 7453178241490100633620) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1089541) (lf 475147) (lf 7305766428382346068006) (lf 1089541)) (node (lf 95669055742090) (lf 7822284264148849655836) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966972619) (lf 8265096208204882935862) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 1130525563669954602) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 123154631229498) (lf 891820483728162884) (lf 1187979)) (node (lf 3959857203) (lf 12214550582) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 105560230543424) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 8559955857719852957704) (lf 3514795) (lf 3514795))) (node (node (lf 7822230220957885309074) (lf 1117024658312331376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362592315) (lf 7896017206044386557996) (lf 4362592315) (lf 4362592315)) (node (lf 123160269275294) (lf 1035951066443415642) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227975) (lf 693631310576697356) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 7896161310237346398232) (lf 6375858207) (lf 6375858207)) (node (lf 5973270597) (lf 1008905279020417076) (lf 5973270597) (lf 5973270597)) (node (lf 8121098345) (lf 1130493676355878932) (lf 8121098345) (lf 8121098345)) (node (lf 3219847) (lf 7453250299084138692628) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 16643981319) (lf 8560145027595900534826) (lf 11074183301)) (node (lf 97318390243469) (lf 9150539909450900865052) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1116998268757737530) (lf 5839167571) (lf 5839167571)) (node (lf 991349) (lf 138001460625470) (lf 991349) (lf 991349))) (node (node (lf 2214731785) (lf 105560230330379) (lf 8781623065464292442182) (lf 2214731785)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 8265105227498765598796) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 7231916385199915925512) (lf 3326223) (lf 3326223))) (node (node (lf 117659959279762) (lf 117657945423896) (lf 117659959279762) (lf 117659959279762)) (node (lf 4362592305) (lf 94564040261676) (lf 4362592305) (lf 4362592305)) (node (lf 15101296856) (lf 9150666050922397696102) (lf 15101296856) (lf 15101296856)) (node (lf 3359063) (lf 909804095509102604) (lf 3359063) (lf 3359063))) (node (node (lf 1335331) (lf 94568469331996) (lf 1335331) (lf 1335331)) (node (lf 5973352457) (lf 918833287144243252) (lf 5973352457) (lf 5973352457)) (node (lf 13355929156955920744490) (lf 1130512368456482842) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 702645106632753163) (lf 855768595756744730) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 1138699) (lf 819754097556504628) (lf 8560145030894435418160) (lf 1138699)) (node (lf 7449600047) (lf 1116978477548781596) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 136347495645242) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 1130534361642156102) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1008922874092453972) (lf 8781695132953935151192) (lf 12013707411)) (node (lf 4362526745) (lf 117661971955796) (lf 4362526745) (lf 4362526745)) (node (lf 9150593986187843240088) (lf 9150666036628746534988) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3309861) (lf 8781532959386884407304) (lf 3309861) (lf 3309861))) (node (node (lf 50031738707987) (lf 7822230218754297856024) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 918828889097732140) (lf 13624713411) (lf 13624713411)) (node (lf 15570862244) (lf 137997836353544) (lf 15570862244) (lf 15570862244)) (node (lf 3473761) (lf 891789697402585100) (lf 3473761) (lf 3473761))) (node (node (lf 1351717) (lf 774704901707366428) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 98963160776756) (lf 112163810721930) (lf 112163810721930)) (node (lf 7449927727) (lf 16844980256) (lf 7449927727) (lf 7449927727)) (node (lf 1008889888743620632) (lf 1044919782925271066) (lf 1008889888743620632) (lf 1008889888743620632))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892084880637963) (lf 972886377069330464) (lf 77978150488493595035746308)) (node (lf 126456052433063) (lf 7084369465202851627036) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695823) (lf 8265006136212335362102) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 137999850012710) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112711552835717) (lf 1008906381418037302) (lf 891817185193279550) (lf 112711552835717)) (node (lf 132504104607919) (lf 117659824472116) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967054551) (lf 8265096213702441074752) (lf 14967054551) (lf 14967054551)) (node (lf 210014640652382) (lf 630578716770140168) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86321931657349) (lf 136348770959450) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575931) (lf 131956428636256) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034775) (lf 1035945568885227606) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309881) (lf 6124985642184786214924) (lf 3309881) (lf 3309881))) (node (node (lf 121506572181645) (lf 7822284261949826400280) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912860231) (lf 1080958476085968940) (lf 6912860231) (lf 6912860231)) (node (lf 135805726941351) (lf 1130500272888872972) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359091) (lf 747678904554356756) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 882796791798988838) (lf 4630585349)) (node (lf 26941055131685) (lf 8486367050803601473564) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1008906378532306998) (lf 16040845519) (lf 16040845519)) (node (lf 13651122103079349665842) (lf 1130507971886301232) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302667) (lf 131948912001035) (lf 8781541999571487998020) (lf 1302667)) (node (lf 12148170899) (lf 131953610063926) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 9150593972437638709312) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 882780298318970888) (lf 3260681) (lf 3260681))) (node (node (lf 12282175635) (lf 7895909108658213191704) (lf 12282175635) (lf 12282175635)) (node (lf 96111964126363120197550110) (lf 810742498040643628) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018385) (lf 126450951569498) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342667) (lf 7231817308207136849932) (lf 3342667) (lf 3342667))) (node (node (lf 1564831) (lf 954846691000483864) (lf 1564831) (lf 1564831)) (node (lf 7047094343) (lf 7527136372163099492404) (lf 7047094343) (lf 7047094343)) (node (lf 16712081641) (lf 1130511268542185492) (lf 16712081641) (lf 16712081641)) (node (lf 3441021) (lf 8781442893991406600212) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 94561892663307) (lf 8560181056392919564330) (lf 73735)) (node (lf 95119165653132) (lf 9150548916650155622428) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916739) (lf 1117004865827602490) (lf 14295916739) (lf 14295916739)) (node (lf 991351) (lf 1130531062570352702) (lf 991351) (lf 991351))) (node (node (lf 5436088337) (lf 954875280517398604) (lf 972888576092667978) (lf 5436088337)) (node (lf 34638307680295) (lf 126456722931776) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509781) (lf 1008918473160212556) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277083) (lf 7305766411889671651336) (lf 3277083) (lf 3277083))) (node (node (lf 2214797321) (lf 10201415704) (lf 2214797321) (lf 2214797321)) (node (lf 4362477601) (lf 1116987273641410604) (lf 4362477601) (lf 4362477601)) (node (lf 1859779) (lf 137999716098084) (lf 1859779) (lf 1859779)) (node (lf 3490135) (lf 7010528436916257636364) (lf 3490135) (lf 3490135))) (node (node (lf 3422904355) (lf 105563585773596) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 954862083089530932) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 1130525562596212762) (lf 7315742765) (lf 7315742765)) (node (lf 774702708119928856) (lf 84667764310042) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 614411) (lf 918833289358835764) (lf 891809488611885104) (lf 614411)) (node (lf 16040468655) (lf 11543199788) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 126450951569466) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 1130531063375659082) (lf 2039929) (lf 2039929))) (node (node (lf 1728659) (lf 1117009265149542484) (lf 1728659) (lf 1728659)) (node (lf 8120705077) (lf 14227947604) (lf 8120705077) (lf 8120705077)) (node (lf 52232909905947) (lf 963886875604074580) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 8560181037701221892104) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 8855247886883911794712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 954857685043019820) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1130500272620437512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408231) (lf 972854491232206860) (lf 3408231) (lf 3408231))) (node (node (lf 12148056227) (lf 774704903854850076) (lf 12148056227) (lf 12148056227)) (node (lf 59928820162635) (lf 9150593965840568942644) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957436235982) (lf 138004682096672) (lf 131957436235982) (lf 131957436235982)) (node (lf 10470121500) (lf 855777391849848864) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1597573) (lf 1080949679992307723) (lf 127550328799264) (lf 1597573)) (node (lf 58827831877675) (lf 864776894657544220) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 9150449851752004452406) (lf 7449747535) (lf 7449747535)) (node (lf 16175186152) (lf 1130500274902138922) (lf 16175186152) (lf 16175186152))) (node (node (lf 7527046280383705464964) (lf 112155286781963) (lf 8781541996272953114686) (lf 7527046280383705464964)) (node (lf 132504104607889) (lf 12080463924) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 963875879414054976) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 666607513789169672) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235077) (lf 1080987063388209163) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575925) (lf 136354877866086) (lf 4362575925) (lf 4362575925)) (node (lf 6376087639) (lf 8486511197877514797142) (lf 6376087639) (lf 6376087639)) (node (lf 3473723) (lf 7231790286609372577804) (lf 3473723) (lf 3473723))) (node (node (lf 990878240020267148) (lf 7822338305145354944536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044291) (lf 7527091336166825705524) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 1130514566540247052) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3252619) (lf 882786895388737556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 8191327237512327004198) (lf 4630683653)) (node (lf 24741897609229) (lf 8265060165114212745244) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 1080963973644107830) (lf 6510223437) (lf 6510223437)) (node (lf 2023603) (lf 138000521101360) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 954868679756480523) (lf 8191327254005001420868) (lf 1695903)) (node (lf 1482805) (lf 14362001466) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 1080969471202246720) (lf 8120901719) (lf 8120901719)) (node (lf 3244301) (lf 1044909887320227848) (lf 3244301) (lf 3244301))) (node (node (lf 14429905049) (lf 9150287705672744402968) (lf 14429905049) (lf 14429905049)) (node (lf 105565935550638) (lf 7084369473998944649260) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401457315920) (lf 136347495776346) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178833) (lf 7969687071156861091852) (lf 3178833) (lf 3178833))) (node (node (lf 53328528777241) (lf 8265105198911463276568) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047012361) (lf 8265006135112823734324) (lf 7047012361) (lf 7047012361)) (node (lf 61030211084331) (lf 1130534358286712852) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359103) (lf 972858889278717972) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9739988966106397196292) (lf 954857688331354156) (lf 1071950177185169450) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 1080949679992815644) (lf 3288719399) (lf 3288719399)) (node (lf 963886882651390098) (lf 1117009263874179130) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974951) (lf 138001863278660) (lf 974951) (lf 974951))) (node (node (lf 11879456905) (lf 1008918476045942860) (lf 999917870841004112) (lf 11879456905)) (node (lf 12282388647) (lf 116561923440716) (lf 12282388647) (lf 12282388647)) (node (lf 123709622509721) (lf 1117004865827717196) (lf 123709622509721) (lf 123709622509721)) (node (lf 3440925) (lf 8560145008904202862600) (lf 3440925) (lf 3440925))) (node (node (lf 14563877001) (lf 7822194189957278826520) (lf 14563877001) (lf 14563877001)) (node (lf 12953567408) (lf 8486367059599694495788) (lf 12953567408) (lf 12953567408)) (node (lf 15638225093) (lf 138001863581764) (lf 15638225093) (lf 15638225093)) (node (lf 3473755) (lf 792710505600253964) (lf 3473755) (lf 3473755))) (node (node (lf 12013838499) (lf 10469720092) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 8855392017465150701620) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 137999849668640) (lf 1957999) (lf 1957999)) (node (lf 864774700667502616) (lf 8191120065332397817882) (lf 864774700667502616) (lf 864774700667502616)))) (node (node (node (lf 1663115) (lf 98962086723595) (lf 1044931877553176624) (lf 1663115)) (node (lf 12819226791) (lf 117659287601196) (lf 12819226791) (lf 12819226791)) (node (lf 990909030104334484) (lf 136347495776314) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712122600) (lf 122053643190352) (lf 16712122600) (lf 16712122600))) (node (node (lf 29139004497941) (lf 1008923973604081750) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308769138041061400) (lf 123159664394326) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 1558297154224275482) (lf 1035944469373599828) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326251) (lf 972852292208951304) (lf 3326251) (lf 3326251))) (node (node (lf 86871821664394) (lf 7896026202248525037592) (lf 86871821664394) (lf 86871821664394)) (node (lf 8338874188302428700867) (lf 9150539918246993887276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 1130514566271811592) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391851) (lf 8560262104693537964044) (lf 3391851) (lf 3391851))) (node (node (lf 12148056197) (lf 9150359765465805717532) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 9150666023434607001652) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317645164718) (lf 1130514568150859812) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 819740897712504843) (lf 972874282441244704) (lf 819740897712504843) (lf 819740897712504843))))) (node (node (node (node (lf 1335443) (lf 12080021515) (lf 1071975465952673824) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 1008892084880883740) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 8855355989767643299894) (lf 6375989319) (lf 6375989319)) (node (lf 16175136944) (lf 1130514568553513002) (lf 16175136944) (lf 16175136944))) (node (node (lf 647185) (lf 117653516009483) (lf 1044939574134571070) (lf 647185)) (node (lf 1080969475564880016) (lf 105565330604086) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967038151) (lf 8855401031261475225664) (lf 14967038151) (lf 14967038151)) (node (lf 3318163) (lf 7305577260705321746440) (lf 3318163) (lf 3318163))) (node (node (lf 117110136348821) (lf 1080990363735162982) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 810742494819418156) (lf 4094074909) (lf 4094074909)) (node (lf 123710025162911) (lf 9150621006130030886998) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277119) (lf 7969660049559096819724) (lf 3277119) (lf 3277119))) (node (node (lf 4228128799) (lf 8486421091800106762264) (lf 4228128799) (lf 4228128799)) (node (lf 126458200121538) (lf 8264961099116549947444) (lf 126458200121538) (lf 126458200121538)) (node (lf 1908841) (lf 1130531059214909452) (lf 1908841) (lf 1908841)) (node (lf 3449251) (lf 972858889278324756) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 1138794) (lf 7453340383171314171946) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 7896161312436369653788) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223377) (lf 1008911876090232890) (lf 6510223377) (lf 6510223377)) (node (lf 1859795) (lf 1130511271360757822) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 105562445135936) (lf 999907975236288582) (lf 1140957193)) (node (lf 12148162724) (lf 868410) (lf 12148162724) (lf 12148162724)) (node (lf 66526963769429) (lf 954875278302806092) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 7231889363602151653384) (lf 3211535) (lf 3211535))) (node (node (lf 100066162573458) (lf 10201022488) (lf 100066162573458) (lf 100066162573458)) (node (lf 105015575691422) (lf 9150404810258172526636) (lf 105015575691422) (lf 105015575691422)) (node (lf 123709958095064) (lf 1080987063388291168) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424597) (lf 765688905285763084) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293657) (lf 83569997987864) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047159877) (lf 9150449850652492824628) (lf 7047159877) (lf 7047159877)) (node (lf 58830516477995) (lf 1130496975293464602) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473791) (lf 8560262109091584475156) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9664798852) (lf 94565113888779) (lf 7231979457584931782704) (lf 9664798852)) (node (lf 4228243499) (lf 1035913683316555804) (lf 4228243499) (lf 4228243499)) (node (lf 12544308434414017740820) (lf 123151745499194) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 138001997496390) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 1117004867103031372) (lf 1071978764487606352) (lf 3422773267)) (node (lf 1107989974220161190) (lf 126457528238156) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762026649) (lf 9150593979034708475980) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178785) (lf 882780299124572168) (lf 3178785) (lf 3178785))) (node (node (lf 50029859676187) (lf 8486276976612030644248) (lf 50029859676187) (lf 50029859676187)) (node (lf 5033746499) (lf 7822338316140471222316) (lf 5033746499) (lf 5033746499)) (node (lf 15571108036) (lf 138003608412254) (lf 15571108036) (lf 15571108036)) (node (lf 3318163) (lf 8560145011103226118156) (lf 3318163) (lf 3318163))) (node (node (lf 15235080355) (lf 131951865233436) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 8486466143189543338036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 138001863180320) (lf 7584211023) (lf 7584211023)) (node (lf 83568923705355) (lf 882790194729222170) (lf 83568923705355) (lf 83568923705355)))) (node (node (node (lf 81000833945388945089052676) (lf 1116991672963498036) (lf 8781623053369664536624) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 11543593004) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 918839883140268096) (lf 52232641470535) (lf 52232641470535)) (node (lf 892989) (lf 999917872384557144) (lf 892989) (lf 892989))) (node (node (lf 83417800140907063963435012) (lf 123151745499147) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064422427) (lf 136353804124246) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305045) (lf 1008922871877861460) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 8191327221019652587528) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 819738702179123224) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 9150548925446248644652) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 1130531058946473992) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539307) (lf 6272586620770541846548) (lf 3539307) (lf 3539307))) (node (node (lf 10847144912193109417990) (lf 7822230220953321111580) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12249124497688531337228) (lf 1008906378532044854) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856946225) (lf 1130534359360454692) (lf 62129856946225) (lf 62129856946225)) (node (lf 864776899690758172) (lf 972881979022753824) (lf 864776899690758172) (lf 864776899690758172)))))))
set_option maxRecDepth 524288 in
private def p40032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4756141914103f51ba63d286e88d370ce48ea8075015e1a6c12751d5867247d412781af0d370ce48f78def04da3684116833b068247e434d817902fa476c6e9469b8182472403481c10dc21a6c35a807d004e00c40148db723aa36028fcc1490296053c6db8d81008e452a8fbc7a70d9547d619c91ef04da09041158015003e47d40d7833aa3eb475c6ff8339045a18f41a082bf1b4200cc6f780c1239201a43418dd3032a05f403e89c90d6a0ae434d8db70dc2048c0a481c0a3df0934128807504e647ba8f9c25123df075411551ed867202a4055833b05220d628eed1490802399c72d83a51cf9470e05286cb0f4e1afa19cc1af0671469e06691e8867337bc8d3833902f247748ed83591ba60cec05591b6a34f37bc0a4814b029e36dc6c0803b234e016a19cd1cb1c56476416c8e1504ba073402882c71bde472419c80ab017a0cec1a091ec8673472c715833923e2476416c8e1504ba073402882c71bde472403691c323de47ac1368e3ca3e31a0c0388073032a205410b87f8a3df01441a791ed83f6070437487a50dbd47ae19d80bb0682103c8f4c1c123cf02948f2d1bb0dbd470e6f786830182031c6d08d8100e200e48e1809323c7064c8f0c15300b9477e01c805ea3bb05e48ed8dd3236e05f406a8da0a3b701cc0b951b7a36e05f40388da0a3b30cdc19f826d06b1475e0d5919ca3ab054c8a551cb80ea472a8e9c0cf1cf944d603b9134a3a31a7c37851cf8f761dde3d68776a39b1bc4052869f0d89472e1398226a393066c0ce8dd3238f01cc8e151c5839a07ea8e1c0eb02ed470614191bf814a46f637e91bb8f4a1af28dcc0d105061bf434b86bd014a104420986a2a36f05e40bd817d1b6e36848dac0410125466e20f841b0d47399c8a48e7086731a8c19c919aa347468c02f51b3815202ac19f519b8c7a2a0c5368a79103a29bc17282eb14d624e416081050222271c0ba919aa36309dc8d6c1d304111a8e19c86310d46004c33c81af028e136409f46a38d4616bc2cf8339235a157472d8323235636045368a7f1502196c2e583bd22b3456434851ad8c7a18c433c82bf14da29e453582e312721364270852114ee145c74346a38c6219da19cc339235a360219cc3390c6219dc19c83230b3e16bc2d58a8114fa1a8c53f51af84ee25860e9820a8f131efc3b8c60d0d4b1a943c4433992c20ce454146a98a1a150a351c5cb0a96195c34887b70f7a1aa435187850ee2182c1d88576a35b468c8d5c05f235302a48d3c0ab01ae46961ac833aa34718e401e803f0ac9468601f805e8673167c19c84a706463a22883c0d300b93a263278691168b441c33a496195063a242d3861715010ce674183391d120f1473e433992c20ce45a28b90a33f005c5c6c02303f12d162cf89611d062d145c985a9171a195c2a5919f0f7a1a8c3b88577075a39f28cfc3230d212d164b08b870b3e0c8c2e58b450c161e1435487750f6e1a5434885170c4a2dfc2e084f1035e04ec8ce8dd2968b3a0c1d683b9078e10e421e8e671cb636045b58b8b229200fc89589ed81a6017a4b0c1af12c23a0c266919f025e46746e986830c7612dc2618b79168a2db40b18473022627b28cfc4b712b12586741863b0c6204dc09d91a11cce12944b08e7100ee109c1f48367074e396a4b0ce83233e13344b083d309860e9c4aa89570706396a8d0d19d1ba63a0c8a4849f1ce23a1c278919f899a256a8cec07302ed466e0b18dd2a3330d94341839d085614fa19cc6310cf10cde19c80b5066d465e13d85f9016e0cea8cac50508e1464e2688678a32307740ef86448d4f1a9c3d1518f836e14e2043c0870819463632885a50ce9060e0b18182a317193c34947058f5a1c128c4c1112309461e32e83910905461615582c0a3070ac401251818cce19e28bfd1750a7145f689d8024a2f7199426c8678a2f3196c34951778a6e45d639e87ad0ec545ce22684d30a0e044c239517182320b023c9c7930c5d1b5e36b873f8f3e1cfa8b7c5ad22db198c33b516b8eb21dac38c47518f721d428b4c7510f721e628b3c48322cb1cec3a3c7b90e8d458e14b828f0175458628480870329457e1388224a2bb14141c18404a2b71a3c8acc60b22af1edc3dc8784a2ab14dc3ce879f0ec9454e32484ab088e116a8a8c01300420e2a8a7c07503aa45361398224a297035c02d514980ee10941b683e8a28f038c0915145a28a3bdc1d78eeaa28b44fc77d83b31dd1450e14291418dd21e9437e513f878a0eb4777457b8af6160c322513d8166009289dc1d703b2191289cc425073544de03b8d7d226b109c1f451338cca1482898c6170c3e09bc897c42f017544b60748456a257140420451298cc619ea893c411088544960718124a2471404206512181ae017a88fc26f0bed44763418546a23735dc2788d7c8a4b0d941ce45218a4a02dc290511988a6115432182bf222f07dc0f78024a22b1424342511387a61734888c4f50d021d44887c7b90f51443613a8226a21717341e985c4847708ec34086fb0f161ec2884c5010d09441e3cc91058f721eda881c44f08a2009287fd0ff2203173c58c50ff950243f60f98a98a1f7174c1408612a1f30aa4192830f060d43de287844b09e943d62e883f8a1e743bc17490f1955212cc55250ef959212cc56650ed85d22aba33ac6470ce943ae21c843d19bd) (q (ReplayFast.packedGroup 6 0x15a42fd81fd26834504144533f8456376299ec7910c5d4cee1938a9ca67307341819337845a086a5fec32917f94cd6606832b18794cce11691b4a657013c995533186060cba953c0b5015e071c0e692a6a65f390c996c3b11c8d4cae0168056a64f00a499353298ad217e2993c17d00f94c9671592dd1bfd4c8e1d88e0ea643097c12a8e2ea63f031c98ec0cb1bcd4c6e73691491cb30fa473183670756396298cc0b7016a106420e8e631d0e4c5e2c885f8a62b16f473653138bf2164472f531184ce38aa987d2e10bf618642c88e1d1c623784721825f01924c361a58288a61702dc05a85810bf148ce9198e26a613108c8cd5307a42207fa982cded0c2a37ba5fec32717f94c0e6f191491bc14c0636187830e3d4bfe6ec92dd1ba9479605291e503894bf61168298a5f7106c05252f98836105420f92671c894bde136929c8deb1d7c37a52f58c2a17c2979c26f0bf14bbe9778dd2a5bb075496e52f18362123c0a052ef860638aa974c1a300d64ba2976c0710486089a975c6150be94ba619781690e421d7c3685247a48e0292973c043048a07540fc52e584de185a971ce17060638ba970c075257d4b7e06a8298a5bb01d41208228a4e749cc0e04dab808e369e0e981f8805700a40158da71b061ce46d552db81520a6296cc6ad0d6d4b5e181821aa5ab112c28784f6a5a706ac968c26d06754b3e036821aa56f4adc05252cd8bd6185a0b9c0730d0609ac14c80a901aa05cc965d19d01ca0662964c251049e4b1e134822aa58b105420d841f24ce378a961c7bb0e271eb438952c18b5619da929c63d0c620b7a35dc6f50ebe1aea39cc07101aa091c92946a18d421ce295fc1db04e208aa95ec26b04114aee340879b0f5a1eaa95cd1e703854ade3c186c2a56b0c8c1aa52178152485a353c6a70e854abe13591aca55b1eec3a9c7ad0ea51e763cf879ca5571b140524da3957e368c19183272555368e6d191c71b71368e9548da3129e4abc95691d90f761eb43a98b05026e2bec225851709ed368e95481490296053c8e38da31aca00ec8d4805aa5671d3c3b587c08e7b1eb439e52af960a1a0c0d581b3255e373a958c11105814ab65828683255a2c6c8c5850d255f144428b8b0d15f6135c2a052ad8c6219e426c84e115f64a8458652ab86aa2b42954d1c71b854a9e1158e18a54b01448e281fb246636fa951c2890bf617ba950c6590a261a4a94fce45083a394294ec1ab067d4a6e0e38228a5330b2c6de51c78352471a949c2a906560c223d4c7a90d011ede3dc87b7231547fe13f86390c624a4c8e4920514fe47fc2ed85950b522a0294bcdbf0b7a372294ad11b1ac914660b285191b9d4a4e13d81af06764a4613f8358a51f095412b8e00a51b10bc293528b86be003a944c03b00c14a1e20f841b24d549160699244a50b03948eb51b5815202bc8da4da59b4a4a146c1817b1b094a160c0817d1b4536966d28db902fe361a941c03d00c14a06210841d082e499c6cb89ed807227b234ece1f2292387234bc05104b60294360869d0dda1af434b86fd24624714163833706821774144527f80ea09cc113822b045a071c8fe527d839a15d4100527b80a247140ff85751c3949e60529277a422471293ac7970dd949ce37186ad8f2e1ab2938cd77229235d2937c5bd1c1949b620e842124d738348a48e0a8e231ee43885269816e0cfa933d1491cbd499665892638bba32ca930ce0d0aea397235ac7a70d69497e8df8284a21f0b1c8e2478f8c5e1a04887878ea4bb4964349525b8c8e462c92cc681221e1eda92bce5f249639e292acd95249636723d7c7af0d01494e0218092a4a3478c922524f80da01440e69231043a1bac926c7a70de5484690886eca49710ac91252499c1a35dc91880c9228501fe0ce817d014a01fc923c6bd0f4a1aca922c0710072024a921c5db18dd29866988c7102c629828f1c68323c6490634180390076065a91fc41d08423972350c0a50d421b1a91ec69d24771b0405252398f2e1c9a91bc05100a6382a91ac4270a5548ce0e3822aa46307340fe522f9c6248b62ba922b86be0e4a914c14900b9489e00f822aa44b127c2955223883a108471991491c6148862de835f09e20f7a90fd1491cc548766e391491b91486e58c821715810a1e14380a4a43300f402f47038e06105c6bc52178076016a659ccb70bc232ca90ac0cd069e4702909cad10bb62b4a908c7970d81483e02f8d6e8e07096c9048d79014a1814143c6c5050e1a7e34f8702a41b16f4582520b80d601b46df520981a203246bc520786fe157a902c277035e4692901c5e1165946ee02b80a523761aaa367c7830d9d480605491a4a3ff29fc2f08a7ca3930ce413b91c923eb06bc19f51c985b20ce619c91c91bdd47b6163834123a91a6e8a08282867347d46ff8e150392014434d807123da0ce48ff8e3d04da090c715806d04ba474c0d7833f058e07ec37687970d8202ec20780a4a3a7474c6f751ffa3ea37fc70a81c90d3601c419c822d04fe092c139822b003e475c6e9806b23fe47f40668deea3ff09cc34d807123da103c8cd80bb03663a1a8fec25700a202948e086c106821a7419b86ed23f70b1c0fd51f5835e1a6c19c824723ea09dc8d251f59c2a37bc8ec869b0672091c71e82451c56073402880cd04aa08b48fa51f9869e0a0a8fac34f058e) (ReplayFast.packedGroup 6 0xd04197536583a2073c9b1c5d50f1d4d8624092e1238e4a5e6d192971ba50f7e2de83dea623097c98853579bda10842098e7c9c77097c6ec4ded89024c2c1db83b11cf5177e24085df1bda48147174ded8902177c05b80b51bda488c71e930b262e38ec1db8e309bdb120497085df1c2e097c8e38dc10606354c905819b016e02d402780a50d7e1e9c36586f30e5a37b471891491c660f5c98b8e3d0b7a318c110821f07b61a24279800903a2073c2ea8169250f0c843c743d784be0c0c005800d02de0f5c1104ded8bbe37b41db8e3a9bdb177c240930b1c7a1a340d88e388bbf4a1c24080b7016a17e42c8930b0bbe37b41db8de0a50f177c24092051bba4d5c24092e1240a177c8e38def1b7237641ab8303188616f494353578902177c90283471bb94a1e05b80af1bc645241f48de106ce4d5a909d1491cd9177e1a79287090202dc05a85f5240a0d5c9b0921325c248cc8e3920b0336013c2ef91b91cf9177e8e3848125c2482c0cd804f0bbe4702909c0b7016a17d41409363242639429b1c28115660a0405b80b50bea471c24092e124264bba9b0c481016e02d494385f5240a0d5c9709361069e311465b82171c56386434681b11c4d4d8624092e1016e02d494385f5240a48cc1ab91c70336013c1a7920b050e311465b85e325de3942943d2870c3548fe91f8e67083239c299fc1b11c954a1e9438480a64f1af405252f986960c0c5a05287a616187a919d32104b238626fec0a50d7a1e9437e834f051112068e3819b016e02d402781b1035e12042fa85fb264e37f46de8dd71c0e3844943806b018e029435e87a50dfa48cc9868e02a46737f424092eb1c260f247074dfda64e02dc05a84810bf215a40d891c7015e013c97c8dfd1b9e37a403580c724664d7471c834b2686071c0e6933ea6bb02dc05a85f90c7218c497585991cf245242088e6ca467066c05286c10f2e1bb405a80af239a48c4919533f8456389a6fed327016e02d424085f90ad2471c0cd80af009e37f46dc80c7243a4c741158023038e0fa48e6806f1b914c769058dbf258b07348e6521d8836107c90e4dfda64e02dc05a84810bf215a40cd804f00d637f499f931d258a473299fc0b5015e071c0e6933e9bfb01ac97c9327016e02d424085f90ad2066c057804f0c7218c40638dfd0b3e16641c6914926ba071c00481cd04561a7420d84f1014a1afc36087a70f2e1b2c376816f065607fa9aed1cd082a46f620d8e689bfb031c03592f9264e02dc05a84810bf215a40cd804f1bfa07248e6841526c24bac73d4dfd818e01ac97c9327016e02d424085f50bf606c40cd804f1bfa4d849ae80a5069646f41445361816e02d42fc80af0836107c9af834b2686071c0e6822b0d394d7e71d857f1c614d768e3848126c2175c05b80b50bea4d749af53619b824bac6e8535fa60a376a9aec0b7016a12042fc81b11bfa38ec2bf8e31076238da6fec0b7016a17e434186390c624bac2cc8dfd0a8639ec8a492dd0a6639bc71484f126970c0c62f52f9a64e02dc05a84810bf215a40d781b10336013c9548ddd254e392c03580c725f24732993c0b5035e06c48e38683264e098c12b825d255237747258e191c5e4bb40ca8d910a864c6c7235327816a06bc0d891c70d0636f46eb8e071c22097c12c8e011c064bb40ca8d8b0a86383c98dc17d0a662762240c1af0902466e8cd826504ce381a8cdce1504c63942240d31f035e06c48e3819b016a02bc02784811c2a374c6f78e511d0e466c03580a50d7a1e94355931b1c5608ac0ea8dff029e4caa98dd1c71ba601ac0cd804f2336029435f87a70de61b2c05b80a9015e0c0c0e6821b045a46dc0b684f11ce245241f48e6706ce49961d58e5a89034c7c0d781b1238e12047088e4b1b9e4994713830326361074210921fa43e39b298dd2651c4e07348e38dcf00d6066c05b80af009e029435f87a70de608842de931aa4cb471c6e7806b033602dc05a80af009e08ac01181c707d239b420e91cd0ad215d41ce8e6289034c7c0d7848124ca4c9c9a5868d1c0d4d2e9a581af0d1a4a9a9a5c4230336013c03580a50d7a1e9437e81af239a1a3405a80af1c3238bc113822d0bba0a12993c1af238e1a346e15265835e12041ab8423238e066c036934b1b7a370c6dc8dc1039a0d2c932448188464c7c8e380b7015e12046d18dbd264e4a5c8a483e91b8e37161b383ab1b894c9e8e3819b016e02d4057804f04564bb401181c71b0a01a48e685690aea0e746e34481835e12043468ddc8903108c98f819b009e01ac052934b0d7a1e9435981af0d1a01ac05a80af1c32089c976822d264e364223fc48108fe1e3a9adc22b038e07f29acce1b07561a729a5d31f26954d5e1d58ddea69706bc211819b009e01ac05286bf0f4e1bcc396934b22921a3499753558aea383a9a9c3b11c854d2e03584230d1a381c9538d551c8a13c42de8c63043a0f741ef82ff060a1a1c9a542d185a20b3c3c7534fa69e37729a8c5bd18c54d3e6f183030b7a13c4631534d8a662c028e6d1cd03f94d2e2ea836106c61e3a9a4c75f0de207f2975c0b7016a4baa981c41d08424c0a9a3c30315394c0698080a4a68b02dc05a85f90bea15a42fd9341a68207fa932c265009e032405286bd0d821e943cb86fd0dda0a240fe85fb0bb215a4932534384ae02dc05a85f90bea))) (q (ReplayFast.packedGroup 6 0x17bc37e86f30dda17ec142822103f6173c118854b05a1177e8db827509e2177a8dbc02b0d064d842fa85f9236e01dc1f2928b07d146de0b391b726ae13c40d2806b266d4d9629988a6a6c3059c8db935709e206940358429266d4d5e27881a500d64d5c2fa936126161a7671083b10d394d860158e451cd2387c19d80cb082a01d495f82271c1a0a4c93f8e32a6af01ac0ae86830166103c2148e451cd2387c06592bf1c1a49fc71992ed1b2e378c0ca817d13994d3e1db8e28a5170d9c94580baa65b365c12692f984664be28dbc02b0d0646dc12f932d00ee10a41f283e9017617d42fc836725174a2c206532d89e20694035804f1cd2032c20a80a50d821e5c376932d0bf215a41d88e5d262e48c4706532d89e239a421683b11cb946de27881a500d646dc98585df8bbe1a728dbce1f00ea4afc1158481038e46da98ace4707623712945c0d523fb16a430f4db1845e47fa0b3c16702c605940158db123fa392c13d833f05b23844015827b067e0b1c19d804f1cf2032c945934f1cd94a2e73c806b08224a2c98a8e26a51739e420883cf00d60574341927f1c724bb46ce8409032a0fc44e851fd80d60c0c7138075257e09d4985822b1c2239b40e381d504c637ec0168e79009e032c20891cd014a15a435f85f90f4e10b434c928b1cc536c66d8932d1b8a09ec015833b09e2059403591fd266e4d3e03b8429017617d414b9200a66f39a420a9336a3fb4cb46d884f102c605948fe8237082a4c2c734532d82ca058c2788db1083e47f49a7827b26594d3e035816509e2107c99b807708520f9434183e906ce103401580bb01aa0ec49008e46a66f00ac0278e451cd209ec065833f058e0b64706931584ba49e28fec02b0d0647f403b842907ca4c2c1f48e1906ce09ec20680bb01aa48028fec06b02ba00ac3418e1f1c8a39a403a8273257e089c19d80cb0456383411681c723fa38cc9768293032a10244ef854313b210ec4e84db189e2059403583031b6208dc03a92bf04ea08ac0e391b7261701d413a822b004610a41f451b7809e39747348e0d085a032c20a82631bdb17e46dac569239936c618185df89e2120403b842907d2008c1d88e2104ea08aa240c3b11cd100ae98f8481238e02dc05a802b0bbe371c8a4931726c1177e0d885de9b5b105c93345df8056120405b80b50bbe06bc6ea45df9bda12042ef802b261636d48e392e12416066c02780a5035e1afc3d3872d0de61b2c905819b1b5a05b40b5800b26660c0c7218e5122920f7c7224dad833602a40578179266646dc6d88e431bba45240bd817d1c8a36b46c885bd00820f741f580949b630c0c6d88c6322921a3498a51b79bde39448db8303045a05bc004821aa667386498cce2726231a3471551b5860616f427884f307ae087c11083db1abe1a2419093649be33a1c27886a29b6b06c46da4dd59baa097c1308e43262e39426ead2e11c32387498b93109b5f4c446d74db182f237840bd817d1b62365439c91b51baa37d26dac48100564c2c9708237238e482c0cd804f035e3714181825f014a36d435f87a70d961bcc6f68169001208846f88e631d0e452498a4df1805637c2985c0b7016a48849848e632632484a910d3171cc6105472f4db582f21204970802b046e06bc6e2825f0606471c905819b009e029435f87a70de637b49108e631d0e37a48a4817b02fa39b46da8d9d0b7a46d4116821ea44337146f8c4f10d1a1a8a6f6c02b090202dc05a930b262e39941e48e5e9b8b390c725914909e2391211bc69d09e2389a015c02b046d36be70c82611ca100ae01593571bda471c24092e12416066c02781af267e38647288261014a1afc3d3872d1b5e48847224daf805602dc05783e91b530eac1b38e3e805700ac11bcded238e02dc05793611b8a0fa2015cdf10056471c24092e124164d5c0cd804f1bda4c4405286c30f061c7c35f87a70de61b2c2ef80a9016a1a0c18183ab02d2002410d822d076e0ed41d88e7b1cea395c9b3829d036216b42a1823701ba36ca11bc46d02aa13b2015d1c709024b8490593570336013c6f69311014a1afc3d386f30d9602a40578179005608dc6d28d9306060eac0b7800901ba086c6d7822d008a024a6c9cdd902f636a211bc02b02f2471c24092e124164d5c0cd804f1bda4c4405286c30f061c7c35f87a70de61b2c2ef80a9015e37c4181936902de08dc0048d93043608b404983b11b3537c62408ddfa5c236de1d88e20805705e48e3848125c2482c9ab819b009e37b498880a50d861e0c38f86bf0f4e1bcc2ef827f02c64da411b8db7000600b40158df11b124ccc10d4db7836236da6eac1cb266d08de0be8dd91baa072c11b821a9b6f177c6f69357238e1204970920b0336013c98880a50d861e0c38f816326d205840bc86bf0f4e1bcc34c80b7015e1a0c31d8ddf02f605f46db80e31b264dac9a7936d08e20df41f480250812071c8da800f045a0d7c10d8e1ea6db038c31e82bf025536de6db868d1b694dae31e80e302aa364c15f8122a69f02dc05480af07ca02546cb84f11b39364e02480410756364a6efc48125c237b419180b7015e37bc6ec8de907564d3c6ef836707d14da624092e126220e340cd80a9016a1a0c31c863103a6082c1048593058e0cbc1a0829f0b5a06c409e81330a8613ac1da83b11ce94d9e1078299058e) (q (ReplayFast.packedGroup 6 0x1af43d286b300d6013c6fa8d95005a0b420b0c06b009e029435f87a70d321af43d286b31b1200b43628e0d1b160d7c0b046c5809e1b126c4c6bf0f4e1a6435e87a50d6601ac0278df71b120d7c014816182c201f26dbc02b1b6e4cde9258e1ca64b021472c9324a653492c91f53258056177c98ad24b1ccd057e36087970dda1af43d286ab1c5601d495f8e150646466c015804f264a09a40e4932b045607ec0a4801f02bd39662178e5925c209e498b85f91c3a16049a74e59805637ec91e8e59249649e693c8e5d25db104472f52798832104c734523d84b2098c7014e59805610bc0d1806b009e029436087970e4e1bb472c924b1c3a46d413a9328a3bb09d42fa85f90afe187a8dac04f1c16387403a827526b53966015842f0a5611ec027848106be0e4c2b483b10bf209d47104dfb885e36a629585270d0618e4318826f0bea17e430a85990de312342a346c58aea4732118c1490289021611880850d2f452473183b11cf102161188085018e37a22b9c59d0a3315d4637423984d24bb2042c08504623a1c736841d005608e472583d11c4e16f428c8a611c21146604282311d0e0f44713826100d605742b88e390d2e146455f457180d600ac027826d067e37a4163819d24f10f46035802b009e01d495f82731c2208ac19f8265038e0b1c0fd86f10ebe1b1496280a4847302141188e87083a01ac02781a304ce029435f87a70d961bcc396823925c2389c2de8303236a08840048168847302141188e87083a01ac0d1804f04ce029435f87a70de6384411c8e270b7a0c0c0e68220847308c470880851d0e107403581a3009e099c05284f307a238e411c86051cf10d162dd878e859f099c19585dd03fd08e603a8267014a1b043cb86ed0d7a1e9437e8d5f0512497c1a2822d0452071c0ea91cd03f637ec2b98571059e08e43c743d180ea1afc3d386990d7a1e94359823100d6013c13492ed044e08ac6ce822d038e00a4168d1dd00fa0f440b0c161001d08c698f8085046239646d482d1240a4c52168c085261201ac0d282d1046239646d48e5104c2013c05286bd0f4a1b7c015826b26c24d5c72351b78d1a39f272cc231010a48f49ac8e590192032c723826d1c6d3966042823105a248f49ac8e5100ee02e41f4836704a6452498481a500d639641369337236e38262ba83ab1c11396672c8dc4a6b301dc05c83e906ce45249ac523da63e48f299bce511c86382c34b8e30a47b0214984806b034a0b4491e8e5104c2013c05286c10f2e1bb435e87a50dbe08c48a4933726c3452401585110762390c19d83411bc2053c0e253379cbe0984015804f1c1e391c0e68575067e0b1c100523d810a08c46d4c68d2292399c2efc3b11cf90b4601582d10bbe4b8470c8a6184ee4d5a2efc2d1046201dc2ef8a61017209cc1f48da91b8939661d58e3e94c3177c04282d11ca208c40ae8683266e298412d82651c06383c9768d8b0a86065498d8dd694c301dc115802307ce0fac113822d0c62452431c859d26120694035804f014a1af43d286b30e6e477472c92ed0122186c2888a5f14c2110c70785751cbd297e2ed85dd2486058c52f4e51a39239422efc2d1046245240429309034a01ac0278e2b1c02386413285df266e48f49b045df846201dc05c83e906ce177a9b0c6ed04ca00ac19f82c724f50b4616880b9010a08c48a4807707d20d9c9acc68d24cb499473342d1a66e0b449708ddf046d4cde06480bf0196388471b92ed1b350b460428323233608c498481a500d6013c05286bd0f4a1acc34682d0a3bb00a40404e599b360ec46ca42d180ee01ac7158227045608b401181d507ce37fc1f591dd005a02046d04231810a13c47389309034a01ac73480cb0462396470f82d11c8a09dc1368e0d0d2e38ca72cce7104e61a34722423189e239a406580851ce24c240d2806b0056013c11893371c3e098405286c10f2e1bb472c82851c8a4d5e16c833e9cb309840158e0d0d1a391419f82c71cb14cde0278075257e08ac7068023038e09948e68569073a4982118c4f11cd2032c0428e7126120694035802b009e10c41c682311c3e098405286c10f2e1bb41688dc5067e0b1c72c82d91c19396602791c485a313c4142c68d1ce108d61658e0c846302cc04284f11ce24c240d2806b0056013c95f822b1c1a007c0e381d504ca37dc052802d0d7a1b043d287970d561bb402b81fb02cf05240afc2c7027d0216142808500ee45242148e58810b0a1473684f31abe059c035804f1cf2032c20880850172094c137827904f609d471c8e111c96389c0e681a3239a02942b486bf0d8217bc3d387970bf61bcc376925f0442471411a82310b7e0b42042c2851cda39e42089337010a389c0af92c5833a37a28a0c289228247120afc5f90ad20a147368411019601ac02783b11cc64c5c708825d258902162fa85fb050a39e4065816700d600ac0278075257e089c1158e11045a075405d82951c72094412b925f010a057c4e65337850a39e421683b11cc546de027841f247a013c37683ab246238222efc4f126b113be118878e850b46dc13d9315236e09e41378253017202c427784f1034a059c03585df050a395e8a483e906ce395c1d8928b877a394a72bce5f1ab70eac72b4285809e356c7348e331c1a032c20a81cd014a473435e86bf0d8215a43d287a70f2e) (ReplayFast.packedGroup 6 0x4de49b18e1303460214035802b009e098c05286bf0f4e1cb41e48e6f1c520f641f883031b3e228c9bdc0d501754d8e9b18e138792384a9bcc075044e4dde14a80baa6c700340d1806b009e098c8e6533987620214035804f016602e420793391c96355472181a5229210b4722919b1ca2029435e86bf0f4a1e9c35986cb0de61cb49ba8005001600341b0836302de05ac18a93771c320c142de821d07ba1a1c9b153778472089c6c8822d07e202029bac3df07b238641f882391b214dce1ef93718d1a39b29b7c68d1cda389c1ec823907e2367299cc3b1009e021499c840f00d6068c8cd80a526d64da401586bf0f4e1b2c1e3868d1d02124c6c9536b8d7e1e9c37986cb034601ac351815f07ae4daa9b6ce110d1a38529b5c6bf0f4e1cb436581a3081e02b4059808500d61a8c0af83d906060fac1f683f102da396c6d08179008a02529b4ce630d1a399a99cc1a3081e02e4059806b085210b472e8e0b04c6029435e86bf0f4a1e9c35986cb0de61cb472983d9000a0f5c6cace1d0472089c6ca822d0101394e13180ad016601ac1f583ed07e2394c6ca8239008a387499c8096a6971a0c2a180851d0e37bc0af853326954d9e6c882391c31364e31e86311b260b7c0a34d93834602e4059806b003e036c071822b02de05ac1818d92810b4c7c04251a59ca2058613d802b23490216042802b02c24d7a9b0c16515814c9630d86390c624c94718535f8a4e14ac341935b891e151a9acd24b1c854d06015804f04f60cec19f85f50bf20d0416385fb0c3e15a42cf857f26be4d047055355833a4d5c6ee534fa5c2388299bc5f50c2a0edc73d5329833a379a0e8c1d106b60d7c2408c7580ee0fa20e8c421005614ac23d804f26aa0e4a0b0c1d1010a18e4318842b085e394463a8e43262e0584718861b240a4c96302859d24f72c542f08b1882c300ac05c81d1010a10ac63a8e43067e0b64042842b18ea07447218de1033a02e4015833f058e10bc7288427081e01ac0278e0b04ca0584052921124f531d60e88085085e394421586390c620ec47238c750c36481470792438b3a15d458985db162931d601580b903a20ec4723833f05b20ec404281d11bce06742178e51084e103c035804f1c1e09942ba8161239a07347104c7198e2177463a4c71a48631c2991c25b04ca380a98bc42b1cbd074698f81d09cc309ac05d45739cd239f42de85729caf366c11c8e209c1318e43188e08839f1b2c379872d039d15ce1c686390c6215cc7074d5b80ee109c1f483671ab5074604281d1084e01dc72b4dad80ee0fa41b383e504d602ec06a912283ff0f1c73041d1810a00ac0e88dad03fe4982987c279262d07fe04281ff03a236b42078303083a10441ea930f1cfa09e4989530f8056103c9878da926294c3e015924b064638c46f0835724cb0d2c6214dad883212020e8c1ff04be068c042806b0056013c05286bf0f4e1b2c379872d03a236b40e792609b5b07440ff825f00d6068c02780a50d7a1e9437e8323010a00ac1098df51cca36b49304e6584f217d42fc8ded0b024c3a6fac02b262937b61359313262e17d430a83c91cc936b6042802b0426149c29681ff04be01ac0d1804f014a1afc3d386f30d7a1e9439b83030a1a37d40e6822107a64c546a585ef0bf6449c92b4d4b809e36d213ec04f1bd9084e215842f1ccd07460ff825f00d6068c02780a50d7e1e9c36586f30e5a084c24081cf8606097c0d1806b09e60f5c2de83db044222b410f83eb0baa00240e581d1039e08b4344816902f20c8403d878f1a96353c021809a842702146d6821304fa39c472cc42f0bbf09e42fa85f90b02187a13ece5904f2177a109cdad03fe097c03581a3009e029436087970dda084c70682cb2389084e0ff825f00d6068c02780a50d821e5c39386bf0f4e1bcc36586bd0f4a1bf41098323010a00ac1eb83b104621a74295827d08f60e4c2b485ef0bf638dc9868de69b5b36b413584811cb307fc12f806b0346013c05286c10f2e1c9c35f87a70de61b2c04283d707621a726d6c38d010a18e43188dad1ce210bc704c26f0bea17e430a85989b5b07fc12f806b0346013c05286c10f2e1c9c35f87a70de61b2c04283d707621a741378e7c8d3b00ac02782310a5611ec1c985690bf239f2118c42f1cf907fe0d1808500d607fc1e78077084e0fa41b382310d3a4c2c7048dad0d4538268a4842124c9362696c8080846300ac213852b08f601dc1f4836706b6008c8a48323009e1a7495f930b0456466c13480a50d821e5c39392651b1208c47054d89809e38241c9469d879e1a720ffc085005639649948085005607fc9708ddf266d07fe9928267034602146db816103fe3622930d24b1cb9362604281a300d636246fac02b2496382a6c4c267009e0294015924b046301d436087970dda1af43d286fd0d56099c015804f1c6208c41168229003e071c0ea81fb1bea0b1c9958149027d08c61338283069637820ffc26700d6068c02780a50d821e5c37687270d7a1e94355802b071a3624706926103fa07fc0068003058e0e4c02b847b04613626035932306be01d402780a50d821e5c393802b0aea0e4c23d852b017208ac168c1c72399058603a806b009e0294042802b04d24b7411c8227045608b40e381610d8a0b4472e46c58d0610ac29586f10a4d0b4635f87a70d32)))) (q (q (ReplayFast.packedGroup 6 0x13c05980b9085e10b41968e0b1c86098c05286bd0d821e943cb86fd0dda377c2b485f10bf6497c144822d17fa089c16391c51c39377e705804f246246d26a9c5d7000a0214035804f1c5e38c46a981a3229210b48ee8e33261e385c9718e03247a07346318d4b014a16fc2f78c610d7e187c32b87a70b3e15dc365876f02de1eb407080df267937562ed8d2e9b5b181434b4d959c8a16f469a469d8bb6319234bcd350bc234c22ddc605160d12068cd932306710d8612e8e02800b00ac00292e104d60d8420784810d2e4c4c984869d1ca210742dd469da61202140158d951a211a5e240840f0832107c2ddce791cd236b42934481881e104c20b84111b3e1a8c293930f1b5a39721b0c00504d600ac73d800504d600ac9ab848106c2001413592e1010a16ec9898e47236e37d22ddd3170b761a5c723868d1a211a5e73e85bb885a397a240c00504d600ac9ab848083ff02940ff86be89030d84002826b25c20214035802b009e16ec99b8daf014a1afc36087a70f2e1cb43938e471baa1a5c2938dad1bbe12041af83df0d393756002826b06c216ec99b91b68b770d8400292e100d6013c2dd8d5d1b5e029435f87a70e5a0d846ae800525c202140358ddf0d2e109c11883df1cd135762178e788b770d8400292e1010a013c6ae8e4706c246da2dac5bb0b6a1e3a6aec06b085239a47238d5d1c7638821b0c00504d600ac73d800504d600ac9ab836086c714cc480436186c60014135806b0056013c1d88dd5014a1af43d286fd06c239946fa93591c9537d697080850056344429585271bea36b46f6830318c616f49304ded893e3872688ce631c4e3a1c8a4830326a239b21b0c06b009e0d8c002826b0762375405286bf0f4e1cb497080851bda34446aa8e191ca2390c8a483611c8937b61b18ded00091a5e042806b1d0e389c34b83df1cd93446286868d269531661f888d486c70014135802b26ae0d8a1efc35f07bd1a1e69485131a210fbe62f851318b10d8e1d8836303460cb42158e4286c70ec400292e11ca636bc042806b009e029435f87a70e5a484c6aa8e191c8639448a4842b1c8a392c1b0c5bd26ea318c1ee836106c60c1417f868707de1e3a909c00525c2394c6d7806b009e02941d8808526d61a348de830318c616f42ed85e118ca318430b85851cc6109c72e51bd9c4e10ac70e4e7b83464d52729c00525c20214035804f085e10a4216832d0762390c6ac8e1d1cc6397471dc30304be318c05285b90b7e1a2c35f87a70d961bcc0b6816f0012038406f928704350cb60d181a51c95057e34185330a86057a13ece3b1bb9057e62f8d2904320cb470c4005805600140af840f07a236d4704924b04f936d68e493090842495a1e8c40f08264d7c6cf415f87a2383c1e89329000a02140af8db51ca647226dac26d0bcb00ac2f2833a87a3057c002826d00560cec042868326be150c1e88dd71c2214cc694890122c617d469585db23910f466c9826d00560cec191808507a239442f2c5f5106a458a0afc5e526521794002815f239201ac707802b04da0cfc1638db48ae3013c2b84e5782fa275a2f2c02b076217940ce8d930d8a37822f2c3b1000a057c8e4826d00560cec1a0808500d6013c3418e531c16375c925814f0a8638442998d29038a17948f34e5384da00ac19f82c700d636d60278265014a1af436087a50f2e1aac3768e530ae3053c02b800303f50f46132806b009e029436087970dda394c015826d067e0b1c34185431b6a15c41e88e269ca700ac136833f058e013c0fd91c503924bfa6dac06b009e099404285331a5217846db415f80560014136833f058e0214035815d009e1a0c217842d1b2636d47078de71cbe057c6db825d1cae01e40be819513ad36de98380a49b6b10bc3418543085a02141d88e63269a37826c9c1a52589074612e91c4800b00147238005005607446c98dfb1b2a108473e4d9384fa4c247438421083a484c9b4427d881e38248a491bd1cf1074613e80051b26068c035804f005637ec8cd80a50d821e5c3938e7d03a2365628692569b27021431c8631016602e4215842f084e08c498b8e0f1cd216742ba8d2f18c216f419385db1b6e32946988293044d09f60d1806b000a364c6ca802b04de17d49bc8e0f1c42098c0e6827c9b2700146c98d95a36e39e26c9c0b903460014042806b0056013c214842d1cd2383c72f835f04c6029435f86c10f4e1e5c365872702be0e4c359c47b1b25057e2b4856f0be2185473d4005800a057c01583b126b107fe3d3872c800b057c01580050826105c2088dfb0d4500160af802b0d06001429585270de207fa1f2c07504d202ea0ffc02b0a560ec424781fe842701dc1f2400582be10ac217919b000a0ec4705400580d6068c02780a50d7e1e9c39686f30d7a1e943598427085602e405980850762084c72e8e5307ba0f642de80051b29057e042806b009e0ec499c8d9f02be392c7038e43034a4524722921f2336394405286bf0f4e1cb49ba835b001a36d41ce521f84de17d430a83c91c9d367e20a8411243d057e99c83b11b3e466c9b4936d229201ac0d1804f014a1afc3d3872d010a4d8c0af93732695057e35f87a70e5a0214035936f02bd4d8e03581a3009e029436087970dda0d6c006839d0ad2384e16582009b3f00ac704826f0bea17e48a486150ad2) (q (ReplayFast.packedGroup 6 0x16ec002802b0d060ec41ee930f1b8e01cc8ed81771cc2039434543dda63e16ec7049149076209bc2fa861507ba097c03680050056013c6d482831b3e029435e87a50e6e1a741e48e6e8d3b18542fd931f0bae00146d183d3224e0f247428533260916ee002842d07d30fa400291c71b8d0f76137800500561a0c2dd92e11c4236fc03991db02ee03941ee8e610d1703540cc43dd800a36fc039842d07620f721b0c0050056370c70c807306c116ee137802b0b7638242fc85f50afe4de46fa8e208b7709bc059842d07ba120600283e98762471c6e543dd800a00ac6e38e1d06c3489c0bb4283834e471c6e74005a63e00120b6ce071ca218e4318859d1c8615d46974167809e45020b0c34b1879002e929835301c10016002800b0056058472f91491cd2106c92b4161800a002c20c841f1cd2356c73c40e197fa4cd206fc34b266902169118e3c80ab103c98591dd24f10016002808501be03840b091c9240a12040b3804f00aa18e43188ab9160a178410b85bd0bb62c0c92491490b39059e07080df00163884139816682c300140b080e082cf00ac19f82c706760d040278e2100ea4afc8e5822b1c1e08b40e3825723a903860058e4701c2059c0058005010a0c0c631861b0d3a39f2070c16706c201ac02780df000a03849709233014a1af43d286fd010a38ac70c923306a60d1c65385db0511059e005836100d6013c06f800501c24b8491980a50d7e1e9c37986cb269e391c0058005010a01ac18188a302de05b400480dd02f2086c1168233045e36cc6cd8df90bbe011c056809281c3002c1b0806b009e03848cd80a50d7a1afc36087a50f4e1e5c35586cb0dda0f741418e47010a002c8cd830318c6499c0b3926f1c29059e1b0806b010a0c0c0b7800101b600ac02791c502ce015a141c00b1c8e002c707800b06c201ac02780e12336037c00280851c42186c73e82830ad2177434b428380ea029435e87a50dfa36dc8e682c7038e2ff4114822d05050f7600580e1000a02143188639071a1674707861b1cfa15d46ea8d3087af013c05286c10f2e1bb435e87a50dfa47146a5832925450d860d1819d1bb9038607080050016021431e86311c8e0c0c16f835317fa30f2070c0df0016383c7108e4704c601d413a822b044e068c0e3822d0d15037e00580051c6d002e015800b0826367c92584130822103c72e807707d20d9c945400b800a0214005861b01be481419c85bb0762001400580df240a0ce499284810c3601ac015804f1c06038405281a5249638e2070c02b009e1afc36087a70f2e1cb437680e11c2e01d4139822b067e071c8fd40e1a29238cc042806b0b7a0f7421c8d3481bf0014005861b0762021401580df07ae038497086a306c218143468c651a220c0c6f6852a86c3002c07092e11b5e01ac02780850762001430d80df0d46068c05286bf0f4e1cb437986cb02ba0d82070c3d701be0014005861b0762021401580e10ede4894196476f8016466c06f80050c360ec4042806b009e1dbc7288e070d4618146d680750ad2497c8e6822d25351dbe005919b00d6013c05286bd0f4a1bf406f80050c3602143b7860518ca0c9c144476f801602141d880050c36037c07083d7078e0ef47418e5b09df0d94249839a87af037c002800b0c360ec404284ef25c236bc35181a307ad1a8e7288e431c3218148a48d9487af01ac02780a50d7e1e9c39686f30d964b84002800b0c360ec4042815d0d4610ac1eb46a39cce3874302830318c913be06f80050016186c1d8808501c210ac19680850762002c002861b01be03848a4919b017202cc035804f09de394472286051a6a497c2de822d044e3862277c0850762002c002861b01c210ac05c80b309de08ac11381c7045a4db4345c06b009e029436087970dda470419481fa89df01ac02780a50d7e1e9c39686f30d960014005861b076202140ae83d79a221a341b0c6a31c564bbc1eb8c6508720f62070c6390c62399c2ce8dac81bf001400583b11c5e38c471e80e101be00ac91240e1800a10ac06fc68d1c71002e1d8802b001609ec19f82d9000a037c0709341251e095c8ee8e0a81c300ac13d833f058e01ac027842f085a382c7318257034a49fc05292771c39037e718842d23ba4c3c9a083611c2d002e1d88005010a01ac0278d5300164b842ef9233085e10a4216832d1ab239747318e431c3a029418186bf18c61e9c2dc85bf0d161b2c379816f0012038406f84ef0435002e1d88d530056377c00581a3065a4894721400b8762354c6ef8005010a01ac027800b1c86381c8a491dd04ae391470c80a5039a1afc6a587a70bf217bc365872d016202ac2fd925f045a08cc1178d911be6010c04b809307d605e41ee821702d9002e1d88d530bae0014042806b009e096405286bf0f4e1b2c379800b0c3e167c71d830318c605bc1de800901c2037c10d822f1ca631842a586570aee1dbc3d687910c5e353c2ae8d569ca715fc6a58e0a9c770014005861f00d6013c1d88d5304b2029436087970dda377c71d8e1d0afe0ef41ce83651c3538ee13a91dd0bf215a48da400b80d6013c1d88d5304b2029435f87a70e5a1b2c6ef80850bde38ec181816f18ca002c00484391a960f649354e3b8762354c6ef85ef0ad217d413a806b009e029436087970dda46d42bf8df5879238a26efc08500d6) (ReplayFast.packedGroup 6 0xcac62f46b39b3a37a473c817d07e22862141c6830a86001494a8d7d1af2359c2998c5e82db00ac1418e451c0e02dc7048e511c8615d431886390b3a1a0c99f8ddd09e205b42de8e1926ce08e40be819514a50a0e01580b71c1202a40d891a30bc90596019807e80570014015807504d208ac00a8165224235920b2c02b00ea09a41158015000a05948908d7082cb01ac141802b00ea09a41158227045a08e496e81a302ca1a2e06b869c82cb00146bb80051b0210746b5805102c917960028d810d1a35f2141c02b00ea09a411580050d1610bc21682830bca3592141c02b0d1610b4217807504d208ac00282830bca35c2345c26926f217d2141c06b050600ac03a8269044e08b411c92dd246e49e43458e09015a01d413486a384561a7600a805e8d1700140b28d768bcb007c31e86310c760b7c09f814702ae12920b2c0051ad635e46b48d6104c600cc1f880c50103491c040402b8c7218c40158283252e068c1968e451c0e3864728924b0b7a1674721816d0aea059463742838bca370c6fd82828bcb37ec19645b5800a35c41c68dc500be00ec01c92411b4a295217ecdd90182477c6c641bd86020bf427986890b690286378852a8057028401581bd252d16ee7258ddd0d06150c72385718a6634a228cc17d1b410f76743868307b906f60de80d723450f762a18e7d06061a3462f85331bdd06f600286390c6235ac6b88d771b020c0c2de8c63252a492c2ce85191ae900ae137809d000a1a0c0de8da31b9235946e58db901ae033c0158e090176492c03887910a86373c20483d30a66235a0dec26f0142027490581bd1c1217e4925856907ba38447368de91cf201440e6841107df033c8e643dd8d06492c2a1838d04de00141ee92951b8a13c406b83031cd2378c9b280ba87bb1a0c925854304de00141ee83031ae2391c6ee80d70a66240405d43dd84de00144518c5f07de02ec24980d71af614bc6bc41bd81420274217842d00560d841eb81bd1bd2033c6ae43d79cd2033c6f141bd860605cc34185430c6218ec2788c5f07de12940ab8987037a10fc6f343619c8e033c6ee4173800a359c0678d788143387c0508e2b083a380402880051ada02749058dd902e60d8405280c11b1a0d8e01c912086c338ac20e8e0100a21b043cb87272666492c2958e1d08f60d7c1ee839282e738ac0028d6d01ae05cc8de8e2102ef0e941d68e1b1c4a019601f815700c905ce3468e188143388413780051ada035c6df8e1f013a1a0c6ec80cf005637ec05d85431c4e13c41b1409d813a097c12e8e06813b1dbc70c402b885a48dc217840f2416029401583550142027494c8dc2813b103c2169237014a1afc3d386f30d9610bc056826f053e0a6430a822d013a0c0c051ce471c860ebc72740a1881e10b491b80a50d821e5c37680ad04de02846de8dc7039a08042b786a3053d0286207842d246e029436087970dda1afc3d386f30d9610b491b842f015a09bc14f82990c2a08b404e83031c0e390c72781cd0ade080204ec21b001207340b78e0d09e23842015c6c30f061d7435f87a70d96103c70c8e1f1b7e38847138dd909e214cc359851a800b00ac0b98a61238e001404e914906c102768e38177014202740518173000a00ac0278dbd1b820f5c03a91cb04e608ac116833b067e071c8f643d7800a028404e80a302e600ac3458dbf04f60cec19f8341058e059c2fd8bfd0be905de05080a3000a00ac1eb91c71b7206846e7924b1b8e0f4434e847b076205dc29543d1885e3822050c3d702e602840158a6081434c7c1e891c702e602840028dc91b7a095c12e8dc11b7e4b7411c91cb1b7236ec6c2822d1b96053c016932b07e236221e8d1c707a205cc19180051b8237246de8571083a46922b8c0051b9201bc0b9802b009e029493f86c10d1636fc3cb827b0dda443c19f43d182e600146d1802b009e09b419f82c7238e37246de8db900de15c4052840f07a20f542f28db48ae31af436087a50f2e1aac376857082e700140b992a887d3103c20c930f1c8505ce0b983d7a29200141f4417382e60f5c394417387ae05cc97091c70d1512067198e170b7a38f20b9c3d702e6466c8e3838d247e00146e98dc91b7a34d42ba806f000a3704064804f059636da1ebc1730b76177c24085bb02e6471c91e8005005637246e38dbd244a00146e391dd1b7e07340378dc101920a0c6e7921d07ad34d60cf8db898b34c849198e1697fb10b41b0cdcb0762371a0b9c0051b4605cc5fe8e5106c216f47229149265d0d865fe836104d238625fec48102e61ca68e380050056371c6e986c50d1a373a34ec38d247e00140278dd31b7a3724345857506be4b741c98dbb0e5207249a4468b800a4a5a0bbc0b9016600146d1802b0462109c6e58e6902ee16f400f822b1c410f7671585751c0105ce002802b0d0609bc345826f000a00ac34185bb0d3a16ec1ee800500561e441d881731c122ff43628d9e82e709bc2fa800500564c3c73091631b8e0a540b94bfd84de16ec2fa85f90ad24c7c002802b009e382436293790506471c6de826326391e46341807300e201dc6c2840918b237223b7c2631c011a8e30a8dd087bb09bc002802b0d060f74345cdc31c8e01cc8ed817701ca1a2c216935287bb09bc002802b0d0616ec1ee869d9b9601cc8ed817701ca1a2e34580ba87bb))) (q (ReplayFast.packedGroup 6 0x378c028834b019a02141428e6d02c201e410d852706021b943c186c32502029210dc40f090105867198de3019a01ac3418d97032a02740be80b91462149c2f1852d257102167198de3069639c41ab8e1f0606310c2ed861b18890176015835700aa0174042800b043605841a3924b1bde35346eb86390c6216746f08575194a31040de8cb082c348f40d1806b000a0d2c06682311c2a35ac93681610a4e0c0437287830d860294925923682c3385431c86310856186c707859d02c108c6066834b034601ac0288231083a029435e87a50dbe0fbc24083010a4d120602880750172089c11691c087df068c03580cd00a2107405286c10f2e1c9c1a5800507de14ac23d924b245a35d21f7c075000a02e4113822d0e0508c602880cd0696068c03580051b0208c429383010dca1e0c36180a508324c52180c52d01a600e491481c48463014403a80b90462089c11691b88437143491e81a300d61a0c0ca809d0172149c295852d08f6086c6eb8def2606361c02880c3014a1b043cb924b0e4e48b46f0421b834601ac1a580cd0436362c0be87fb0edd086e0d1806b00a21dbc0be8da1083a029436092550f2e0d7c2ba87270725002e0158055001627b42f2400b86ae1a0c0ca821b001637a210dc34b0436002c6af8d9d02fa28ac50b81bd1461086e7438da109e205f45154085a47a00146b78e031bb6021471e800b1c7227b410d423780a2384a10dc051034601ac6c780c1014a1b043cb8727013a02e4295847b249648ba04ec07523e6089a02ec02b06ae015402e823513da02720b0c60519650276015805506ae0174341824d032a08dc637802b00aa0d5c02e8683032a08dc181824d0de2058404e81cd00a20c0c91e81a300d6103c215821b0f4e1afc28c85731cbd086e181806b0de6073c10d82331b4108de1268e2b1aa237646c6834b02fa28ac4f48a17146213cc2e7831306021a241a24235800a36046b68d670b7a0c0c9324161805601541ab823502c2038491e83ef02ca384202ed23d0902380c70b92e3010a38f44548c6318861a3419481cf1c721e9c375924b24fa38c202ac05d04ea01d4113822d005648f40d1806b046e38347198de300a20d2c0668055238108de015805d00ea09d411581c7002a08dc05486b300be00146b58d67241201441a593428d670054002920e846f01d413a82270456075412881c7045a48f40d1806b000a015411b842f0176034c6408d6e846f0d5c91e81a300d61a0c5fe8c8101a602ec2168543246e1acc7078dd7046e3842359c06b034648f435986c10f2e1bb435e87a50dfa384c2b485f10bf6002c6f480cd261932060028d6b1ace4824028834b23812ff63418ddb1c7213c42a18e370a66328c1938c5e80bb00ac02e8bfd000a35dc05483571bc6477c3c84bfd80ba02a40d88bfc98df375c97c8d8a97fb00ac1ab80e1168f477c0b0423580560d5c1ee405d805618f4318805d1c66387c18182df06a608d41a38bf8930f168c8ad47919c3e4cb4719476f838628c451586e507aa4ada394c6c3014905b60058e3882c31a0c126819502c20c0c0b686f109e237a497c8d9c8de330f45a3834b0466361a0b6cddb1b1e38e40be84f11439058670b8d8d1bb2389c0be834b09e228aa070c0051ada35bc6b392950606058202ec6f11c020c0c0158e0302da1a0c1ab80e11bae034c01c834b187a13c402e8e10801713c400546f1805605b491e868306ae0384069803907de017621785270a56151c26b805c87df01440d1806b07ba0c0c0e686b30d7e1e9c379821b045a0fba359c5191c6e379c73c80cd25f5146620880a501a2033c6ed43ef81a649421eec6830a86385c6ec8e271c4208de1a584f10a66328a070c02b06ae1a0c204819501c209343418543046e0c0c35984f1143a312462f8c3d168e01ec0dd8d86846f1a0c2a18e171b1a37647138e2107e20d2c2998c8082db00146b683030d060a0c070c42f013b149c9ad852a805700ac05780b5033602746e18dc91b7a01bc028826301c24a5c6e992dd0472089c20e8dbb1b0a08b4019816d010203046dc416d87e2372a070cdbd04c601446e4806f033602dc05a80af0bf2372c2b4841101c208e41158d85038e0fba070cdc91b96104405a80b70bf215a46de80051aca066c07080c507ba3612070c26300a24c7204ec02b016a02bc00280e11ae2027411b8e18813b038404e8e51005639140b685bd0a311a8e7238e450d063644204819507e205f451d4519815206c42da409d81c200146b8802b015202d405786a3013a038401580b5016e17e42b48e471c0e39140028d710a3236441eec03907b9146620892a700a201ac0cd83ef818a473211bc68b0455038607082371ce200ac0d89370846f03840b6838d005602a405a80af036217948f183dd002a00e4115823687bb02a402f4237a6320c0c11b8d110d1a287428c8dee846f13c46f88de91b3a16f40be8a2082cb13c434683dc81c305b401592eb01c239bc73480b707760f1472a84ef1cd5038601580b5015202bc0d880e125ba08e4115801500be01ac0028d6b1ac235f46bc8d6702e635a4028826308360fc40b240e1805606c40b6838d00d60274929823701c238440e683ee81c313c41aa80e087df01440d880b5016e17e42b4819b26ba37a41f78e78846f1a0c2a18e211bb208dc7138533185e) (q (ReplayFast.packedGroup 6 0x1fc2051c0051ad635b412e85bd0056360204fd1c5042e1a6a042c683081101760428e268017471c0054055807a4482015c06f00a200141378d7902e6104405286c10f2e1bb40158201038e07341158d6c805709bc00285690be217e430a842d1afe15bc6ba400b80164b840158dc9252e01546e3841906be0174970920b1b8636e40cf80551b8e014c6df825f1b82033405286c10f2e1c9c35e87a50dbe0d2c1ab8279000a359404f803d03a6018410581490ad207140ab83930962373204fcdc125c236fc6dd824b045e29c202ec02b00164b8494b80551b8e01746e583af1ba1019615c8a9a80bb09ac2c092f480570174722800b25c23864905802b00ca39442de8ddd1c5e0d5c30d8e470c0a0d3c65b406587d237740ce8e2f019a4b8462c80551c86014c05286c30f061d7470c8d550d06391c2ef842f0a86392c27885330b76317c28d85b90b7e0bfc182847e80bb00ac1ab800b25c2001402e8d771bc627b43c8405d801600ac1ab805d25c2019406f8303013e028c02f8683015202b429585270a8e135c03040df8c36385c7158d511bb238841a58605196e32a40de8c4481470f740b283031c7237a41a58160813f1a0c01d8039248200fc6d2840b143a28841e98a1880cb002c015835700ba4b842ef80ad085e2d1a02ed2e1000a35bc0708e59046900ae0158e4500164b8470c805d1ca216f40028d7101ae37748ef86a2805700ac04f80df000a35dc06b800b00ba39c49708e1f034636bc9058e6907ae105c05280a300c9037e02980df1cb9019606b826b0d7e1b0c3d387830de61c7c96b806525f9028e9708e1f000a35dc0e592191bed027e02e800b25c2482c051817704620c0c04f80d725c236bc135815f0bf6474c2de8c63039e1e9c3c085e90ad2087a118c0d725c20bf210fc69d041505de00592e1241600ac02e80a301ae068c6d781770606057c30b821f046210ac02f85850507005c1ce4231a47e029402988a90b7a399a10fc30301ae09ac35f86c30f4e1e0c379871f00ca0a64116821f25ae072c02f803d0b7a37fa032c0d703460d040324177a5c209ac71081771c3a057c30b868b04371614105417781ae4b840bb415f81ae09ac1aa829e8147068c9708daf000a36046b6841d0b7a0c0c63188a9039e1e9c35f817301490176015800b04d610bc02a85f50c2a028c005826b005610bc2fa861500aa01747348e5d075e39ba02ec00b04d600ac21785f50c2a01542eb92e12416017406b835505320a0c181828502be086c1678de68437035c8ef823082bf0c0c12f822d0436068c05286bf0f4e1b2c379821f25ae002400181cb02de0f4c040828702be0b3e6f083af26090a1e6fc82471b350a1621787c3036239820afc30304be086c0d185fb02be029435e86bf0f4a1e9c39b86cb0de6087c96b800902de05a41e981bb224d0a0e97082831c4109f61188de7018a361a118c0cf0182366a10dc41925d9057e12f80d70346029436187830e3e019699882c70d3a4af202ec0051af235d41d78d7e8057002c970920b000a0cb40158d711c8a38646ee8e4b01ae106c278805d1ca236bc2de89050b6a390c1ef872d0f4e1afc05280c123be364202ece4b083600146b880d71bba4b8402a8e4706c2390c0af853300a60d7c05286bf0d861e9c3c1872d0eba0f6428d83ed08fa38fc0328e488057002c970802b1cda387c1818285000a35dc06b8e6d1bc61a0c318863b00aa150c734853318be145c62d84a502ae016c01d80392482369450f402b80164b84015835500ba37a471383030692058202ed31106061a340b083491bdd00ae196800b04d64b84905802b01ae015402e821b04620d5414c829f045a1854143827d019e37646f4830309e22ae2143cde71cf238842788303069230f213ec0a50d7e1e9c37986cb04fa37a4713830306922aca13ec4f104fa0a0e70e83af1c5109f618192d7001205ba118c25f04fa389c71084f102bd086e135840f0832488202ec6830a86014c70e8e631cbe3784181853311490156216930e805700146b683030505002e0058dbd00a23724037802b1b8648f46e08da306ae36e40cf834b019a017402a92971ba601d420e80a50d7a1e9437e91c1261a08b42ec82d10451037e0d8924a80ab03346e1834b1b7a01446d1805508320f546e380df058e4d149254055819a067c028806f014a1b043cb8727043601546e5421b819a067c028834b050e08b410d8dbf00ea443210dc0051aca08cc4f68d8480ab10bc2fd86090bea17bc6e880b50ad215fc29580551b8d0176015800b1b8236e40668dc30696067c1ab8dbd00a23724037923d0c7a18c46e7921d014a1af436087a50f2e1bf437682df05964c345fc8885254a36dc2fd82cf017215a42f78dd28017002c703802b1c5e095c0288e4500d637740ce80cd00ba394494f80a50d7a1e9437e834f05121814723405d9c5e3774066819d06ae381c12b805100d60d3c10d8e4b1c8e38bc6ee80cd0a321af436087a50f2e1bf4393805d0511086e035841b09e2470445f8c3d194e08b410b910d1c3105b613a85f880bb104421785fb0c1217d42f78e4f016a15a42bf852b1c86015623d922a8017015402e800b050a06c4736400b80ba06c4015800b02d9058661e8c4309e202162de8e8680bb00ac1ab8055247a068c035800500ba35dc7068e331ce2) (ReplayFast.packedGroup 6 0x1cf42898d518ec614da6a7c5510049353628884f89a9701ac0378a55089234d63aa8d2f8e7e1172694c2730675344621d83fb8ba20fea3dac5510f6932ce2df87a8994f0a349bb423d850208f2652c1bd0e2d320607e818698e30a4c1ac4c6f8b5e19da62dc29306ad310e95d867497fb0a4c30d4b79854e0c325a3c1d5044929960358069063606ec0c24a5f86f2157a52ac44909f5294e139929c947301bc20e86be946f004c0fc4a318a12458405d8a2b80e206523afc1c10ebe01f250ec045012928661098c7506ce448a4f7c503033124164829071078241a2482c3ab076a41b2454cf6d0aea3d92452c1a923b51fee05680ab0be91f0e07881708f73035c8d047b58a9e00923d9c0d700c5161e2c3858d0c890dc6283868486df0dc41b786448f63140420247ad86d60e2a3d5c1290f4f141c0ca47a5889a11c23cfc26d05311e5e31986768f2b10b41ce479385560afa3c8c1af01751e2e0d8813e83f709740e6806d00a248ec93a81fa8f0709bc14c478184de185414e477b859607420e7c341039d1dd605f802900ad1dce28286848d6f06cc35b476f824a04b407382be8edb038c0a3476b80960e2a3b4c56907391d7e35a86e08ebb004c02d47378e6e0c1a3acc36507351d3e16d82d50c891ade13d912e81ff01f407f86c10d6d0bd617a81d08e9714142394743893e0e6a39bc7110f511cd61b2848d07351cce1b2838a8e63095c2b68603228607f2397c27b0bed07ee0fd82c706691cb621685248e4f06bc377c0e3027d0bd6377857305e91c9613d833c86d70dac1b486448e47496434747218a321c7e34d85368e3b1a2428c471b88920dec22d470f807a016a386c1410cda0b7a04fc051013d020603480808e1701448e6470780a236da03fc0c100fd059e12b81668e0701b496b46fb84b24c32379c05324f91bc62cf91448ddb097492746e7800a4a52372c0ab24011b761e3913e8db7001488d4057809e015a0b4c06b02d107ee02881fa843b01b410e416b80d605aa0b7c06b02dd01f6034807c87b701bc1ed439380a60e4a100c051040107f602881fc87b301bc1ec46d5887643d215dc64b05751186324846088bf192422f445d8c921172110c06d0441116e324845a8d971e7c3c946c98f3e1d2a279c7ad09e51b1e3d687308d8b1eb436a46c38f2e1c2a360c7970d911afe3d293268d7b1c9438d46b38e4a1c1a351c7250db91a6e3b587688d331dac3ac46978ed61d3a345c76b0e851a263b587348d031dac36d462f8f161dea2f4c78b0ee517963c587328b7f1ee43ba45bb8f721db22dcc75f0e1d16d63af86e68ae71e0c38645718f061b92007c7a7001d146e3da86808a331ecc34044f38f561a02240c7b10d0111fe3ca862e801f1a6400741cf818e013c0e7432f8606068c12f832e83a301440e8447d8cca464a1f7c07522bd0fa603a914c813701c404d409780e2025a1f1c07707c50f9e03b83e6845701d4115422580ea0892113c075044d08a603a8228812b01c404a409380e2024a04cc071013105c6039817082eb01cc0ba4027879e009a1efc075258d0f76002927087af0db489c43d5800a36021e8c0051af90d8e0028d7a86c300146bc4339800a35da196c0051ae90c160028d72860300146b742fd800a35b2168c0051ad50b3e0028d68850f00146b34285800a358a13ec0051ac108e60028d64846b00146b84231800a35fa0e7d27300ad06f63c586fa82ef05dc0be817b1e3505de7a3817f1f35059601c910682c300841ce40df8ebe1c82052c26300a2068c99891c50dda1e5c38e4027a38e009a042c0a51b45009e005802700bb09b48fa402b8a262de2013c00b04da0c8c341863d0c6206bc19d802b01ae009c03a92dd0472472c96382bf032a0a4c00a80e100b602146d281570cf201746d18a3b144229545038a6514ce13c42e8831124b501764eb83d313a1009e0158363004e0172052c0a518e2058c52f8a64814b1a5c2ee8d2e80bb1a0c0ca80d701c236944ee4027801618c40d786830c720654013924b07a216748e492970b7a38046ec8d8d1c3a05f42ba8a5307a6102451c40278d06065401580d7004e36e46e78d850812372c2a1853307e2029451b40278d06002c0ca802b01ae09b40d7833b004e017406f8de880bb1a0c0ca80d700ba037e278880d014b03846d2405d8166389c02e80df1b39009e0058d930056035c0d7826d00de02ec20780271bae37a46ec8d8700a2097427885bd067210b413e8de71bc202941f8835f0d8e0f64051c7230e5d009e0058d93005606bc013800b035e09b401580d701761a0c0ca806f014616f419c842d04fa48dc0708da5143a085c10c89ef23d6093c0a4815f807a452a070c03b23c1028e72b8d8c804f09b406b80bb081e364c03784f107a638447138d9d00a209740be80c100fe47ac01392288057002c13681af067600143418d651ace00ac03a8239239606546b080e105260a440be80bb13ae277c94a85db085e3602015c0051ad601446b2800b1ace067413681af06760b1c0378d6d04ba028c070807101aa00ac05d91c9081e057c36281731aea0294908927c82bf001494a80051afa359c3418d790a8615c2070c0051ace359434181951ac205f46bc840907e228ea051c0051ada35946b3819d0d06028c2de8071016636040ca8d6101bf17d40be829323e2))))) (q (q (q (ReplayFast.packedGroup 6 0x44be1d38ec89b6336c417e5007804e0ce2802d0050762401a893d127078e0f248625127a17a0f2c8604e998aba3a6288dc3a91dbd3f2e2a685608b3716c42a6856480ff01ac03f45978b3618cc2cb4f31805246ea754cea91f9605fc7a24ea9830205ec7984d63889a14146b14e978c9e1a3a747c09108193a367468e971d1605f474a4e8d9d1a3a3c0bf8ea89d1b06040bd8e8ca21f45d4230510d888e461a883c32d0d093c161d883af1e0943d63328676a1d303ec230506d888e116a828d051219215b486550518ade15d4874500b8d261c7e38f87c0a013199c33b4fe5852607e27e3c1f31f3735dc15f4f918a9a16627c0c447230e14dc3a387609eff00541044f6d84ae1c2a7b2c1c91e9709940fe4f41807e018279ac017003a008c88184748e0744f41ce46d18b0a258235dc0ad015617e235cc36707c505ae0cf834923d1002606e817f02d5000e8c8820880030c0c119800302d2000400486ba80071b4436786f50d721c0c001807c9d0f0d1c144416f89e205ba35dc2550d753a161ba86449cfb039c00a82ad024539ee053836700920092100c25d040139e61768a9a9ce306544f780e5233939be214837507c539b631787569cd7082c00d80ba9cd31134732c66d0c89398e28185428543172c28882a10c56189c72fc5c1239e1a3a72ed1c904f617c2150c5110b960a8438e4e5b8c9e19d272cc3211cb135ee2b0855f009635ea72cc5d500f6395e24085e507fd395633684a49ca70abc08682c28e3b144427a46d58e3a1b52728c0450135393e038807503e6093a725c4df0cf1391e03880730321391632182be918b03e4462465f8cbe1e3e2a5878e9c87192471fc2a90656219a71ec4390c1538ee2898517120138e614e83589c6f373c29c4e0d9aea3832719c4d51ae538c62808e1a9c5f36444804e2b8a12102270ac5d51c2938a62eb86909c4f190415f4e258b9a2182710c07100ea0a4c1264e1d89fe133c6ac4e1b80ee01c42044e19842e223e03a888f1c3205f40bf8f909c33223c03880751e2205ec79f4e17816202bc03b833f001538562e788da9c1b1304701c44908b9231622384af08b91ace35987448f5701c400c801100e61eac0c842ff85fe0064057813f118a051a700c5af0cf523168bd884a91731204352860a910b1dc424042ff85fe0c8c1aa8884911f01c403a80731e563f140c08f7e910b20a417f832b064e2212446c071049a029c14f48878a9a19122e1ccb30b8521ee92c869090cf0c4c39b42ff9c260bfa1fac5cb0ba2236a19ac84d0b9e21f217fc82505fe21ec05780b1066a223417f882907ea221a38ace011c050fd618a82a9003202bc09f807700e201cc0b18f2d1fb60c2438a873f05d2219c44784ff0a02383445c88b501ea11241fa845e911f01c40398f2d118a3f1c0c08f8102aa046444788b89c2702bc058833f06a9383e41282e5104138067008f9502fe3d02706c32b10f6058c03880731c07380c7e345b98b721ac2448c05506b1223e0388073089212fc22e8fd103023cda446c0af01620cfc03b888980161a12443c88d05d222fa43dc2e90ffd21ce7ee8fff02fa3d7217fce0f0c8e0064057813f1c1a051c8b98829016602c40388073146238440c880f5022221cc444888f110e223422484bf08ba1a2c17f889090e7191c172887310de21ec43c8449097e1174345887d05ff01dc03a80730b9a0f4c8288fe505fe1462708c07100e6140c0ca48679c22221417788669c230ba4172886c9c1f0064057813f1c1a051c6b9884a8d4f1a9c22e4e0d80e201cc0aa81909c1706040bd8f349a5f34bc3d74e079aea116a701cf8103023cb2700c17b02fa3c526ffc17f1e9537ee13881db041537e613589609bef011404b4df58b9e178427987bb1bd91cde2e782170e6d07860f081e30c8937ce0368255255537c6037841b0d7d07a60e481e89bdf37bc2978535201537be85b8533201137b632b86909bd310b41d04b4784822d1a6f3c0211b8a440c0924de38f6e1e626f0c3f107da3c5a6efc60d1bbb1a943d04ddb8e7e1de26ecd2ad09ed0f6627883d88d7708cc35d4dd7808e04a235dc07d0d764b3a6eac3d31e650f6e2de83da9ba34b6403e4dcf8d3614626e6c07504e602ea078c0f12339372e02580249b8b154c6e1c66b0c89370614880890499087e05c80ad043d36ee30282889b7306a40758146891b12346dbc42b074136062128d8085431a643e087570c5e176c2e086250d1d0a6e15080ab0535359e2848d669b6b09b419f4db3a20a1a3a6d7c4e10cf936b627f85469b53140c3424a1b94360c6c61d4da1888e12a422e4d95888e36526cfc4470952144c8bf845c9b3b14e46cdc69b0f81365625492a108ba1cfc3de4d938c6e0b026c8c4ff0d09363e27f847098df199c637412d81ca05c2093c12d0026049a6c5c5db0d2136260f982be9b0f0de422d4d858c7e157a6b5c30f1ad536061b6839c9aff120435286129afb01142008d7b86ce0e2a6bcc5af0cf935de32085649aeb1a2c28c4d738cca19e26b8c5110a7135be28b84fc9adb111c39e845a8b8b172c2e24d6b864e0c2a6b4c1f30585359e04881989acb07cc1624d63870611da6b0c44d08e9357e2b086390d093576240862f0b8d356e31f85610abe012c1b4838a9ab311342394d5785560b0a6aac3830ac917162ed85c49aa7) (q (ReplayFast.packedGroup 6 0xa3c1a953558b9e473a8aad1551cb5473e99191cf26994d4e224931f888e34524f1d31f13c60c644fe5351862e0c7c18e89e8810f1424043534fa6621a3a9a6c5e10cae1a3a9a5c4491c0d4d261bd8e06a68b0c6428c5303a5ca4c0a9a1c4290c2d0dd610983e708522ff41ba5325a64a31d29a0c5130d1d4cfe33382dea67b152c2f08576a6734cb4972916d0bf1353e2b38561070e353a972d2e50c3d4bce979861ea4af1a6c34b868b0cb2111c2899256a66f1364332867aa1eb16bc87a53358cca3802703c6491c0d4a3e94782baa667458c1ac45ad8cd616b2998c5d70c2d4cbe021809a9d0b0dcc742532d8b5e185a994c5a9261e165c30e9127255d4c9e0f3930e86eb008c00b8374a64b02e40568299249d4c8e2a585e10b814c862e785cd164516b62d686769c53167c7148616a63f0c8418d8b208313146c03d86a30311468e34483fc86eb0dd41b391a2a63b0e2c2b252ff80860252953cb9917b24bfc64a4b99a54e2e6298cc2ef158d4c5e1708c34a62b0bbc58853138bc22ee2988c2ef15a13e8e7c68fa302fa3c92987c54d0b521582986c07904a135d66ba8460a61310dc6e753078cd2164a982c5131c6d37b654a8a970bc237b2981c4290bf14bfe1708c28a5fb09ec30d52fb81fa352a951c0ab015a4a8a97cc0ad18e94bd6334859ca5df0b9455752ed85ca2ab2975c51709e94b8e32c851724b94b6605b833ca5af008463a52cf816e31d2963c4c9096e3462962c0b7027d31161888c44a57f007c010822b017231d295dc0b5016e4a8a928d25119714ae63a98d50a56f0c5c1888c46a5530bbc178898ea54f0bbc1728c0893270bc41778992981b0b94606528b88a60092917c65b06521a425cccbb105d22e62912d28b176d2e761748b9c940f48bc503516b8cd21292365c54b0cae1b2a310d16b14a9171e91286210c46171c73684faa44b1ea46ae875124494a96318868483c7078c0ea8560a54708ac94fc02318e949be5e7926f17a94a6e26b84a4a53318fc31984a4a52f169c33a52958bba1684744528f8c5a1172945c2e9173d4a1e18f831714694a06505831b177d498621485f49a6b498422484bf1a6949b62d5854d24d949fe0dd8188a4fb16ac3505279887a373a93bc7970abd432e28b90caa4e716ac8b652718cae1774347526f97ae0a845e84d059a0a342a936c6630b25432e1c890ca9a0b1774682526b95a60b845574fbb8c0e17fc7dd52678bb6178469d4d078bb6178468352658a22144c6744bf18bb617845f8526188921c728b4c4490e3a12fc8b48e5aa4af116c24183a50a6d495629984428de3115432246dd8de21b72929c5171a2d49461778b1aa49f10a430d524b897e11825bcc31116f14926178894e8d971b2c2e44577872215da2e4c54b0bc21722923c68b0f46396a920c5db1d1148fe1c3923d83ea1592365c6cb0ef148de323864917b148ce2ee8dec943f0c4418f8a1ea46306ec6e7522f86220c7c510522d89e61e6c72d4ba594120c545d549fb93f62e9418a89fca4570bc449e5229a4520c7c18b8a26a45327fc18d8bb0a44f12c46774f9381fa06ec7c983471f29488607e81bb1f3d47e62f08c68a28b4b0c34851439f3e3edc2998fbc97530c4418f8317142d27ee18d830f13f5281e5d48315140d39c62818e70800309640004e8784b23a1a6ddc0d11b7544de06691f882cf03240b34183862a060a080c0dd0201003e028800ea2370edc88d4e8fa2864512150c5db054105be0d2816e9cf30bcc73c41e9805a07a26b7c44b1add1bee06686fa8de709843794dd38a123a3a530c1af14c1371e19491788dcb03543724005800a44da6dec06b00de37248a48dc700da36fc9708dbd2616374c31c86312441488e0ba802123b602dc63a81ab0015474e188922281e706b4079504b8afa474a712c5d51c494126825904907563b02912c62b09f5488e035806d16f148862ba859d10751cd62158734a43f0c8c1ab521d887614da909c4a908b5484613f8356a41f194c33a520b8d121e32900c26b041d47ee0e9820c9b4f00f46d351f3828a1db40ad51f18366149a100c1cd040147b6023812a9437286c1878315144d3f465b985d31a153cde18f8321166537fe79b8dff1fa147ae27f8472a3d30ec48c951278cd615342c946f1a24e1bc28a0c0d7053d1b768938efb0dba3c02893d141224d37460148dd0818b00ec07181530249020606284170101478e322836b23c315540124b458c9e2d1434751df8afe1e521f7c1db07dd477613182cb0e0d374605f8dd100ad03ce079919ca3ab053c06380568be3109c29345ef8bde02e42f851d38c6618e431f919104d6082a8e6c0450125471625784b50976340a8e0c03f00b53d2e2ba8f4aa37b14240cc51b98a0a11da8dbc3a51df146d6224845a9edb07247b651a58dd607f26e7cdcf0a75468e0fc85648ebf03043af519b88ae191279bc18102f63cda8afc4eb0a0e457a8c9d193077a0f0c8605193a14e0f24856400f80da073400746cd8a0e3562080c03102fe0402360c6c10d9945fe2af91618c7e11da8afc44d08ed3abe7578eb3074a3ac288dc3af22351a862a6855e88871a84221514d8bba0ca46f6514b87660efc76d5145a28a42a41e590aca28b0f041e190c4a2870eac1db83b5217145061da83b1076e436289fc1cd0e1544e677783a71dc9) (ReplayFast.packedGroup 6 0x39e44a954839cf224eaa40cad515620b9c4a9547f85e651f6174893ca8f730ec1958c08a8f30ca41938c04a8ef315c6338c4f22ee31b2a3accab0a2232baa39c2c5132151c69da8a8515120b9c49d546f8cce51ba073c0e701d21912a24c64f289151be15982dea8db0bbc2d38ad2a8d72bcc2558afea8d314242055467a33a06429e3d3c7152551966448cab22ee32529ecc2f127b1516e28893dd99f6265466b5315a62a2b328b4c32724652ede21c93dc932b10dc4ca4bb5976e2ed45d79405176130f661f8c3d22d230ea71ace351afd4fae5da851717654f762e88d7ea7b709bc14f4991931e26424cac37b097a42c24c8d3dd1535263e9ed93ea898f265464a44bb897612b425d84c7132112ee64584bb131d5166a2d84c528b1518ea31912a932b32842578994a8c728641f09134a8c3130c2668956935f130c26689ae934f130c26689a696db130c25b8b6c99df130c25b8ceea8bf12dc645545d898612dc674545b99e612e44d95459895626ea928c2e312a51e2e3c584a4a1ab0f4c86a4d1f8cae347a19ec0ab01520cf25fad25117e9515e31b8678a8ab0d941cf545387a63332a28c44715e938a6327879b0f7638a433a544f84da0cf2a26c66b0b29325e2248447192d377e2ed8ddf1cb515de2ec8576a89702b49995411a8221ea2347c6590c5a1a3aa24c6590cb630b2948d2910c19511e056852aa88b138433c54438892112c67954418a0e11ca974c0dd25d150fe334864523c3154c8f0543da6e20092a1dc4b717b950e61be84768c5b4acc24244f78c5a13daa1bc3a9090550d656582e9154d4c5e56382e91545303698b8bee973b30341778b9c981b30345da543381a2181412d925e871b0e342c9537d89a219ea6ecc6590896145c6ec8692a5d70f4c975536ba6fa4daa046c08d237930ae61582e3136950c62688d589b3b3674349542f80560c749e3539d8a0e4e72a16c43b1b9d50ae1bc840aa85314442898d128057144401554278226137c23954258a22144c4da53a18a224e829dad3b505da0b8449e4e6d94aa170673685c087f30f4c1fc542381ea129c22e542188720fe2a0fc193032a0104094541d85c22b32a0dc27900054fe69fc855ea833198424254179b2a2dfa9a2c5cf268950562299116a827500429b526f8f764d3a5eac42704252f065e08bcf17aa0f4c93754118ea213daa07c4ab098a26daa06c4b10996269aa05c11b03ee0b0a6a9c4bd1aa6454aa04c0f5058132fe25e8cbea80f19dc33e866509c95016288917786f610dc25e917723694d3e32c8513269d500e2899270a8031a6c3c64785850218322ddc5bb0f092b7621c8adca7ff176c32d868ea7fb025c06a8358a7f70dec8a94d518a9a158a65fc44906f610dc65f91b507a61cf45f38d50a7f3012c0fc532188920f4c25e8cbf86f610dc22d83f90bca1d025e3c37b26952d7e5af85d50b9a2dca5afccbf0b9e2d7a597d321178e2cba9fbc5db0c154fd600a802307154fce1bd8c7ea7e3189c7034dc38a9a370a669ccd30b9a173c5b14cdb99b617342e78b6499b7336c2ea8b88a7df169457653ed86fe15929b9d373177e0c645994fd1898a4f5a5bacfd10b96173c5ba53eb950a0ba454453e9a29212929f3c4bd18694f961728aa8a7c7132464753e19a5a112468153dfa7be2fbc25e8bd8a7bf13242618bd0a7bb2ac41708ad4a7b70bbc1728a9ea7b30bbc4a053d7938a12f44d953d1888e381a9e7d3d1097a13249e753d38b4e25428e2d3d1097a13244d991c519e54f469e984c327a14f566dc8192a7a733ac25b8d02a7a312ac68e53cf896233ca9e6c50702264f2e26f84730c6a392a5f3c51117cd4f2626584b112d14f1e289851117b54f1621b860aa7872a2418c8a6aa78309a49dfc0d505394ef62d38a98978f17545e353bb899a12dc4db4523815a148a298c531213a14d480045318a6214bc7fe53b99ffe426c29990a0832f01cc0388196a76f15440f253b592820b8c54f52c5a58a084a87dc43d21f54ece1348224a6fb0c5c9be53b185e225fa35cc3830d714e46172939085430f4c150538189be19f295cc50727012da628792b921ed2d9e5b385cd0b9e172c5b453af886e132429b538da71a173c2e58b92a75b4eb42e685cf16d54eb65c885d519c944a62d59128a75716ac33d53a98b9e172c59e53a78a2612cc38f8e96a43f09fc90f53a5a4b23a5a9d1c1130331334e5c285d519a54e862898c96a73f15442a68702a73b113426884708b4317742d0860aa73744149a65399a62e0b941778c0ea72f08149cac5990b2a4e4e216839aa7230bc44bd52eb88964baa9c0c4df270118962ed85c10c4a1a429c5c4c927154e3e2cf8562a71b35242e98b90a717169c9164ce38a26463a5c7c4371cb12d9e5b38ce30baa2e3a9c4c36707cd36ce3d486570bba144c6d94b678ba2174c5b35387863a48b29c2c041012542ce85990bf07563be29c1c51124b94e060898478a6ff0c745ab537d863a2d529bcc32925414dde1358618a6eb0c744fb5373862e0c745ae53718cd615543225317a62e32ba9b7c04101aa024a9b6c5170a2234729b3c63f0c6a4d9a596cbb906322cb29b5cb2b06322eda9b4c4370a6d4d9e102859c9887191c6215365878a0efc1d990a6a6c713746d6535f8a9a16a42af535d8cd219129adc66b23c54d661948df4a6af))) (q (ReplayFast.packedGroup 6 0x27b43db8da906c20c14a7e83b906c553f618283611cc61234a23c3a506594d162818546a5d302a4a2352379506173c8e78b16970b53945dd4b83970a17845c14d1f8c9648da61ec6591a3d304e12f92e88f6f05b40388c3d0f6e304ca4747b7987a05b403887b718273e6c02194cc8f6f26443db816d26be27b49a285650ace15442cf822929ba04dc60954fb825e0092a71c2770415537673c94e5282f4f64544534593224c5461e87b702da4d7c4f68071008607e497394b5003e15440e9855f0b3e505c609866d026e191498fc4ed06c5304e98a84e30a424c7c9d08bbb20b22d746098bf4a63f138c98a94e51cf22bcc98f9345064e538c62e8c730d1d505e4c8863508ae04dc16f8e79064653949ec8bbb17ce3a229a2d4e515e62fd49a280f502b54d16324845d282e1a2c9a252e986064ba2a68c27b0bf14c4e3a3910c9827085c6234c0f9566191c607832b055229c44338ad0981f304c6038c0f166e4c4c10b843720ad4d5632382e914da2a745558aad06325342837d18905561c32732c2ab1cc930f601187b7002e05b42a7856503f2157c9af89ed045230f49e7948708a641bc9aa833723120aac33694611fa226bc32282f305fa085c49f5355a90e4d54a58907b290152c6174947989862a8a9aad3cf13da462415591850cda3f440c5864505e60bf411a8239060624fa61ec023002e07e44f6906f187a53ec19b52df85e63a244a685e1129d30f601180170b3e41bc0fc9479187a4284a6e8b5ca143396c3cc910525be2d148c594b1262541ee9588cb58c7a445261ec0230b3e14249aa9475045246248c284ed031610141e78cb5187a4b7c850905906063faa0b3ceff20b241ec0b39036a8f3167c4f694fd273651e411a9114a737396c17487991556526c9cd8aaca9fb27b4a7dd18909da53061b19114a8eb06c4293535587c21012837c09720d70354a5e4cb596ba51d465c935519693b2e765906b075641ba3dbc16d26be02443db94fb0a0636a431c856507ce091ca6054fb82da3f1c048816d26be4c54a5394f305de4f7ca7254f987523baaa21c59f299d4c7ea21931ea9ef510c98f8cfa8f6f02440b6935f0a9e159412387b70a0653d4a6047b78a9e05b42b281f30abe4d7ca47859f01221eda5ddce5b168a1e645dd910526224d3456754e585de539454b85e115291ede98a87b7294d53d69278212a99f4c54a5394f3299e1edaa53d31528ca4c645658ac525be45da3dbd4f329ca396c17794a70f322f9c19387b6a9e72bcc5fa94f19612131c5724be797ce14442f08be4a9db063c0ad540d962210dc57252dfa81a2b320b6c16d261e16a4a7692dea9df18dc15594c300060d942cc54cda22e530ca6654ed848e187aa75c66b29d352d432254afa8f252ba96fc61f25ca4b7aa6ed4dd1929539e06a861ea9cb524ca5383271d11538e636851318b9538632494d0a9bf0d94a61533ba9624cec54f54dd982e311c7218cb8a77713249dd54db88b6111c5dacbb515914c6698c8a8ca9b3418c810822f2085535e64a832718ad31466288327191953560778644a9a702ac054833aa9a30c9c6fa54cf85de4f7aa66c1090581531ea638a82a5f3432478290dc82db27b40b6804525f2035404b8401053209ac8039114a99719b437854c994d60bbc53854c78b4a29f2713ce270ac153162b086410a9e154416194bf8212009297cc16d297e0d9c20092f91bed530e15682af00494c861c09320a97f52fc28494c1a982186aa5ac2b1296953068cb8684a97f05b46fb94bd8d76186a8c1c13b230639a2a5dcb8b097a2dda24ac49509161912a30d4611fa152e65c58511170d05b60b682470aba187aa5bc3650db952d61598024a9630ca41958ab2a8e709e41055197a32e002a969c18b02b505b6048938902d92ed61778a8e82db0114048816d13da01c4a398bb507024b4c6d483d5264239e49ec948317754c8608f94a2a5a72ed4a3993210a0e27b496994b1023e39e498a84c929670d8c34252d38a0e11b496954b18a0e4b4aa57cc470656305aa56c4370a752ed6a398045012205b44f6838b00462ed430d828d2957082ca50d0070d094f5e2898d1499eb499467a4bb58122140c0c782c51cf24f64a418bb49fa33f449eb84cb1a0551cea50824b28e6141c08992d38d0a002c9698192a8e75284125828d008a02444f6838b0046082c8038da90d0a27b40c79473295352240ad54a785de2a1aa52c327061e1a4c961830aa947394c16182ad004952861219321808a02440b6861aa627304c2f08c1097774c4c5dd51f9a3f231aa639cc770bc231ca98ad3151525131e2e6932082db05b412586150ac218e42a784c682db09d40b6822b016e10a40118d290016131e1b8838a897712ec263549f8cda11541598644a93b112c28b9186a9372a9c2888aa8a933141c8818025021611caa4bd49329295196a328caea92b1694567549385de52462d28a94a91f521c9ef82ef27be2bcc25e93149c570244715548d82220b12a45c64305bd522627693e7826e138a8a2c327061e45141854c29a7ce30a2a43d3e3192a12f465753e389864f8aa32d47528c950961a383491fed50362888aca99eb33ac28b8cf4936f50944de8517136d419625e940ca003144c2888af49ff33fe41a3834f20013fe683283491ff15216024838b02520aac1b54e7995aa) (q (ReplayFast.packedGroup 6 0x52c415591890f9a50525b2c1ab0a0614242838b6528ca53c45e34b65935e2d942cf861e96cb26bc8fe8c530a062d94179939b23124b7c193893e96cb140c28489af18a606ac28390a11cb646143cd80f50e7a31445a28b651d1131462eb861a981f044460781a90321312e62989af0a06141c0d5930f18a2521ca46879318953146281861f0b3e52343c99481273642825b2cc5116ca30fa628c51118a24fcc9254c53935e06ac28185090a0e317c5c0935f18a5317e28389af0356140c284930f18a7510c30f4c4ba9623f42624c1a902812e36025855e96c7130c9f749af8a12140c2838683035605b43cf89af171a2f9c6078b63230a04248378df926be19aca424b6389da07dc96e805529022d8c9af85a917052d8e3c18b62981f4ac408882af28cd2f9e05a92da96cb336c5b24b8d835614244d78503261e1e0c15f948d0f260ab4114948116c74d5460749af8356142428389af16c6185c3c1935f1703012c5c6838a96c7141c28481ab0a06167c2d494ce8f3f534c3cf49af8a0e06ac2818509261e1e0ca2186168f071aec3c146cb815a0a620d5c16d0356140c36541ab82da06ac28386ca8e6f472c8ff823305f906ae0b681ab0d951b960ea82288d9706540cc928506a908ee32081d727f106ae63885090dca06ac3658fd128c2130c39b83590626191c0f3827f135e2d7c10b823a8e6f132462946cb83564f3c1aa8359051e54420d5c5090d061b940b686cb03de07dc0d584ed00c20d541ac832307d20a3c62480f5057a04245c0833316c61cdc6ad8c4b03ee2e0a39bc4ed0b52157458894b927ba516c5f3873696c707bc19181f716c5312e2af854f273e44f40a085271ca92e0ea5b838a96c713b45b18d5b1b8638a430b873d0bae17e4744913d27de153c52f846096c7167c2d4855d0c2a396c7448799220a462c5b18cdb16ca47e25c0c16d0d961b940fb81ab00c20d541ac828f0a120c8c2768e13067e02dc0d994cd0426153c5c08b8309da16a42ae8b111612516c73f87369703153c5c08b83a96e157a5c0c59f0b52157430a8e5b0f3244148c58b8116c714446698b8316c60c4ca854c498322461494e41aba562044415781aa8d9714243728a371892375c08781f9004615441c5935f0abe167c1aa83230d9531263728a3702da06ae0c8919d03560d5251bc01f146d2dbe68a94531a452d8e5b7899516c51b960b686e50d0a18e42b28bef832a0664039950101ca4a14024800b17d70d9c0124b8199b62d945f54b499fa213245a446e58dca1e4c5b8c35506b20a3c8fa4b658c8e396c916879b0e7a0c4c5b88b650e362e025f5cc4b18be47e486a8c6a97cf19247119477042e34325c1cc4918c6318421b85e121b526161f3854f06ce1592372c50902da063c987835506461b942cf89850c2d1b9668f86cb27be1b9465f8b4989862baa372c4c90e6e12f467d46cb9a3e1b9466d8b491a8231b45c586cb17dd2d26744922d23f22d24a8646e59a3e2e0c9d694b90e6e1b945f54b839cb63a243cc9105231614445f38cd3270e2e0a65fd4bb1a8231b4365d3e119be34f46968217054e1b2a5a4c31d06222d225f5cbd9179632fc5f54985a61e14242b085670c3e153c8a8828f071626142fc4ded802a008c98e4985816e0124a3346e598ce34dc18894fc831f0a4c128416d80e205b43728985031e36a431e92b11cc6447427489898a3e147499949858a0e047c342863b0c7a11dca0582c30aba0e0c0f994e7012d063e372816d13da063c0f781f3008637b4342863d050e08a495882fd09da0d8c7e89461135e085c0a88989097e26126f6c0710a12025c6bec0a92895063e372818f0d0a18f415f418f831e0b12365c3d30d951b960b68d7d0a0e1a1431c86e51aaa0dd40b685070d0a002c31c8565008a3554a8a46e582da35f4283868513da0d5437292e705fa01b402185fb050e31c41ac81f9012e008c0e9950107d60b44803823900a2097463a8005033a0d840b9840f24a935f60b689ed1a3e4b3c9878d7d0a061424638835506b20c8c06a828f1bee159c2cf951329da37b49ef94611fa24924178831d1bea25326f6cd1f1bda2c449ee8737a75a52e428894770626497431486570e6e35126f6ce891cb61e648828ded24920bc42f0894c9afb4b3c0b686850c7215946be800b13da0d64530ca61200d4b3e0b68043259e142463893fca59f010c0b689ed0d0a4b3c638835903f2008c0e98e63226a401a967c16d0d0a010c9678375001654563728c71012d4b3e0b68685008627b404881f9003e008c0e99501259e0d8c9e78355283e04dc0d791d8a59f138c276813706aa0d648ec92cf200d544e27184ed2a2304dc09a833eaa1f09cc115550d86262caaa5ccb6b170e2ddca5c9176a9e32bcca788b1aaa17193c6214db1a39636c2a84c5bd04395406011801f233a475c05b87b798ea002a0b6c16d0f6e141ca80811f2a0f11dca82c643058154063db850702da4d7c03895011322541c23b863f0aca010ca8255078a0e044c6d4863b08e2129ca6e550588ee387423c86350c86114488184dd03a6540e16f81af0281540698a87b702da4d7ca8181132a01540e73c84c929b954063db850702da11dc228819329ff06a48ce54fd854e1cda5e3cb8b06322f1aa0ad4151cc92f1e66f8d031a5a17545e35415a99650523dbc16d26be) (ReplayFast.packedGroup 6 0x4ee626e854692d325ac28989688a6314c49dc54cb8a9a16ac2b054c783b609c410454bb81c6485c09f4c4981d63122a5cc03b228d04a601d81288ebb05140a180a90eb952c6212836d0745529e15580470581412e8258df90ac9469621184170a6d003e00791a4a927038c0a1420f84f2083aa44c1af02892e5ea448c0705de2e5aa44c2e905ca2ebaa41c119058951de10281f8a8d3530c01281050581519e2cf9008a8cb154c1cb8598a8c3111c256924708b9517e08f9184a8b7487c6c5545386620d4aa25c5050819510e8818470a8570ccc1a854278bd21efaa12ca95282f0b9455552918bb6193c1aa83231b161efc3529290a7d344d49f453fd80962faa9fcd3e116324fce2e88ae0a7c3172c2e68ae2a7bf01d4038824910394f762c285248e571cf439546d58ba21b5296ac16325a94f661d590b4a7af03f4230539b888e1a9e3538674a7330a4c30c5287a2c21592940d287250136ee12d8dbaa64b19949925397812251a29a8c507284d278e9a889e29ccf199ca224de79cce47248a4800a8433008c6f3409f8432027a9c3c03d22f94d6e148828b01754d56024915102494c9626a867aa64307cc128531d80920e2a984c2af058147ae26e91eaa60f0c5427952f389ba1502973c1bb0a714b7e9798616a5b7130c2648cfe9bc7378c72d52cf84a2093c145822aa59725141788a8ca59314448bc529d816a02dc2fa4a2b80e628aa92ac07100ee102a925ce8f1dc253e47805237a96a532a466c3990bd64c1a3f5c7eb119a0bb443f47d185e60bbc3e840d381a6025a916c54f244b0e042af51ffa84a418c1a78ffe8003030c00051f9a73248927e8c5670ac2153c1c54e79a9a20d5a3f3c4c9099a1f9a61ec64f18791d7e018819f0ebd163e2c786449853112422f49af8a1a150239bc66b0b3106aea3c8c2882db05b439b81ab03e60afc156878e83ab19ac88194e88357075428381ab02da4e8c5dd428d87ce002a0f1c55103da15820eac16d03aa14247e8816d03561cdc5dd81d51322523c4d7828d049a094403a81e303ea04bc631cc4b00490a360d5899103aa523c4d7816d0e6e14241468b8523f2093a5c2c1e3045526be0b687370a1226bc128855d081926be28486851ba61ee4a44836283ab1cdc0b689af049a09440ea8c62935f06ac5dd873702da2e144d78e7923f30154a478bbb132204dc27194b2970b06ac2819315294e2e14177931915222a5c2638a8aa25701240944fd19b522fbc8914d2da6da4f5c6964e799b5227bc0ca8bc70206475c05b8213001526be12789af1cf2078c3c74e79849e01d42ab8ded259136c62a88dec98d7114c1bb4c63849a08ac62fc2750c3526be12782510aca0a342a8822a8f1f093c128828d04551cde0d589af0e6e1e3c9af930f0b5215341c0838918be047c0cb94cc98bf26445dd81f90cd645cc9cb478f8e6e36c439b89af02da317c3c74bbb977639e262fc38308191e3e0b681ab135e1cdc3c793a31cf12d9628987208f1f1e3c98a8b651777505c9ec948296cb044c26e8541032203cc239478f96ca505c8b9878e96cb132432391fe8f1f1324a4a8ac51cb610dc3d1869b274214da39bc9af035605b43c7935f16ca1cdc5dd8c6b06fe317c631948098d74c3c9af804b0a9a16a48a8838b1ab600741b2912b05824ac4635928929023f441b1935a977705b40d5878f16ca4d7c4d78bbb23f20dfc62f8c6328fd47e65dd82f302da06ac3c78b650e6e4c3c9af804b0a9a16a41c58d5b003a0d9489582c1256231ac07a893f129625148fc83271b2a251a895c63d22552eee0b681ab0f1e2d949af89af245a0dfc62f8bbaa45b06ac0b6878f16ca1cdca43930f26be012c2d491510716356c00e8bbb23120aac9ad84ed240f01841b1512b8c6e53bc2f6859296cb4c3c9af804b0a9a16a44c88b65047607e4335820506fe0b7c2ca9395027a17b419d4e2383ee533239bcda90c7a502c16082bf2562018408481ef04fa1cdc0058e2317d6448a62fc79303de0aaca058cd29777317c538478f8f1e26bc0b68199032a0424a7f478f935e06ac3c784a70a8e523a3c7c1ab02da1e3c5dd912b22460dfc9924bbb8f1e06ac68f89af29ba2eec9b98af3275a2b9490384d70a8d2eeea7294950d522eea903c5190d164fec57f478f835626bc0b693150f1e481c5848bf515e64dcc2888a83246e173c1e7942b2695481e0d5878f170b53cc98a478f8356347c98c94e51596539498a864f089214445c294c715122acc1899311054e2b3c2e7878ea3ff524c17793c314d62a2c2ea922c99a706640ca810919a547e6334930f26be012c2a685a90716356c1cb84a5260e17aca3a51f58556371239bc79f0e6e0c0286ac4c328bd42862648a92a0df011c0fc4e7f86021cdc13e4e2384261b2ca7a4db1935e047c0cb8e231a7a36c2711c4770c7e34f423b856508a2445a6d8c389299a4c8269ec381089e11da68ac5d50b9e3212378c6690de1334e0398024997f043c0264c6d8baa4c22635d2b109d92fae03b8bea98c704440cc4c61864e0c2262fcad1158e2acc7218a9e98a70c040058db1059d0a6605380b10531312e2a79206981f09a41134bc7a5960652365c0b90d952e0610b830696cb4d7c5c0930e935f140c28381ab02da26bc6298c4b16ca187c2ac8bc7181e3f425e3c5070a06521c9e7868305e6)))) (q (q (ReplayFast.packedGroup 6 0x3bda434c2bf230a011c092449d90d2127417882ed191112765d782f3179512461938ab4891312442448644892f125c24e919090f3325451a80fd177d21be18b831d06222d02436c509080921a64d2896505de2632430c1df1bd92176024812a90b32b3c1778a9490af37ec6fc824e90a30c6c91848359266290c07d8a04903b20d440e484d8656402a41ac835037e06dc4e74835959a06d44ec481d929625040dd8928902b192c72c480d87620e9477247f5877642f23f4c4e109b21482315cef9076e42fa0bbc82902ee20b40bb862b1d5220d418980b1015e01dc03a8073107e173c10b833b064e40fc7e984f124b518ae7548177103a20344164177aa36388440e951b1c42384c0bb8815231218ac08c87e901ea20d47548647107e20bc2e784490fe92056a8d8e21102a004400d81f9261e20f240ac5a51d512036727880585de20823ffc1bb03051fe6226935c832f047c0cb47f58ce634ba3f8d51d10d20c4c42647ef8bea449a112c22510a9065e28381968fd337fc3fc83130fe11f863f084ad097e23da3f0c8e30966239a3edce3b11e51f4e21d853a8f9f02cc05885f88f93111c256845c8f5703f47d1471d80e201cc0c887ef103a386441f4177aa361eac4848ea902ee0044038801b003a1c7466985030f56245428480730322047c07a86471c9e22b447587e91c2a21841898e0c8f5705dc00880710036007438e8cd30a12140c0398191023e03d475487ab113a228c45387c911311eae0bb801100e2006c00e871d19a61424727850300e6064408f80f51d521eac42c8a7310ba215c3e4c3d31a691eae0bb801100e2006c00e871d19a614247278e150a0601cc0c8811f01ea3aa43238313106a1eac3ed88cf1c1a235a3d5c217062605dc00880710036007438e8cd30a12393c70a8ea90c8e32cc2cf933122151c763d581768c57461470942258ffe232445f88b5112a085c3f04177844a21b400c801102ee048c3fa417782ee089475486471c9e38543e487cf0ff2201440a87f1042e0f4c18987d310221ea46ae87510c561c723e9c07500ee393c3f888150ff2085c70f8d908f9f01dc03987d314e621843e7885107a6058c6e48fcd036e364442e47d380ee01c4406886f00f621e43e988ad07a63d1c6cb81b71b22229a43cc07100e6058c10b8da31e4e1fa40db8d91122921be44c821711b5203603a80730fc222643ed81631b7e3f140db8d9111ad1f8603b807100ea01cc03d8f531e560f4c0b188ac8f9301c403a87e1101a235442c807b123e3cfc6c681b71c5d05de112886d0032004409287f51c9e05dc4068859123e223a0bbc22500220064092807700ea05dc3e487f9100a20543f883d3042e3e9c0a58ff082ef01c4039888f02ee3e1c43788eb11b622b443080f900f6058c784486f923a0f4c53947f590f21fd4437887d07a605da6ffc321062a393c42842259d5238c43f3866f1c6201c400c801100e6495409284ed0fde37fc1124f878fc21f6c1e987e882ef01dc038807302ee3e1c7e681811e653e1e03b807100e605dc7c352558a0a0e0c92a486d90da3aa2a8ec311063a2142712c66f177521b617887cc8faf07e498747d18fa21f5c178886c9c2b38547128a72aa373aa42d388448b830f4c2e685c109e9546631b86410b25519e2e58924a32701ec1ff4f3d8b3e0edc8c94ea99096519c2cf86770cca02bc00c8146923f228c10b8908923b085c45183d3113124460bf8f3c839f3aa40e7490380e201d412648d9923e244448e8903054223629efc83f27be085c41451618a0a0e0c8b08d54aa2f1734279523d871248f2a8ac24f2a27035404a55118aa207b46aa550d864213caa80c533034207120afc15f06b12f8621e8be0a9ff4d6c1ab54fd8072056aa7cca4701f6282a2f6c5ed0c3136ee0688dba841f083c9008618a9e31674a4582d30c89522e13b8002a46f010404d51f7855a0afa8e0c1f31f95459e282838308e1310691b80248aef168c2bb4b5796ae32c410b8c409f9303247e44c538496314a7e4c0cd01a23aca316c6590c5a1a4a7c7c4470cb24a8428984a90c593e2e26e847881a7141ca2140398072034a7c2c7b706ce002a7bece1d09fe133c02484709e8741b422391669e5f10bc0b44f298a0e11da753c5dd0cae456a74fc18102f63ca274dc63529153a660e982d91d2b09dc1044c4984ea08aa4f7c64909e51b8626d867a8d6b1ad40bf817b1e851ad679781811f91073e0e78f188387070c78742259e3e3e2c0be8f9e842b3e0c0be8f96839f3e640be8f8483873df40be8f8e82d309ec2fa40c1803e048a03ec07d09fe11b42a3407d80fa052c8e08e9b00f227bca78892880fb4704a788e1d1d3613fc03e85430a8e1cd401480c1029e073a060c19d18923a5203ec4ff23823a6c70e94f10a8e150c2968ea10e6a3a7c1d78ea70826014c0608069068231249788e95003e036c0ce81c30dc21b7c8fb86b50d7e05a410a807d00663a6210ac253045a085411254f583b6160410554f3a44608e2a78c4dd02b53a6e27f854708da150c39a91c11d3553be1548308a9db0a143424e9b830205f403c89ef1d2a06b48ed4225844a3a6a74acf851f120ec474a54e783620512a72c04b29bb0e0401254cf85b20d428dfc06d00d63caa6ddc25b237e36ea007c25d001d47068e094cd81ae0d628e0c4ff2382) (q (ReplayFast.packedGroup 6 0x9ac78781cd01720924010924d044216f420f40df81d63c2400680df1e1e09dc78a82711e220c0c13f834706a22aca10ec01300bd037e11b800d017203ac784806b0492008406f8f210846087478c87690e162354788827323ba3c5210ec70b0aea3db44678f0c81bf0fa4028870b046e00340758f0900d603bc076824900424aac8e880df1e2a08dc0758f0900d6003405c80210e86221a06fc0b9015609cc78881cd043a3d2c74580df1e3108de07588be81bf360c6e4849f1e4615ec1d1400d801a3c6c11b92d6801b015c0068f1501be04ec19f40df87263c642098f25083a006402b8237017602f40068f1501be3c3c0758f09049200841d1856904a637f21c9c4131e4a037c78785750725104e11b800d1e2a03bc07680211b0653442b485871e32107c1c9c01900ae08dc05d80bd001a3c5406f8f0f01d63c24124841904a63c8445a806b0e0e0b1c451425380d6069438382c7067d08de6df8f1101d63c2411b8f19085610942168f211e363c94278920c846f3c7400980ad07620eb4745873100b500360758f0901b6007c00682530d9e08dc217842907263c8211bc00d0b1603ac78480df1e1e03bc076801f1b06104c2b485871e3208dc394c1a30492008446a858f8832107e63a8f1a882717e400643939e3605bc181823685bb127c6d14253801a162c0758f090346037c787805100d603bc07682490042360c39482531e423c7420984111e323c6c24f85872961094e6c1841f1e32161c3ca400d8b16003211bc22b1e21003679280eb1e12068c06f8f0f00a201ac12482dd0b1e4aac91d91d12472094c23d88951e3215d41c9800d046d094e0758f0900d609240d180df1e1e01442c792ab23a200841298575073e3c62129c0df1e1e007c1158f1104020b1c12948879e3215d48ee458f8846108420e8f211e323c6c24f94b085bb3c942b482dd0cd6094e0758f0901be3c3c124801f04563c44165825285bb03bc0768d83110d094e0d1805100d60c0c1008c0124ea178c91d40df81d63c2403580ef01da09246c1858f058e0b6478a81a305ba3c6402982530b123c9497084211e22162c95580df065e0d24785458b819e3c7216ec58f01da03bc6c182dd0c8a007c2c5820a8b1f007c1044253803e082a124cded04923c941308cb28493094c216842f08523c7478c8f211e360ec41248e8a84a737b41298019003e015c1158f1104aa3c4c48a8e8b123e082a2c4c5890b1d37f62958f209bdb3c3c12e8f1104a636fe00f822a83bf10a463a41dd9bda360c0ee81df09123c7c0118015073a02b41e38dbe9bdb008c1cf48db85624d9c9b8469d80a21a7246bc3b11e311ab6216805704de13be48a80112241032e1a080cf1e1606848f380ca83370984a8440cd833613bc791801722423c4c1b68f1b00de0d9478b8f1d08220334247c3b91e3d033624b8f0b019a1234247857f0b0a3c94787860500a237f2277c19b06ca3c5c1dd8f1c84bf015c129825b122a3c4a0cdc42b0e85015e02b81b11e41015e2778e8b1e3a033c12f8f1900ae3c3c0cd80b70152105446b81490e1e016c7868017073a15a43568f6d11b5235e78e8f0b0a66105406780571e1e01440cd81af03523c54784826300d61ca42b88349038913be78e825f1e3202dc1e383bd1e3e13bc78b46ad80d606a478440cf819e3c2a12fcf1d1bda04e61d88e8a818f0784115405780ae3a2c46b81330152018a02bcf0b029e04e478580c7009e06c479081af1e2a066c02b86af0d5a15c46ff94c71e22097c20a8f1c9bff3c2c0d88f21035e3c540cd813d0266251c1a48513038904e605a80af1b0600b40178f0d1e2e074c10582090cd60b5c09c88e691af02a405a88d69bdb02a48d08f17074a3c726e5c241053937261e48f1c9b7f017c7454da3885a0e8a6c6c1af028d35761d28f188197032c0a795009a6b0b5c322836b01de440c22b4cb3a5c23c4244ccf2501720e5c44c43e9884210741f48f189913067c5d7c2d91e29247e2c8891e940b03b4a6a41cb839609740fe498d81ae1bfe37f8e8a923f3c642c083b71e4524762c2821f0739245606b80ba921323cc78e425f80da097c91d48f78eb223ce1de8f1691d73c7409b841308223c641eb8f1a91cf0dac6e5448f833606747848157091e03ac0a048e39e3e055c978469d85b23c3a124c06f075e3c8c1d28f170f723c4c24b8f0b019e104c02981a10d7e092224bc25304aa095c12d8f111e1e53d479242499e1614cc0d083a51e2e1ee4789803f019e1b7c0308149069e0712117c1d31e1a1a740edcd83002a008c0ef81dd11c6076c0f380ad01ae3c4c12481db1e2208bc78f8f1d1e1614d40118d830736125c2a28a7a91c712241cd80ad00bd236e3d98f1291af3dfc02f48d580da44fa467cf1d07623a2c01e83ad00c21cc60ab8f1e800f03340d080068e17033478543e9a2923c6a003c6030ada0fa403680071e221cc4139822d044d0fa612b80510e16497c0e381cd045a0fa478848c99e42068478548bf9e1222d60ce8f0a915b0a241a78f0a914706bc4568145091e228a456c6ff1d16055c451cf1f113b0eb478e46ff87623c7210ec1cd043a3d2c78c421d839a099490c8f0d045e07f42b48d811e3616f410e924d0dfe44dc78548998736225624f868d1e41223e2ea83191cad21f643e8ee1076242c243ec3a50756) (ReplayFast.packedGroup 6 0x34aa0eec0b50415076e43e83bd1dd5072e79791c8839311348b341a789a635620b7c381071211bca514161842e0aa41958313060d05460818d66827306cc29440eb83e2048416140df8c8218cc16f40db882a069c35f40d988024e22067c35d07b503368a4840680af02ac104400d83a6239a003c057019a003400380d8819b033478c898d0019033600680ad000e3a2c3ac8908819712cc25f8c8a801b058478c800d019610ac46440cb80ae3c740b08f19000e23dc74540579e3a058478c800703923a2a006cf1d000e3a2c47981611e320d940068f1100ea058478c805701960e746e680bb07363c5413a88988197001c745804f01961c2c0668f0f04ae058478c84251e3610ac7908df10dfa3c742168f250c0a0a241a0800d1e22015c0678d291e29033e06580cd1e1e095c38580071d16013c0b08f19084a3c6c2158f211be21bf478e842d1e4a1814743400d9e3a00340b08f19019603347878257000e3a2c385804f00ae01b40e688d51be615a437a83bd1e2e0d946c08795073a3c6c79280b90b7a36ec1108341064e07ec78a400d82c23c64006805701b6033c0a040db82c23c64006805711d6051c067c49f01bd03360038e8b1e3a235c78e80cd0172001c74580cf27ba23ca067cf1d000e077c74540cd9e3a001c74581df0272032c38580071d16013c00680570b0a1b4406d8f0d1e4200b420a80cd1e4a077412d8211078e080478f8d811e3601bc07591ba819b161402b842d02a1032e0038e8b1e26033479181db1e3a032c787826b0b0a05ba065c0cb1e1a3c740668f23000e3a2c2ae88f281973c7478981db0196015c06786ab0dd2072c7b28f111e4a10b41f240cf800e3a2c067800d00ae4cac1e38149046e3c7a117c2691b9507f62d48df883b73c640b0c0070dfd03ae0a4823681973c740668f230196058479280eb1e1e15d478c8569000e3a2c1de8f1706ca0e7c0e4c3c709263c7a0b0c61527b5032e0758f0f0ad2033479181610c2a0a3c7928f1d04ca15d478c805707d2001c745804f02a236042158f1b1e4201bc065416181d63c3c2b480cd1e4605843c0829d1e4a02e42ba8f190a4a3c5c78e8007077a3a2a0b0c0eb1e1e0a2c2b481611e3215d42f78f24838f16d435841618ad203ac7878f1d00ae36040a8842b02c210b479241619e423c6c208806f000e3a2c02782650195054605d801d073903ae78e856901d604e678c8007027103ae13580071d1605bc78e40cd82c2001e78e80cd02a203ac79180071e4a3c7421681db073905460758f23000e3c943568f131e3a05dc00685690b223c3c12b81510e0249d40fe81c703923c3401e802503b70d941dd8f1682a3001c79286ad1e2603ac79185911e1e095c78e860902a1001e0758f23000e15a42b6856b1e1e3c640ed8f0d12c202ac10f41db81d63c8c003856b1e3215b47878569045e02ac0ed820a845f03ac79180070ad215ac78c856d1e1e087e02f821f0505001e78e8007019b092478c40078bae001c0758f231e3a18040668f1301d608bc30b8b14845f02b4075805523423542066c007084a3c6c0378f0b08563c840d08f1d0a6603ac7918601019e103c05685d704fe096c30e8841088646846f0400781d63c8c0bb8057000e3c3c0668f1301ae3982066c0071e1e08bc78580cd1e2a067c1a58f1d082e03ac791860304fe175c78e861d108621046dd40cd81d63c8c301827f0bae3c2c13b82091e3a1874644869d082e210c1a78dba800f03ac791817704be3c2c0668f210342001c78a82711e261c2c30182530df509c60668f211e16068421180eb1e4605dc12f805701ae0f94788858b11a9001e21180eb1e4605dc7858057000e3c4c136891484a701440758f2302ee003438086fd24ea28e40fe8f651e36071c786836d007a009211bc4930281054638588ac81d73c74785800d00ae05440ce80ea82a3054478987b91e2e08dc1298493091d094e0a88f130f72357478b4237801a015c0a081571e3e08dc44e8f18846f055c78f8f0b019a3c840d08f1d02a23c4c3dc83b91e2d054611b849704fe3c2c067800d00ae092478c834f02a205240ab80cd038a3c842a286df082a094c1eb81471e3637c434e83511181094e7858d83069e05240e286df092e09fc09b84a30936094c35f805111823c3ca45835084a701b403588c31e223c24529835082a33c2c067800d00ae0504249849f1e3e3c842a28151082a1f943f191e484930e9478b83ad1e3e055c7a042379e160034299853511c63c82100c1a7175d05be0b781df87923c8a0b7c1dd0435036e24680da82c3372474540eba33a3c2206fcf1d082a3c8206dc3c71e3d003612480db004203ac784806b001a08dc06f8f2504de09ec13a82791e263c547888f0f0e160c0c028816104023c6416e8f2103be3c6c0b7841b2385080600680df1e4a09e4787827b1e2a09d4788877b001a037c79282791e1e01440758f0904de3c4c3858237017201ac124802124ea163c91d4161801a037c79282791e1e09d4788826f1e261c2c13d8f15017203ac78480ef01da360c2b485870e523c6206fc00d01be3c4c136826904d63c547888f0f04a61bac0b08569059608020b0c2530dd6003406f8f1304d63c3c1368f1504d23c440b08f1905961bca0b0c00d01720582129c0eb1e12003406f8f1304da3c541348f110606))) (q (ReplayFast.packedGroup 6 0x177a05ec1371a6900c60e9803d00ae017c0558961224e00c4253803d03a6015c941805f015625842ae80ad0152029c0a9812f026e00942d5852b1e6a3a1a018c57d007a017c055896103a6015c893803100a600f402f80ab12c2074c02b9283029202f405680a900aa27b474c815302ae533c09b91ff0aba4d7c29585450ebe10546d381811ede32b47bc4da78a8a3f046568fb6882b15148098cad203d060603480530302369c87290a521b610540b54da78a8a014c2108cad02d6426a656c605195a0e946f7475fa0fe3fdc7ac907320c63eb420b80691bbd00c602a92830062055c8384031807a4a0c0e98057029227b43af822d1b4e0fbc15b918902a6055c4528fb51ed241340188fe28ebf4a0c0a4805513da3a640a9815723fe3ed47b49091201e06043af4c59a5d215122bec03d00be02ac4b081d300ae449c62c83ef0afa01549418e7f02ae41fc12a905c98b34b8402a89ed049915f6253803d00be02ac4b0857d03a6015c33580ad0152029c02a92831d320b5c09b8c590c8a16ac29591031d0f15149e74e7f80aa099c130825b1d3240f20d4c06900de3cca096c1a90259398652c8517149d38be0b18dd89c3f02bc19d4e1985d229b2067c3eb019d383688184769bff2a9456482e915fd37f65298474991b112c646470780ee0dcc3834df386360c545594df19396278417489ce86e70dcc8fa4ded963a2a0c1408ad49bc3054c07192170281377e0c0816a8a7f135429f41cb8396002a519c467225928be8f6885d0ac928a67338a2d22f628a46e58a271bbe28bc8b78a33087a354c1bc927c9bbf377c6378a329bbf399c516917b1452372c5138dcd948a1f04a014dcb8cce392a6e4c4031439371e18a8311141536fe1c881ce923b0fbc8e582de843f24742c28023043e02ac105405780ae017a6ddd051207525be108893501fa25ba07fd30706422d0a061d0db0c0641ca018c031018608cc07f4da3835e0d545f34d83835e04fa07fc0dd02fe03fa0c8d1d7032135d6280861f08120354395c409239a10121e6c4ab22a61cac1e64d5d8ec214da6a3cd47099613145e84d4792d612f44b34d4589a20722697c5cd083913de28884f69a1f0cec13692fc99d709ec19d4cb38b9617345e44c898bb6172c45c4c818042005c09545fd9f763eac2fe8fae89ef058c27b400182fe0002630d15110b930362268d8e97b33034a7c80f901ee2f62606c9b3126e03f44b84c018c92192c5d84bf58c92192c5464be182ca3d042064bdd95a625441768a98974f2b145d2c2ef151522d645a8dc68d67307c1708bc885771acc15d40c78c6e18f432180c694472e94188831f14452e7e2648b9e81db03b46c64a1f943e280c50f8315174d120e225851709052ebe195917896f310f421c8cce94a7041c08b80248f0b174c3c245798cae15e2522c4ab24ad285e32c9340901b0ebc4064001834600024f4c243278109c6334827093cf1414a1c49ada3de39fa4d5c1532971269e149824a931b054ca5d496d8cd2519248fc069237d24562268f7c82d318c431c85ef0b3210b48a481690015086600e821892134544a4242b38566535247bc417286518962e5862491e70c7c64047eb861e31823e8c7d10fd51bee37d945891d70b9492848e38a9e4e7a360c2b126e104061eb840880130024360810091af011c8be487d8a02151a0edc1db10fa0ed41d683a71dbd076e0ed88d707820ee477448d7a14e0f1c76d41db83b642a227ac6330c8218e420c43ed889214649a5869907da13d246ad3f106b921b61e7886c919f1a9444c48c98a26402a45fc66526f922d66cd92e6915b1ea438894ee9147082c6fc85510ac122762ee9158913317449e241e5840a079244ac6491a5d221e089815a910b058ca084835885e17d23f1c54d1aa91dc61a387708c1f1a448ab860e846f192411b471b89861c6a3c4c4d526691dee8b284868ed319bc0b6475989fe4bca3a1c5010a851cc61c1935e83b7076c85e47298b564022389c5cb1bbd1c2e5fa9311152d02fe05f8d470bc2352205fc5db0bba3512027c069009e02fc7984707a8d204548c245798a9617842bc47018aaa08aa37fc0ed05691bf62ea950c8df712dc4d346f5a0ca503c4d584b919d51bce51b91ec8dd715349ae46d181c61e2a367c5af0ac1003e0e6800e8d5b515c15f469d89b619f22c5c5dd0b151a5615594148b6b0cac5a7452f8a5e49c22c8c0df0b29163e10b8b788b171e2434a45878962143c39044f7a3160c263dd87130ea613dc184457b8af627a418789e68af70c641898a1684bf109c12f441d8c9235d2067c41d019d0fc676f83f11db914d61b7839a8a4b005400f8124883720d420d80f901fa25b220dc9ad01ee2f4a1f9cc75080d0fb61f683f30e410f6620d83d881d303a494544978a3a1512247c2ab23ea50f2246c7b503e61592221c1f329451096020809488470b0420fc2af028510661b7839e882707cc0b7c16f07d335dc16143e5a3f230321edc43d086e33521c9cbe117b90d7625f8c42860f1ed42b143038526187a16ed4c305850a0e2b18641058509de1c291b884eb529c3c942718aa60e5c2c942698c8e221212fc36718e9094e2e89348849310e445c423781f234ba110c021002e048a108c21101f203ec5044211948a03dc5eb420181f203ec50041fb9a1e144c69341dfa852) (q (ReplayFast.packedGroup 6 0x56a004cc71026e052401e866f02da138c22c812f02ae055445291e7157a118c2ad8e5106aa1d3c11c8287050a09f42909389033a1b6c0044abd8cde167c0068c71026e138c745812f23ce08ec0b6855f0e6f18cc27bc55123860c8c2d28737157a276c27b8b02a3cf05dc2cf85670ac20e243da44698abe11a434251678c82479a631c1770b3e318a01ec03d001a459c910d22123c948c60bb859f0f6a239c2af522185e65252902c1770f6a038c8c251f5a5063d042b351e58b4a25328b3c00d007a47d48f2859f18e248148b35217a8aa1b728e1c2df26ae082a8b3c5670abe15448e180df066605040719185146d36161c18d8522cd48366ef9473273207e2902d4551e821b728fad1e5007a47d433781c9169205dc09d91e925060d8c71291f9a22e153c34a51f5807a19bc8f2816d0392167c81e866f169219b40bb8c71027647a4941919f04760d8c8fa88e72276126c36e51f5a3d205dc2cf855f0f6a010c1f99343080d47a60bb859f1a9f159c1bf8d4ea3cf08ec2b0503d855640f28f2c03d0cde167c27683830abe18e43b951dd8b4a1cdc5678a9513b64884576403d82ee00f41bf81370cde46ec0b6859f23ba156c0979117145e474433784e302b547760bb859f025e353a8e8c0550c3d00f62cf855f02ee00f48e6c12f0f69472e28992e6807b04dc2cf85670cde46ec271803d2393011c0ad51c3a9c646fe6fc8352a37705dc2cf91b9a45a0e0c743855f0aa2294a69ac4d303911cde2d28b0a801b19bc0bb859f0cd64d7c987854d0096003469a917f09d64eec39b922d272a0814018836303a91cde006866f26be4c3c69a917f277613ac39b804b02ee167c6ad915100c20d8c2478bbaa2ff012c2a6866b02ee167c8bf922d232b4e548c8c20529f545fe025854d0cd605dc2cf93f50716138c9e780bd86ca3e440188363017934d6006866f26be4c3c025854d0cd605dc2cf838306fe138c9e79395040a00c41b18d34801b19bc39b935f261e012c2a6866b02ee167c2c9800d026e1c3c916844d29d63e1430f813d25a141463418c751a1e187c204824717cd1cde9af930f0096153433581770b3e1cdc828922d272a08140ea92cd05b23e12828d05126be4c3c025866b02ee167c1c58d5b22a2138c9e783651f2200c41b18dc3091e0b4c62d823aa0a34d7c987804b0a9a19ac0bb859f07060dfc27193cf272a0814018802506c6039c8c2830303f11cde9af930f0096153433581770b3e164c00681370e1e48b422694eb1f0a0ccc8b1861e8e1f19ac1c58d5b09da09c41cb9051094900362cf866b0a9a164c9af930f070604dc2768b49001a0d8c7c291a90e1d00360bb935f261e012c1bf94b50a9a167c3358dc3293e003439b517986f6175470351718c2e4c0c6ba5165862e2cb28abc31f01fa2252316c4470a2618b271bc3211c6d2f7e1778bdea0cb0d2429c4b418a2606ec6ce4753a5aa1d4c937457b8af6419418a8321168144fe327887aa26f2a54178894ca1cb439418e831114dd448619983548b2717ac1cc8592a21705dc2cf91630bda02ea4dbc9b705e24f1a872ca87062629aa291c0a90a454316022819888e719143418472a17f401c4d650a7837627526b6cd6d0f75086600b8218a0ff0aac0a080e3058141c625b84cd128d40ee090903a86fb1414838847308e20df452950718a0a113c8818a53070a11e2832c31b0af5417618d83171391414609e928c8e6f18fc24d8736a09b235c23b4ff19fe20b7a81fc1691e4540f609d8868a0770434012502f888e08da807c51708960b7c191862c8b2319ac136826f0b213fde1238e709fe30ccc0a04fe38ba250b27e6c2b32a053f0619385131b390aee22380fd057611727ddc453287d3ed62ed889886130c5419592c90a22058c1844faf89fe3eba606c4cf18193ebe267854089ef0c5427b4fad86b20d546da81b31cc53eae048850903293e9e0898fa3a38e064a7cec1191aad3e1e08c91849eff0c8c06f4f7d8a0e06627b6c50727713da6125824f01aa0a7a7b2c11f2a093d6606a80989e97026406a861a9e8f098435f4f3f8222064a799c2ab0a693cc627085469e574604a11918497030c4c5c04f2786fa4652792c11b297d3c8e102944c9e434a5c2d38ddd1c793a460718140940b28140a043f186f60fc47484f1f875640ba2bbc54b0aed3c760f98e269e3715740ed4f198ea24b52788cf1105853c5e6da83549e2b0eac8064f138a161a12788c64308ed3c3e08f8e7e9e1b02441284f0b8b9e197a307c5d10c1d3c2608f95051e513be62e585d90c153bbe256906c93eb27d418f8b30901b203477d93d921813a2e08c8e8b06aa46148b884d301d93bae08c8d649d53190431b863d0c861664a0d95189d1704648c282ff02320b148b8864308ea012c1578e8b29b909ce13980c6901b47a44068eee9d170ab48b84e87870614148bf4181863e060273fc50708f138f62e88e3c9bdf039c23388d69bbf15440e9856094a329440bf817d1f392946003817b1e91292e52885171495369e69693c705de4e82656c2b9278d1fd6300860920fd1d7e27f84568bbf1a3484d457d9a86130c680421f80f6001a02bd205001500c601e81d300be015c94180a701562584018821f0d420d94a7d43a987521fd220ad0b9218a0e9486c4181a7ae03f415d403180aa00f402f8031015a) (ReplayFast.packedGroup 6 0x2bc205ec009017a054a743c55f164e3a1a7bac0b51cdf02a414e4b2781c6050405a81af164d377e105826b04951c3e8808a8082a7169c2d28b14817b153433581770b3e054c0f1855f0e1e02f49168383272a2d8c1f38c4185b2002a05ec70f0b3e15342af866f09c602f48fa94b70cde1c3c27193cf0b3e054c05e91f506c615342b081f503c605dc4b3c02501de53aa05ec66f0e1e138c9e781530b3e15342b081f50abe078c3358177017a167c2a681530ac207d40f1817729f51c3e0a9859f0a9a15840fa81e302ee1c3c916873782760092387c1530b3e15342b081f50abe078c3378177026e47d42768b490e1e0d8c1bf8c4082a719bc0bb873702a613ac9dd8ddf0556259c6ab928303de07dc1b191031b85259e0a98ddf0b3e19bc39b879305564eec275928306c6370c00489670b3e461489683950db937f69ca820516c6157a6efc0090e6e054c9dd866f09d6167c6ab9283146e0d8c4b38dc5816e05020a9c7370cde05dc2cf8dc51bbe48b40a94ddf8a9a05dc2768b490f264a0c1b186949b8b153400481770b3e355c51b919f1bfa11346e2804b29ca53ac6ef903e9bfb1cdc6ab92830cde167c27686dd0e6e355c941866f09da2d241b1919f0a9a05dc6fe804b093653aa6fec54d1b8b167c2af4d578a9a167c2b049678cd61fbc8cf8f3312cd2f0e27186dc96c715341c481d492cf449c7c882070be91fbe2a6866b272a0e6c10387ee885b15343358ddf1e4610b47c847378b3e3f2c2a6855f0cde1cdc09b917e8e6f167c7e5854d0abe012c335817706fe04dc8ca457d899215f2181c1f91bbe04dc9ca40ffa552259a004c0090cde05dc2cf80ff09fe48b43db873703c6440c50c844306062eea221d03b0885286652991ea8e6f167c0bb80ff245a054c00480ff09fe19bc39b854709ba2eea39bc59f25ca185c30f84ff26c60a5c8fa87371146286421494a09433167c96f47b780260e24379c6f323cd1cde2cf922d0cd64d7c987854d0bd6442c025813d03f2377c9ca46f38b3e48b40bb855f0c7e18e4319904c81ff19bc0b680090b3e03fc2478d5b0de64fbc63886170bae28640f9873706f21cb496f842f0f6e3dd43378ba70e162ed42e684471c0e1a3c5d4905d27d51ede337866d0f6d1cde07f8a1903ea07cc638859f0abe19bc39b8bba943300242cf861701fe123c37993ef18e2078c5b18d5b0ace15847e883790e5a190496f8049085e35a450c8f751efe38a439e94da943318cc33787b7a5362eea379c59f1ab6153401e8d7b0c3e167c9af8365224e19ac7c88177052a1bcc16986b71b8a1a0c2a146f38cd63e4400582d71b85123e30b861f091e4c0c14991972211123e30f82930c2e4d7c98785eb06fe442482887b681ff167c30f859f001219bc0b6848f01fe0d5437943f18c8e169453e89db1cb22b7a07fc66f02da37f4004848f1432167c1f880171fa23dd42a7855f06f2008c0fc83230c8e461407a8e290e7a2f0c230867f01fe274a1f8c59f0c3e167c50c803d07e239bc98e855b1aad39be1f8859f143200f42b381f724090fc62cf8a19007a0fc41bc915107164c7401f859f001219bc0b68dfd091e15445b18a190c8e037c19181af0282056c2538e2921ca13cc5e185a5165e2d7c07e89da87e319bc0b68dfd0012123c50c859f007a159c7ba873900aa15445b1839f01be0c8c30b8e291cde439432384f316be169479e83f115bd3dd62d284b715f12866004866f02da123c2cf9170891f05dc2cf866b26be4c3c0258a1900420dfc1b4836506ce467c7288f91224e123c01885eb001626b43cf833326652866987854d0b3e00f430b861f1aea17ac39c8a189bfb0024337816d026e37f48f2903d05e252426fec13b026e167c9af930f1bfa012c4b6919f024a0b5c1604dfda61e167c30f87390cda15342c9803d143235d24b3c96705e62ec264ccf751fd605f480d4bc38e7a13cc2308b5e96c7082ca399376964f154410580de8ed72f0c2ea8b268e6f05dc8e646dba00e187a065c0cb193212b464744f7837652b201ec55f0ed61582006c4630c890026004800d244200f47c38009001a525a062d2ff049900f60068009244200f4337817727ce04bc06286390c66153c3da859f1ab605dc27b856711ae470a27bd31d0db50316337800d001200f49f3816d09ee46142cf85610cde05b4006803d0012356c9f384f703e62d8c06283630e9e1cdc8ff94948e6f167c379c7830c2d13de2cf855f16c631848ee400982ee167c27b922d0012054e3c99185021a445a004c66f02da0034004815309ee31c42cf86f30c821cda379c55f0ac20e2411d8a37024637f437981409bfb19b422684728de702dc96f44f78b3e19bc0b6803d0012054c8fa866f16920d8c78941538b3e00248fa800d007a19bc0b684ed09d619b42cf922d02ee31c409d91e7222e08ec0a9804b0ab639449069183271242fc16f41538b3e48b40bb91e7222e31c411d84f70abd00260a980090b3e19bc0b6803d025e1bcc8f391d102b5054e337816d007a002409786f323ce37f42ad846702a60d543a792398ce60d8a6fec59f245a05dc2af863f0aa237f2379c12f0b3e04dc0bb8d5b279e1bcc13a91850f6a03141b18abd8e9e0d52379c59f1ab631c455e919f0de648e43b5855ea47305dc31c863323874e1c0ad4abd8ace3f4463086db807e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24464ee8a7f00f62b820e1c1c31d3e24447e14b3d8b4a2a720fdc1fb0a22494a1f8c3f1166b0c7c18e89c69643272c1908a6c963f27442e689dc87e30fc44e44a1583660d524fece7f1bee3df24edc643055e1e2a08dc2bf058a046ca61486f9e4a0b0a3a9c75306320c3c59a475397f20c4c59b45b790de4f0a2d2c2e915650fc61908315163d054e2e78ae0807b0fc401e815287e316dc2d2876907e116962cf8f1c87e30fc42d285b7007a002455582e905d62b3c74591e487e31d4c2d2803d27de29f456f83f113b60dec2ea934b1605276e53e832113b51d4e3a985b7007a05dc2cf82eb23ca389c0fb81ef18c6257601094688ea7169401e875287e30f141df83f08ea7002455546db818a092a2dbc03d292200f400485a5282d0c36154821702c60c322d3d2e90a8508ee2a687b6807b08ec2d380090b3e00f48e085b6807b00f411d85a7001238a201ec03d0476169c0048aaf05d64f4a216c381055a40ea01ec03d1d1608ec2cf803d0a9a1edc2d38009085a141c8b9858f82264f52216cb670c8e10b43d487110b1e191c3d4871105ca2a5c59881611755163e61b8b3d17422854601858f02c630ca2f6c3b31d9d08ee11d80090b3e47042f6898e8ce33cf488d8edb07763ba22f6cc71047517ae2f5947f05d62a7a2f5d47d128108ee01e823b001217ac27f859f245a4c3c9af817703de1a142f6903b0c6238745b145eb807a4d8c2f5461d935a0d5a2f5c00908ab1d4c17282eb127508ee337823b007a4d7c1bc859f245a15343db816d0012191c2bd867108aa193c36d85eb07364ca42eb80090c8e0ba48ca87ef24b117ae2f586cb0c391b6e5548a6d13962e3c5504671847619bc0b6935f06f2167c01e854d0f6e0024323867105ca0f941748b9716422e3c4fe4671801208ec54282ef153d08ee9af83790b3e00f42a687b70cde05b43238671047613341e284c912ba267472c89d8847738dc01e935f0712167c916930f02ee08ec0f786b9a986164e81d82c08477167c01e854d0f6e442c6ba803d26be0e2498781770a9a00242cf8669089a187c2c992af00aa1ae411d8a370db650fa71bc6710cde05b4004864715522ab453689cb293624f40db85cf1c6d1d4e9158a848ce34d7c1bc803d0b3e15343db866f02da00243238e8b0ce20f1426489d90ea60b9454947539676396460d46718ea600f4745859f0a9a1edc88586711aeb185c2eb90e50c8e0b949e393a48ea700f4745859f007a19bc0b680090ce22aa44e58aa7153a1d4c5524671a61e4d7c2a6859f0cd211342698671047611ca338c59f245a05dc6f791d106c500f601e8d750b3e47043384d759aea00f42d38af09c5343b45694d75807a169c0048a81155e2c647218ac094134a7419f49f58a1a1512473c4d7268919ce8da8be8885b27d42168321141119c600485a70b6f2abc17293bc807b00242cf8e29007a47044c7403d9c5200f40049316807b19cc01e4455a61e07bc9af804b02ee15342cf8669207e164c19b8f850c8a1154473403da2e238a49af83790cde05b4004859f0ce237c48bf85b7007a37fc30b8eef0bae1cec8829194807b167c98781ef0bda4d7c2a6896d20a235d401e517f86420c6c53845b7801238a4337930f0ce24d7c1bc83370dca45fc2718dff088e3bbc703873b220a4cec8ca9043254216dc5865195a6761a428bfc009261e45c49af804b06f240fc8bf9195155a48362e78a6ca3bb0bbc59751719c5200244c74e2998e20024714864715462bbc53a8e3f156938a66388e2885770c7c15d510b85ca2cba714c4c323ba4c3c9af83790012167c88581ef0bda2d8c31b835506460b0407a84610e7a38a22f6d2af0bda0822885c00926be0de48b8910aa3bb31c48ee5205854e06028eec59f0a9a19a42c9930f26be012c1bc866f02da0024885917f23ba40fc6ba87ad07163e148d8896c9aeb0dfc6ba51dda33e00f46bacc751ae945fe987935f00960de4337816d001245c481f917f161a2afc4ee8309160945fe8bf91c3232a173c4e38a7b061229e28e1c3150626271a8cad409083945fe53789cd1572173c190934aa2e30b9454b8a6b1c862a1a885caad14da2a742e7831326962a9a880d2b121ff18f46d450518bd60e642cb503f82ee167c754839729853dfe1c094989bfb15340bb859f245a37f2006c55b001900e601c81989bbf37ec6ef4d1586222aca659ccb3152d2d8e2a68f9106ca4e525a6c9cf1566058c56547ef9a2a29cc2e68b588f6f0e0c2af442d856e0c744fa43038a9e157a077c321083902f618e8311169900260048153001202f40778303085a153433581770b3e3f2c916855f23ea4e541028b6320a2470481f442d89fe05dc2cf922d0f6e1fbc2168a19a2062862181c177089a133c70e891502a6363c2a6838129d604dc944923881df00240a9866b0606167c7e581ef055605dc2a6855f1efe470400491f520a2370c07788e6a0a31b9417e85a724362a027bfc5a70b3e15342af837906061e4c8c491c1056e002454089df160e2bc419084491efe43fc703501b9b1649ec348430380120c0c0a94d578a2e3d0a181c009277a406c6ab859f0a9a157c025866b0606078c828838b06ca3e4400493bd28da417616c8354a0a305dc025904d86fe53ea181c54d0abe012c335919f060540fe9de901b85e24f4a7bfc5a70986) (q (ReplayFast.packedGroup 6 0x171c28c8c430d16517461484b718450a5614a80950f1d20964c783e50bd6140c5d9458f87ca032c2f5803d0cde163c4fa898f04ee3bac6ba8b390c9e1d4e62184b71bfd171e2e58c1e8b1f45cc2c745a5981228445fd8c2502c61faa25fd25522c2355408381170f690f961f280cb0bd619bc4c78277035617ac1f2898f05ba032c3a9803d241a542a22dc5a5250d0f96065866f0b8e06ac41285c7019600f432383e516721464621868b0c4e12fc6138c1b13f2116a25fc0cb0b8e20941f28b39097e2a844fcc0cb06f62a8a1f2c03d0196171c41283e503e63f1c162837901ea27e46138d2f183527e67e38379019612fc2e68aa0897f032c01e84bf15450f9633783e5172e4a9c2e6837b097d209606585eb131e1d4e4f2917f0ea5171e06585eb007a27e45068eeb032e2ce441284c91426306c59d8c2f17fe0f4c0b182170b8d209606585eb007a27e45068eeb167204646218a1b09a635841c0838905822094a614a1b8ca619bc6ff4a0d8cde0f945cb85cd0992542a4fcc0cb0bd619bc4fa81130ea6104c4c849f591323bac4fc8b95063e283a4f2ca0d17f122664f28eda84ef495408c82768fa701d403880a701620a7c12640cb85d2032c568425b8876174444c87d3243a184c8d2825b0342469a2d2c1f51c19032e17480ca891b01d4038824e8197191c0658a711c7e1692065c5eb0196263c16ece4f03e60b7408a8105091a0dfc8b242dd83e60b0c16e864127d90b760f98e4f05860b74320923e87d3380c8da80f506f20fa24b7c1f323290c3626b887c81970ba418685eb12de440406589f50b9a2b124fac6470a361af459e8b4d252525be065896f0caa00f433792a7172e130c8e140cb819619bc6f98df0819717ac1869101061a25bc06586550bd600f4337816d13ea286c33a49f589ae1e6c39e89f50e37324c643871b195127d63cc910513ea4ffa50dc4c3254d25be18680cb181a0e041f38d91098f0cdc005430d85d2286c4b78c7b098e15ec2648a2d16aa191c28d86bd061931ee17484c70bd6032c8b993e294370ba450d84c70cde521c77585ea9437131c33784c907c9131e1748655007a131c4b78a1b0af6310a5cec5b71885286e263896f019619542f5803d22e63c22263c5eb131e3bac2638655007a191c33a8a1b0f35131e2f5917f098d2e6663d91b518fd131e2f580cb173219bc1f28b97098e2e725ccd1731731470e2e68c4281970ba40655195857e45c632082af055a15941bf838700493c4669e8f110712528a879c4c3096e2f32678c4b719e138de2e785cb1661325e4f687b904a10df692a951106f921562ed8e3c819721542f5898f21aa032c32a803d1c6d215642a898e991748b450c49e7992e322a42ac85513ce17aa42ac0cb0caa17ac01e898f10aa43bc71bc6470cea1e6c8798a1b8e7a393c0f98fc7057e0b141bc82af055a03d408a802508c20dfc50d951718f521564c780cb0caa17ac01e8119082621542bd8e3690ab104c2e7896f10aa09da209c4131c9e07cc7298d691a7a0e24a6140cb8bd6032c281898f176704449ea4bb19896445c6a7458f8a06163a065c6550bd600f4337917101962b3433a879b0e7a2ecc5d88ac706ba173c4c882c503e629c25d9c65522e217ac3378bb3132245fe0888d64976719fc01e8f08976303d408882e5176236845d951718cde065c4c8427784ee0b028b2d4c3057d446e2cd8566a21713b43c54f09959a2b1c5388ab306260d720cbcf09032e0e0461d43df849e0f7c12850f38c8e273c7918a70a0a30e04a61503f8b9a29ca7e1c11d02161ed25adcdd317d638aa14ac0ab052a031e063824a96a32b1c3e48ac893f30c6c18b89f89363173c2e58b5a92df173c2e68b50842325bc10889b09efb10e41ff4ca3887a3be261fc5cd190d0c36651830d187d3cf672785610c823cf20a2c143028a007c05a822a983f173460f4b398b9e173459c4f6586360c644f54f3da8165312506c31b061e28324f2c31b06322792791c5cf2a19394e729848d0aca190407544439c9e48b40f185670712110a2c8c26b0b21221e26e888689071964241486183a621825f7c5551e4528ce2818f3086d30da4519402d805a475246ac68317dd06a603581a881db0b5407644bf897e2352434c2ab10d13c969af859a9c47191c9c548a384d6228a209ce4f08251236727848c8aef19742bb4c3b9c46046a510c0490edd108ea49842293e727cc1908313144127ce5a5831513e51b3608f86cc8ff315343fc4b4396862d4c1898c3a96870c641878b429dd3047c7b294409db7283c1908b3697f32fe418a8a0e944f2d4c1908a269d3f0f5c2024e298cd2190471494c29cff190431b864306ee49842ce4e438c8a0dac233931c9c6f43cc62145938aaa164a2bec66f0af9387e0588e1e99d733ac2ce4e29872e16724f3c1192a0a47aa13bc64313ce0ab481d827729850bd682d82f5207132362ed87870f76516c3064c8b991a322a6eac44f20752eae54c831115811fd68e189cd064229ba061c7f501852cb68b2937f16590e362eb838c817b02f45d58313166131166ea8c45177937561878317175535d608c8e1c98c706cc6da48858896145c4424c3386aa300e0d791f29753172c9f9453b836e14ea5d0c5db274d2e3e071815a93f72ea44fd49a781fa2a5a062c0c5134d2b8603d81631ba9) (ReplayFast.packedGroup 6 0x27d607780c723021dd2063c1f3018d03be4fa835501de3afa4fac0ef13f1164631b867716362bbc5568afb007a19549cd40ef81de1e4c4f280ef018d14d63208560818f0afc15686410c6e18f406340ef8a6a07cc2c88379094e00a44fa835906aa09b4763829d020a029c5d88b6706aa3b1c07a80ef007a1fea077ca671a1a4e340778b9093eb07cc2c8900913c916462ae85358b2227d41ac835504da3b1c15e81f3053a02b401e82310ce20e8429a866b13c9221618a888493eb129c01481f313ea299c6918d0d271a2e44223835506422ce476349f58b2245b41aa835904da0a7405683a10ce1164625380290b3e164433784e31f8e0d6439c912316ce1fee4f9950a8b2300a40f985911a92299c68684e317220d6439c912319ca10e41bd807b1ec1164693e8a12828b1034109404fa55e46c41a94029809e32a402780290cde1bec2748591028a27d42b18d5109ea492a0a2c04f005216443fd855b17f219bc37d84e9007a051482d86dd07ae434c2de83652726439a5fcc591005219bc02784e90df60d8c61792168ff700a4337804f0df600f427485910c0342e478083bd21b1031e2b28685259e01142018dc92a261eb405580c68b2300a402789f90cde16c42a6866f09d21bec1b18c2f13c9105e4488590809f013c20b8591858a045472244179122013a131c2c5022a0afc15687931c19013e5fc80290c021fec0f98c0303e61dd45c7803d046207dc0f781490cde0d0415b93cf1e02407486c82f506a2428c39c8591033e3ddc6fc85ef2072439c1318417009d0bd6163914f05b20bd23fdc60103e61dd43fd8c0386b20d54136854525d20a723bacc030eea0d423fdc0290cde18041ac87078b624f3c1b1855d0e0d18061aa81551d8d15ce6c6835480533af401482f7884608be1558b3a8053180478e802906b20d541368ec7053a055462c4029912208bc27193cf0c020d8c0fb81ef1e3a05241a082b7171e00a41a8914f18060b6c16394cf168e3e4458e8c2305e900a65c7836303ee07bc78e814906820adc39c8775058e0bdc2b986af0b2202fc2f78f79203e3c0c01491d48b233c743358591168e0a743fd91268b270aac335859305bd18063008e391cdf0b1401d8e45a99a017a71cc8910c03180471c8793084538e63008bf89c1b446c1bf8e1328d1180630083588b07160c697c36f227a14d25a3c2ab1e660dbc89e4601845e18042d8854d09d21bec1b18c2f08451806117860103e616c42a68b4706aa09b4763829d015a1fec4f2866b0b3a055488e8f32968f07cc2ae85b1279e138c1b187070eeb368c8f947078e7207bc38384071e25180682e92ae845f391475d822f20120bee4fc89e4845f0d047228ebb0cee18dc15f82c122da17bc0a4810506aa0d6439c826d05f608bca2a85b9168e383471c83af1de2180493d45b983de4ff2117c67107ae0e84056822f1c1a38e41dd8dfe85f709b42f782b703e6453c14e82fb28aa1dd40148d2f03de39ea17dce6f0b720bea722cca91122391275dcebb1d7b0d5407682be97f30afc3c9863d06b22fe44f24eb99d723af2504c27b14113aee2d58ec29d733ae41d28eba9d8f03b41604ec383e6284c1aa8ebf8b262792509c35903e615741aa826d053a02a40568ebf14264762760cec1077a0ec48164ec19e3e40c275fc3a103b5203676383a51d9119c6338880c9bff3afc77385bd1db91dd617d85730d5e47543ba8dfe9cfb012402582c49cdf1dd473783bd07923d8a737cf7107863d82722c6ad02b20b1271ccefd1de616f47604d2f9a5e0f241db8f669a5f34bc1d88f709c1b3bd476185bd1e0d37fe7a483b11e8937ce21e8b3c9aeb3a3c89c44b992a612e457f4d2fa19a42ec2de904e9a330d84a238304938b176c8ac49bb938a132c25889ba938b271425c8d1c9a2b02fc2f785b11846439a654d28925060b12061c0c321ce41f430290d8990702e40568e3898f74abc95e82bf1cfa0b120efd42903bd164e199907e8aa719042a98592985f4614434866b01cd309e57283d31611308e2d18b168b87085c2e14c1f8cb24cf260dcf2f0a892ffe10b8b7697f33f1c0f982dd05221a146e493f5259d2ece21b8ce683bf346c28b81de972f1674a7892af1c892d3605c9268967b504c3094b3b857e0b040239124967303d4516ce8b112a3432510ca21097a12ac68c4a21a44e33fa50dcd3f1a4236546854a1382aa4612508c3ab1fc128363b98b6688273f1c236841293f33f1c0f989f594420b124f2c35906aa36d41368e6e879b0dec1e6482587220f323a9c7b52305163e2c791608b4b4cf4641458fa4aa0e0c2828d3d081a010c7069511012602b463a915c883b19443298c9a87cb194c2598c42852b345454440cb81960a54556430d868e183214ac0cb052a17ac01e898f061a0f9416e8899275210721f2c30d01960a5401e85c707ca226420ed50b0b1e032ca3c43e581960a542e3830d131e163c32381f31f8e0b1415f837913ca03d415187a90e221694261841c861b263c1f291010bd50a5633785eb07ca1d4c0b6858f019600f414a830d11322ce4551878f8986542a14ac5eb131e19bc0b6858f03e60b746d882c5057e045414a475381961e3c90688251132286c01e866f0ea51e3e4c78a1b104a163c06585eb007a191c0f982dd1f8e0b1415f837927ea03d408a89e5052a))) (q (ReplayFast.packedGroup 6 0x3dbc82990cf082716f44884283964e104c2d88283058a0b0470982af16e10a0e59384130b620d64090810d1e3a165c3da878b057a10b4141478b8b623c742cb82bf244a445a209c41305823a2c5c1835488270d640148b2708260af43fc4413857e0ab40148413072e384c81d4413857e190408680290cd23a2c63d844d0f161674209826f13e617d25fcc02909da1e2c1cb81f71c2600925f7c6691e5e2e460aa84a497070abc6c14b7b872e3aa25b8d22d222d2d1e87a802896732d341aa4b2780522dc43c9918505562c9c09b8b3a964f19b4155844d1cd2043448280b30ab21fe496f4add858a0b041579116945b19a48f0859c944339f4a6f4a1b833a471c11c46cd8d9a2d241b14a13a2921e2c01093e894234b1401083e68a6b35a40f9853493eb11b49aa400384d6000a396c3650e5a0e7430b89f3817202b414e47338a3e14748b14573984e2c6a1dfd0170762404217ac6dd0e6615cc17a83cb077e0f1476f49a3a4963a3c8a58d74800341f47f6905b21463efc0008f7683d3268c0f483ab077a423a4d1d0871d9a0ec4842499d8d6e186a378c9e10b07073c74683ab0d6a001c2c1817d1f051bbe3788fbb0049169e1de83b120d1160e7cb83ab1f3115ce17a857307820ee477d45739dca0f1c85a44cd877a2842211c0b70ddd05be0b78f1087870f0c21b843d15c50f0e56e8b0e8237046c4a984c912950a86150894e823713342658b10805315cc08d802902224a221ddc793067d046e01489a30236140c1ac835504da0eec0f985a705390eee87f82be823700a44ce811b032e139208dc0290776046c8c08422823700a41e1811b0a120dfc70d8c3a82370f0c0148ee9023639f45c1411b878600a42c185090aba0dfc70d811a8b070f0c0148ee9077615743c9915102850f0e1e180291e1e0eec37d82f4878700a478783bb0df60d8c4d183c30f26461413a82ab03de04242d8858303b50f0e7e389a313c90eee088815a85eb0bd41e183bb077a3c021e1cef7078643624d1c029133a268c2d781970cee501c4ddc6311b51268e0b68028933b04442b947758b5e05b2183d01b24f6177458942838506048418341e99d9e0e94768402980523a2c65481e88b1b39f403b83670d7109ce2c689c3087226720f4c02903d209cc15f84ff0aa718f4342427384e6384c014877503d200a4139821b09fe154c1a989ad0d09154e02784ff0d0a0c141b08027074a0f72139c02903d213fc8c2810d134600a48c2810d055609cc0f484ff1d161a149af86310b0a3fc2139c02904e6012c4dd8e130aa526ee139802903d213fc8c2810d134715741c091170d0a05dc1184273805207a427f9507021a09cc6c7844f1346384c88b49a39b1e18d4227863f0c7613fca8382bd021a04847458fcd06aa074c199913d0a5615022c9c03d18462c72139c273005207a427f9507021a3a2c35089bb0ce116168d791be84e700a40f484db04e613fc74589e50b621a142c98303860a0d841d285850659086e39c835883d300a40f48793057e0b14709842d1f3607a60148e8b134613ac20b836303d2012c34281ef070211bc4fa41e983d2086c0148e8b134613ac9af830283d3268c2ae821b0b5200a474584eb03d204340ed89bb9b8a0e824d1c21b1af200a44d186770c6e18cc160846d0abd268e2d7821b937600a44d1821b0b62485c181ce8b03d204840f78a13060627ca509cb270abd268e4dd821b04e600a433c86370582048433e863319060e840f7855d134526ee01481ef03ee26ec236838113eb46144f949bb843600a41398c83074226ec33849f39c261ae24ddc1f703de320c2ac89a386b21ce42cb86b922060ddca25821284370d6413980290b2e086c3bac04b0aa707bc1c086b8843700a413985970aa6086c2af4597814e02c414e421b8b2e00a40f4812103de0af4086821b03b60f5c8038582843707bc135821b03b5165e0148e8b24e613aa139c02903e609ca150c94b12862544150894884e70afc15692cf0b2e092c13983508b2f0afc16281210c823554a8944b9a0e212e22c6c437087a268a20bd3bb137507a6a828474838f071c0f442f79dc646dc77642f5a17242c41e48ee083fb0064434402985ee105c0fe8e270ae60af4082804703fa0524014834118e20d641aa81550cfa1dd42c682f5279e185ca68842f0a890bd616d82b706c60bd40f792308b1b0b6c16c858d0b2a18e42cb458d8b1a1b722cbc59717de34ba2c6c3d727261634803836e83fb105c75e835903fa15ce8c282c1055e15ca482c6450a9e235a0fec029020a07f4482857307ae401c15e8105008e0d5416d836f168e44b489d49058aba1fee0aa81da8e0f129c482912f1bfd038607082c48c0322447374029805239bc44880288b2333bc69184ab1a1903be7608eb8818f07cc4f2402985ee03bc01480c713ea1c1c51086010f260afc16280f50b2200a44f982c501ea167c1318b672a16348c686844714591c1e1ac8355186609b4199829d015a14ac2a24601818e03bc3ba8707005228844fa80ef0ff6284c01e92170c01284e68a8d488ff746140828029055609d438380ef14420d8c33581ef1a5e1b72383c0ef13ea031c2d887750b3e00a451083630556370c22289f30ff61c1c1a847fba30a03d41918a1b142634345ba87fa9427117444a868b0ba64e343d1920f16f5) (q (ReplayFast.packedGroup 6 0x1b5c46249b99002159248dc27f26191ad667983911a11085635a8215000d244618d830f14492416054817091c717542e98ce6913b46d46604851870240ea400c36b23351ffe89187e1a0d6024a3e1c00918851cb6323851918861a0434586270ca21cb23c0c4c319e11dbe62186510ca6107417989b88e5b11745218cf7192231543ff8cfc882b10ec428428385062d7414184148e4f3abc80283bd1e291bc6047804c8c3b10bc29545e38c3a178a372c6e51d3a053c7ca46e5829a052c75646cd894e1e9420b41218242510a315c38920a118761898319188d180605c92d88bc72d3c1878b5c8b7334342f08d088b33077c91981fa8b2734345ff8c568adb341c682456b8ada15ac8134497815602b42fb43ad892e0eb41e38ef0892f3bf41da90c2891318ac1e48f051dd9105618d89f687530ea49b28489216a0eb485643a9882a0ea485883af215112261dc83a7218110b605b91f288473b5c84f83b12129104e76a9093076242721fbc4e10d590eeea8a824a873351ec193832917f50bee7b28a2685070c8418c8a3484c7411c83382331ebd098627f85428437426482185bd2149085e7f990030c0a3ff20ecd353112905f63f088ef123612a447e41458bba21ea074cb7f17162cfc33088c880ff195c44e4035887635fa014c3e106ed000e3008029000600d403f8e110a060d641aa833306622f1c06a80bb0a3a398a03fc029006a000ca2f918901d201fc63780350f2600a4001918928be03a403f9009230a0d6433682ab03e616ac4f9858505be401c1998331250a28c410940e9806a000c0748c6f02d903a601a879303e6000c01a9185021200a43c980e923f101fe27686cc806b000c03f81f3291a00d4162407f800600a44f290f502d900d63938354800700d40018029004e108a01ac359006a384c14b828f000600a41aa807f09ae125c3c8407f806a0a4c0148003004e01fa09fc943018f1754a85407f9676368c157813e806b031c1ac89e505160d540d783ba804f133c6d640038052000c31e8413004e000c31e82bf028a07cc31e82bf0436187431e82bf0dca0bf410d827d29e60a1c0be80350aba08c40048a6713ee085c512403584fa53cc0be86830c720c142af80350c2a0d8420683d507ee200451d85e304c201fa0a2c027000618f415f81f30436320c13e8361024a0ccc29383d1050e4c6ca7941258d06002c7c28144804f000c31e82bf058200a409281d90436385c318863b004e45245c8842704c50496001863d05820afc023802906b24abc803828308fa2ce496b81248507000c31e82bf06b21ce416080290d0618c431d80271422284c276846d0819098e131861c83b3000c31e80c7057d009e0058339135a4abc01340038052000c8bd847d045e000c5a381d884df3c5c1ac41d9800600a48bd847d05f5013e03881d8800700a402791850f26000c33682ab026e2cec226810d24aa24120ecc077080d03a62cb8358809f0d6402780031c2607646c080e9058a0b0439c8a21080d03a60ec80e90526000c027936f04de3604203855d0e5909be0278e13057e1904510856483b303a41498e13009e00a41cc81d881d3013c00180e904de36041418365073a07cc64142838436101a137c5b11c260afc3208a210abd03a6709804f00520e5c56e804f005209bc33480e884df0afc510911a809f0d64709804f1672098e14981d99b46458a074c2bd2232038c482404f9c26013c2d8800303b203a416041d98506384c02785b100062ec408284ed0db903a61578bb0809f00a4334828304c609bc16082bf008e013c074801f03b228b42cc861506b109be01486691d5219041ac83550c2a2e5a131c0290506000c131826f0582011c0f780e884df000c14182630052190c32082af03ee445c13780290cd210b4a788350885b28241a8426f9d5215749578a2d04de39fa131c0290cd20afc32182af04c6442a074c669057a03a4a1f810509da1b42141c773000700a400182ab0506104e8bd847d16750a0e0148003230a09d41418413084704dc1174413855639a408688e285072c9c0018029082604dc8c285b10505104e001802908263a2c7894413a07a0dbe15587f88007000c014847d1e250ab6211839c850719c44fa86dc80070d64593800305060b14160873925ba0abc15681f313e6447c6c0836e855b4b7439c81f313e60ab42dc911f06df16c41e185931ee24154868841321c10ab62d8867085070d640018b270b620a0c01482ad008e0af421686f1020a0dbc2cb87b509120bd21b7c02903d61c0c251836e8de304944fc802113e60e72216c2bd008e10b408281f30b2e1ed42d884950db910b6276935503b50ab62d882bf1c2619042b18e7d26aa537c0aa86dc80070a0c1ac8b27005219a400182c50582190c15782ad17f210b4754815b092600a2216c2c50582190c0148669055e0ab45fc8739255e15740fb81f30b2e38a42eb857f0f0202a43e1815b094e160c37889cb13a2277c32a8f2080070d6459380290a9a000c02382bd03de07cc2cb86ee80070a0c01482bf000635445bd931c800700a43348359057e0a0c593842d022a000c1cb8e132985000e1ac8029164e0a0c33482bf0c86000c216854d0ede16723c5c5d11be51dbe15f864317de0d52216c2ad09da2d243b789f913b6005c02089f32766477c1f183c321b6) (ReplayFast.packedGroup 6 0xbbc48d8c3f196d246e2e885cb19091f9e32384f30f364fc433a47c5826e2eea3c0cc9d0b9a31f220ec6530ca22f7c20e4753a63229bc5da46558c7e3f0c794425b8f8a096a2e1cb6707e213ca2bed249152d0ffe2b28ddf01bd08062e585d1134107862a585c281a7034c25380c70cde0d64100816d268a15f488d83ff07120e040f080710486526400f89c48afb034c2538359040219bc0b69345018e00f45b38c0f0afa141c59a87e727761b343368d5907120e0408594b529321ed40f28b3a8afb15f494892da84030d6410082910cde0a4c88d8a1d018e07841ac8201052619bc5b5911a84d304ec230420181a609a4100866f023511861c483810ea509a6069820108c2284c4f8835904fe00f432a8b2304d213245874655818e034c100930f026e118450989f1256a1952100c20109fe034c25385468403034c509820101a6284c0638359026e2db448d8add1eb2034c0638359026e33bc13f803d13f21e04134c5db04d127e60698a13018e04dc099864706aa51748ed837506464b8c4fc4b35822653f42cb4b2389922c3232ad25b0caa07ec2f092c688c3132466d435d8b964a42069c46106b2031c337816d06ba2cd4069911b07120e041fe81e100e2090c4e2801f293204ec27549c5964600942b081e50b61078688d829123420a2c12781e10b622e12069c66f08c22cd41ae80d306b11e9e283811d0331165e28393a281a705b42cb83fd0f4e03546fb8097002a04748af80d28f4f471c3d343fd8a0e3e9a1edce630a1a27121aec66f08c205b41ac827f142600f41ae8291223646841bc93f517064b3c03c93f92a16396c3cd86c70e7a0f6c38983fc970736a446a80d914c32984005435d8cde11840b68b6706b209fc509803d166a542c05e87130c9e2a5c18e835c966b1184731850d007a27165b9835488c30d6406389c50a9a2cd41488565143a46845c181e1849e15342b2866b259e4b844c2900708c207825c1cb35138a15342b2835916d70a4450e824f05164fd41154b35807a284c4e2930f16ce2daa4e2c3590cde271414982910516446c2d88a1d16692dce1918de296d70fc4a85407d80fa159259acb85049d27f6026813b0f6a15924e2ca13007a193c33a879b07e2271462140d393fa047406949eb89fe150c2a384cf25d1079615881e4938b191c0a949119c3a245444ec13b024519fe970950f05bd1956323913e8b8f05b42d8446188ca1a121ffcb49026e4f3a100c4c3259506ae9658e5b0f361cf48da846104022442063ca13131e06ac32a80c714260ffc44e85c68357284c4c786550cde0ffc0d585c7942619bc063816d07fe195455489ff155a2a8401e864f16d50ffe32a866f018e05b42e38a13007a140c1ac8355268a36a413f92f71b6a129c4c289ff032606cc33f83ff02b21b9a32ac0c7142600f4337865505ca27ac54b816d196627fc5498a8b150e10ec19589c493d70b940638a13007a2cd40658a9706aa4d1419184a7248227fa44ecb9f21e245cc264939087ff0ffc38993b08cff4a4461845c78b8e27ac61b43ffa5222a5a1fec67f152e3df41888c4c87b715f444e83fd07fe2dcc1e983db1a552dce21b8d3e969748f47bf4b358ed2031a598c5070aca3f0c943489d913a3352591c5510f6a022c967435d96e62e245a5831106b919ce3398bd68f1f2c8c59885d51791031e0638b350f1e2a8a5b5c6751bba3ed23c7cb35142600f44e58aad15422a1418f85cd0f1d2cd65c18a13007a0b9459a89ff152e2ea49484b35818e284c1728a8d13922a2c5c18b35064231c45354b3585ca130c5098a970b9a00f4a854a03896e2b9a4e8c9d106f62daa4f5c5cb0ba2307248dc4c313d5031e5c180c718e2280c0638a13164a2cac48d8aaf150a2a844e585d1063e388a48dc66f22360de4509803d0caa0b9433a8a8b15320f0c3cd87a10ba21b1c35283ff1236184a595d3e51525031e5018a13018e2c9685082e51649031e01e8b2b05ca2cd455080c714d92cae5098a6b142600f459789c90642542a591c5d10ba62c8a58fca7715b21bf44ea4153963e054c81f8a7e82a71bf40a94b2589922aa2501ca1326c6115208bc4ff01ae018c8d0805f09ba045a4ffcaaf05ca2a6208bc11708f127ae4ff831f063a27aa4ffcb25064227fa4f8c4c9165627c418e8a0296570c8418f8b2a97231324a1d4b839426263a132d0d505de43ca040c26501012dae4eb91b513a5080e6fd82031ed12d1e1dd8425015608aa437c6410a9e15444374b3b8b624a241188e42967308140f28e9b164f04cc6944ae18d96186a35dc0990d763d2a56ec4c316bd12462488ac694271e4c5094abf896a338a55bccc300f62dda537d2471ddd290e4a287c9128d29065278c5d061230b2414c37b1e851c7638e8828947f08147e64a3b8032007422b49058136026400989049463134c6b04a2d93c22b9403d8a828bd717aca404a27820a04540124a2194ee1f2453a4a138006032a35cc6b9147e112c520493594de2afc79189cc92571124a2846b98892111c52441eb9426251a075c0eb057e07ac35c425b926a1f1c12d892a942712b44a24a1180f6335a4fccaf513aa2bec56c8ae1156d27de70c8a70922326d477789a891c7238c5b585d117250c564888a35062a311a4fac68b1c05276e2d3834f0e4d203626d91808b4f3b2c2d3880c8daf)))) (q (q (ReplayFast.packedGroup 6 0xc8c1ac89f3223e3dd426883710a520fc4443404d98de199c0269121054245ec725835906aa0cc414e80d5141a2d9c1918a7f21ca1662150c04d224240248c0830706aa0d64198829d01aa2834198829d01aa1ecc2cf8a7f16ce0c8c27284a721ca0a8427987af06f21e1c3dd873f13fa03d468688951c06189c80d8b04941b14245e342a194fe2d9c87282a109e61ebc3c3873f1a1a46d48748a90860f0134890850706b20d54198829d01aa06640ca810b23390136026917b0cce392c1aa832302730fc43878bf50f524414543830710f50136804918119060d54198833301760d643d980d502721394093804d0e5f049c1428e5d042205062ed808482730d541998c832302134409c83a106b21ecc397832307e20b640a08e91004245841f19007141a221e2cc864b152a2a4454788872195013609d848b0aae01343da4bd7829e3a825e9d1c71d22064a5e6c64b1109166654387a924ba44142cc4bc18c92192c5e68a9717a22f5c2bb8bd294ff19245e0456d986e15b467a87228e1f1c3c2e985cb14fd2f063258bc09a830dfc1c394b49a1b2bc456b80ff15d932fe333838908c60e04a744cb9895e2bca623ccaf194228d464a8c471b421cec78c8caa96ef34346918cb9197e35025aecb5d17162dfc65f8b769aa32c4456a8af3197e2bfa6a4c81d16222b54543841715fe3f045614d3f8bde34fa5efc66b17bd34fe05f90829a2b254c58889e1157e2bfa683cf75285534161aa82970d6d33c679b9374927324e453582ed14e133be3a3949c99db4484673c35506b239c419893be956b2ba44e98ae7110a2ad2672cac512860bb45454ce392922b2c1768a9099b732cc5464cc382aa19e265fcd950692367a3b8c3170ee1315662a8ace99672b1c1768944990b32145474c9da5665272642c94705da2b22543c6570cb22be214ac295061e0c5c5434c7d8a420f4263dd12101222f1a62cc5130cb24ad492e4c55929a0bb454a4c4daa06258405a8140988b4f2462282ed0962251a622c4cb128130fe4a58a9305da2b32292c52503bb0774a718bde83bb0b7c0ee8e90986f195c32c8cec986752f4031448b89161d3a5dfc30f06222efa4d9c9b31a0606dc5234c319a5a3ef2617c14f02963a920a6d0151f423ad40a68272983b18f41b84c0f8a4234b4453841709d6435a601d46f02812ffe0fd807f03bd2fee31c90072292498497a4bc9a856150c4f58bc89223133c9a28910861b1e1c3dd830c91930d3c93c43858bba1c8a08ec8c929320e1408e847897f312ac9e84a259b8e2eb418f8a24969f2d3c599831317592d3e18e8311169d2fc622391568c1750043054bef9ada285a2bbc57719451dc632b85dd09021dc443d4bb38bba22e22ddc51320ca4a82186c5dd061915de2dd8576944310dc6a9496b897a111c2899186861b0c3491949018176493c39548a7a1d62ecc6a148118a0a1012259c4b3114e2404442881087b700241ed496994d60bc449c496592d225ac90e8964938f288453a80fd138d1f0e32787c297bf038ca814bc9a46a1caa501c4c314052e9653b8a7b2396271a5cfc2ef153243ec535488797e22a5a01cc4ff022600e44434b9982660cea5cbc57d098629ba5c8c66b296a464416f4b8993da10323d3c08b0f4d2e1600c80af02812e0ea69829e96f302ec9ad945296db380c3e48af496d725441788a98968f02d405b85f8966b02442848d67166a0652081c509237a065408191d696770e6c2158e62966b03948954b23a256103256ed2611c550236087808c835b06b47314a9da5da2a5a537ce5b0f3244143278d8b243e1c4a2bad0950aea40aa29dc43d0a752926274887c9427144c524404180820f7a24ec517093927e656282f3128527c61f28bb48b43273c17989288a5f1eec3c3852f0b41273654582e51541271603d83d31ed51f9e0d787e68aab16ac79241e58aaa07924c9c1f31e79246e0f98e52888707cc22148c9889e3c9a050d149001610ac8f886830366028242ac3831d0d1fbe6d39314895f12bc81740c5852603123f3d07f29111e3e5d38ae48ed319644644673863e0c444e645a5854a0a9c54e449d8896170220ecafb28c22bba1a6c9eb013103fe2ee8e3c818f284c06980ff261e2e9c3378bbb018e00f4327870b123604dc5da84b71cb61e843528855188a310a132ca1301a6031c07f930f16ce19bc5dd803d04ca12dc09b8bb484cb16dca8540ff8cde16944c980ff0b4a19bc0b6911a81ff034c50980ff138a03fc06980c7142604dc13240ff81a6284c3378bbb0cde034c20e85a501fe05b4509891b06f200f4a858e5b0f361274363873d04fe0d343398251173201e47be449d8f361e8439e86a50ce61834309856d236a2de220ec5a50cde140c0b6878f0b623f4207fca1301a6031c01e849d01fe27c413240ff8b6e1fbc1bc80ff026e107224ec7690b49107620e8c4281ff03fc24e87e69327141c0b685b11abd1c6e0458cbe8ce719cc177871a8407080c6ef478f821e43122d2c0d3142619bc2d28bba893b19bc24e878f0ba2264a47cd0ef05de2e422d2c0c7026e034c509803d13f61692402c8051059169647c841d1886107433786750f421c2c2f485cd174a169247cc4b717691fbe8ee87ee91bb194c32888f88f030fd446e404180822d1a2d2c5cd0b4a1e024f8c137138b130c07f491b9966) (q (ReplayFast.packedGroup 6 0x13403e85010e861704395834d084e04cc8b145c19afa08da20dd4630e850d36280942b06a20cc44804237828a0d345a788e3046d0d36026850103c3341c2be835880fb013403e891103c20d340a28d7d024e2f645418099000d0d364c48742800f087c00341e1809a01f44888127028a2f6468f8b4f03c2244409385010b6247d4a76421f93c201ec572407d828a01345a7807d17b2049c08b8a4906b20a5c10f86fb09d2018c7cf814f1d45045e9c6895315fe32e44f0407d809a13fc20d85c1052e045c308834d0d0a4a9431c863d050e09f42f3807c8c230e0c8918739270a45822e0c4ff06a227ac4ce8542883705145a7938d0b62215411bca9b162e2c74572864b046d05160268c6f19da17040268e67101a46042538c6f0e5238cc1ac8f7513e6447c1aa832307422d9c5fa83f10a5618340a2841a8c1b2bf458a927b21962c1a20dcab5125622520a2c41b150e05122e0c04d18de17041ac45e7946e31322e0c5011c6616667ba857d93e614ac2a144c5899e30342268e55233209a2124c4cf0391078647181e114c629a451e82378b46177412441e191c608dc0038905017e17bc0f0857d1f1908de55b8237089228445c3423791c6131403d8237134913164b18237898a08da0f0c0bf271a34dc6998b8703c2319a2bec1631316315c28c84c513e9087e10f89628aef168c07f413f85e20c7409f43e595ee2aec580888513b103de1f28afd01ee2be2297ca6f0af9087e4d2812717b2026410f89368993152c2e044bf89ce47140938bd91b4226cc7cf441d8bc2173c39140f78c8e542c279852e809b03dc02682b9026e15dc07b804d161e00240dc85991616107433a87a10bd22bdc99e8b0c883b12dc57b42b995260bc44a540bd95a60bbc54c404d817a03dc32380090992396c3cd82b9009a05b41f884f3026e099a15cc0f70012132472d879b0c8e439438784f282a71cf44e385e70b9e0ae205ec04d02a6138c05e816d037203dc26480090c8e193c33a879b07e213cc3cc9105083a079c25f85e78e7a191c4e389350b9e0a9c5778afb0576277220ec5210c9e19d43cc91050f361cf420e84bf952e4f1c2e792031d2d10764e390010b9e409415cc2b90839054e07b8009099202f432786750f3601340b6864707e2310c0a980f7017a01340b6864f099200241f88c430a0a0e0c2c78267097e467c408840d18ea02b49c2426792d2173c2be40bd81ee00242bb82670992193c33a87a3017a179c62142678aee03dc13380090992193c33a87a10d4a2e7c5698b6b0f461a6c0ef93af15c6077c004864f0cea1e6488283fd0fc614141c1918b0646103439c835084cf15dc07b800916d601342d884c90c9e19d43d1869b0f321d1c29081df275e438c13391b909c5179e2f38b75148a2df22f3c5cf1a162914690426799c2332ca4e8cd481ef03dc0268b10837319ac9af85a9261e2d8c0259476833f19649a694272679060e5ec81271861046e25885d5086e2d9207bc04d153615dc0268b1d15062c240b689e101ee2eec56a81830376144418e864b25ce31b43b18ae50e7a046c57980fd1c05046e1c18d3526be2bfc2f38b1681ef05b44f08b090a220b1c1a080f702920be4384811b030712c40c1411b9612046c0c1c13715fd046e18e88470c96046c2e78b1a8237112c32c8511260a49743919111033e06e41338a3881ef046c4a9918f036e03dc3b186c503062b0a244c48925f1179ea4e8697110d15de2bb804d16222a4c53d82f10ba60c744a585b7026e2bda2dbc009096e542a2ccc6530ca2345a2bbc5fb0e1e15dc8728e228b0f26dc8aa4577809a2a6c541831d0ba6192c21e843f15fe04dc325843d02361c842888b08887f12c45b244338b4615da1f9c43d07e632842c38caa87e710f44648d7e861b396c3d086a5061a4a52150c43d05410c362ee832324221842026c04d061a31bc587430d809a0fcc2cc8c6f0e5205248bd816b95fa2bc454c884110862c5406dc4bd0a2629144b58f810f821d24364843f0866285c950873d0eca179c6d0853901fa05aa026c3f30292013433782c7061a1ca42cc936b14f6174c06d8b0a88832a4c3b88b0a861b0fcc8bd8599087a013439485b70882174c18645b7897a12c457344418b6e1102186c30d14ed16de21e85b717ea120493c87210d4a0d3c0fd85a30c2511066008986861b29f412cc5131659036e2ee86570b462d643248bb30e4621ec24084f308821a94186860d1182230c17c825901b61c225accbd1191e1dc63258770967b13d4a2a855e965b14dc6cd927093fb373c5d987211afe144c1a78c9a930f10f44fe85a3165a261a4fec9b1165a50bc75349b19766261e0fd872091af17744c348878f821b243b285ba8cab29143e045999b960fce026866707e611f49608c3f17ea24e46378bdd0b6e16642d18c548b3310f42e98bb318a90fce0268c6f0b6e30fc6228bdd087a24e433386770b3e0fcc2898c8487e7174c59e87210502192c54443e38aae1952183c9b116b2174c65b42a18b462eca09ccd47097a32ca026c72918de013415090090aba28dc8cf91810cce392c8bd8355064646bc198815706b227cc14e80d507e60f8c80381390322115c46b42a1809a40248c09283233e15642ae835906aa16147ba89f306620e7405d80d507e60f8c5b390070542122c27242a186aa) (ReplayFast.packedGroup 6 0x60c00481aa85ef4604100800916d644dc21e830c810b001c042813706620bdc2a6844d04420d32198c2f708fa0754030854d089a53ac44e8d63027600941b081ed018e229a17bc47d05b716c40f1922d0e6e07560fa83892235053617b83b1077a42aa042c14d000e07542a6808506ea0bbc16d833108e10dd61be854d247a4e241ba910308ce07b41edcc9702b50dd62a6923d070252d4335847329d6294c0f6820506b2325c8034085800e07542a6923d0cd614840428375003e07b4158951105de031c64b846323c634b41e84375810a05340ea80070a420b6c1ba846d08d605640838a530de60f6c1ac827f0816106e1e88684881734b49e381df0c8e19cc1e18ba91afd0f6e2a682b900530e54014437585b6153491e94fb069b34f4198c68315790ae61aa835906664d6a0eac085000e05340ea82b881ef34b49e381df0c8e19cc5d480f707c90bbe2a881ed0ac90b6e31f923d22050ae61be85210b6248b459e85ef07ce10c41ac813326b507560428521029a129c2d891b9167a075469693c703be002432786731752310a0eac5ef0b62075400480bf114e437a0ead0dd2192055c782414d810a001c2908141029a19ac27584171d0237f487181d50fc6031c60741d58a9a48f42ae81ed03aa088479a414d810a05040a685210b62105c6c290e30012303a100c2b91621053604284ea828326dc69640858cce1ca4725814106b21ecc2f7814d07aa499c042414d86b246043338e4b20121ecc13f8141143e14842cf87730d0a11ac0a693c703be192c5d483e4829b05346178273138639dc1008d7e82831ca41ac85ef0cce392c3d9852105b60f441ea814103bd0b6e39491810cce392c80483590f660b6c13f84a70b3e1dcc57e9001175237ca16dc3550646148425382670ee61a1423585130ed20534617827284cf17bc29083d107aa077c28781fb0bb21a1a132c5cb22ad08de6b891751c05087e5df92b7175906e622383910cb245a43de86c9090d04fe1c18b30809b144c01cc43d1659001e01c8137000e19bc09f816d009901f61c88828809b01f4003804d13c653245d385d50b6e2ed2026c07d000e04fc0dc8859176a12dc02680390012396c3a193630f3214349899318827f01f40038009027d078656582ef152104fe5da84b7299202f42e98653173903fe27f84dd1432440c1c0847080fb00e409b8039000e013403e80ff26c6280c0038265009a19bc01c816d26c6079c1f880091cb6542c3cd87050e7a2d7c597928f01fa274207fc04d00fa06e4003866f02da106c3a187e1002e0e1c89a87b080fb01346838ce7009a00e4003936314061c3c00383f10f8500e60038e25000e013401c9345094e0f6a01cc00700fa03fc1f889690012078401c864f188604fc2ea8a8a83c30fc4004866f037244dc25c864f12d2396c621813f0f321dac6778a9081ff001c02683f10c9e002433780ff0072099c62140ff949214044f58611179101f6003896916d6174c327800907e2310c8388039800e013426180272595001e003804d007238cc3e2403980fa001c02680ff1cce05b49b98a8315fe2c742e981e100721e3c68f8af30a321a2c9fd41e1800e013407f8e6715fe01f40f08af3095605b468f8a83163a174c9b98b09088e145c9a5911106f221b20f0c50302260e0c7c540ff800e01345dd89390cce19e433b880d18de129c2cf85ab19b62f7462a80ff190a070e28b8ce281ff177493887bd0f7e1b24352910d0f0a2b2204ccc270e1501f6003804d00fa04dc04c81b90132001c026807d1cce278454189e3053637b458e80ff0f1e01ec2e9854d08723d5c71a8e51265e4e3a07fc007009a01f47338a83163a174c6f6829b15fe278c28080ff17123a7c2d340ff86f20e0c5fc8af281330134003807d026e001c026807d1cce2bfc54189e301324d8c3c78af30baa03fa0a2cbe70d9614aa07fc44706f612ac703409995fe30f44f08a8313c621f43a184a709ba143468f8af3088e1c2c2e7841d22ae2fca03ec9e3177624e43338677101a31bc2cf85ab19b62f742e989ef0f0e1eec62a927101fe14343a18ce4800f0134003835906aa44841988e6300fa14749bd8e7080fb013400381451cc60d64890816d13e614aa003c007026e0134003807d0a9a05140dc936301320d640e181e10d06446c1aa919f146e1d7c3a741e1809a01f40dc81e0838706e4683854d0cd645442be868306aa0b544004117953627848ab8af281330134003807d037205141ac809922361ce48914099837227cc280854d06fe0e1c1cd866b17220b643428e090b39001e04c807d028a01340138bd9024e001c987935f233e012c1c58501022d001e0268099004e049c0a28bd915060d640e18f59000d070e4f98501022e446c8cf873918ea102a08bcf4129d9026603e81b9009a05145a7811709fe16641ac407d80fa04dc026807d069a4d8c04c8c6119020e7c4d587fa813308dc026807d0b820d641a6828f26c6179c0998099028a087c8ed82db2432017c8d080170ace0e7c30a837503850b6e9b1813306aa1a0c8b1815b0a7a0b6c16a841906ea10c42eb86151ab61d3c2a4849d95fe2b94584849d1635179e430820a843f150c6db854706b24d8c04c9163084e10bc0ab91db051e087c6d894aa843f25840e1ca8313c22c5c58d821f184e22a40e1434d846e))) (q (ReplayFast.packedGroup 6 0x4e62af854f07fd030e42c8b16810700a409b8007001e00a409c8083279e138c05e85b1167a08ac36e91410752468424b80c2817b02f458e422b81560ea48d086dc842b08540e783a5026729440998fce82f71334755413394a2382c7c440df8786033406f834f0692418206fcff5068e3ff2066cacf158e209456440838cce19e400789fb005208ac0038139019a04bc0ab825b00f209ac04181f5048e4bfca7d87b5015a534c2af83a11d36167c0bd837717820f3c5d484810bca037c68884411599037e4ed8ac48107001c0078029019a08ac12d826b025e04cc33385650c821ed406f867f01064b4436d426b9bf6082c055826b0db5096e452802902aa055c0038139019a142c3f482a304b6106a151cda50d0908ae0668667000e00a409c8c61045619ec132c55d07b508ae014800f13f6129c0038139019a1fa453f85ef28aa0de43068ba9156a24ac70340cda3020334804417b93b62b4a066c00f0052001c09c822b247e53ec0c181571902129c3f480cd050a53cc1e8828702f6096e1ba8a4a819b199c4528c810aca096c575826505460b5415d8247019a05342c18a4a85772bac32485ef03ce0f9415d42658bde48fc0108c810aca34bc7428645088a101c0a68247278e077c525846722ad096e4528133190215942cf825b05aa099412380cd0b060dd40a64265854632040f382650577077c7fc8c9f14522ef415d8c9284cb17bc4fd826513ce1ae47fc81bb278e085c7c9849084cb17bc132425ba47e00844fd8c810b3e199c6978645088a0d6c16f832325a20cec13d860d04b607ec0a6425b9782177432b825b061a21ec7c785cb14990d6e2cf94e328e6412c132860c829b0534859426586b60c340fd8ff919622ee41328c90861b2f04186825a86b728a41ba8ff8861b0c342e589a70bf90c364d88db322ae0e4a12dc5dd24ca15b45968607210108ae0c1854f0ab204bc0ab81550de200920c1c37f070e53ea09ccdcb0b62075491694fa805300a40078729177500a60078c3f0052025609c8bdd087a3154596851119c5021661f8139087a09646424029801e31545ee8c3f087a2eec23e8c85188a0962007c00718e2001c0428029012a003c09b8085024e060c2a687290052003c0038b4909da019488d81f525061cdc1b18453072e39541bb8427027a1d3ca7f406589da2d2433680071e824544032836303ea15743d6802505ae25b20d5c0bf16d6177489b4183805202140038095001e04dc0078007005202140c181ab00c20d543978f128357049c0fa840b0ace07448c0859f07be0c8c249816503560f0c393814b17ad06ae139894d12a22ea403f41839e82060c00b81ab0b6213b417a41aba0121574239835483070e2c0fa8045259d03f62a787368053003c042800701fa1ca409b80070a9a48fc3368127169213b4100806106c6527c01481ed0562081436091e905be126c24c93670646175c8a18e8917b100a62a6949f0dde00943218d41072e00a48b5813d0a4d03f609b80fd0b62312c09d833081fb46040478061006e15440f682b105de03f41288857267e1cbc24540fd8802100c342872f001500de047813d027600943da837f006e124c635403787c22de49518dc0801f0214003800f006e02569fa82ee806f003c00380950e52153404293cf09c600dc06e8c8101fa446c0c189ed24320154055822b0499060e04a80850e52138c2a6800f279e00dc06e8c8102b503f6335836506ce01942ae8f9105b20b5c005836a81bb03740978a2e81bb001ca7d81f500cb031c4538fb700ca408a01bc4e3279e0d040938201061a00249658b6b1cb61e843d186a50d3600dc1788a45151d00de139896504b603f47db400f812a15343358729010a001c9e784e3030604bc00781ed05620bbc64b83631371003e00380950a9a02143948183025e28bc91f8569004a0d6c625837f0b3e15540d588a5001e0904a878352801f148427193cf006e003c9e381df0ce64004a8585cb1619003e0078fbc806f14846968c31001f3fac85b9059206e00dc06e800e8357021404a81830e52138c003854d025e28bc91f802506fe312c2aa803102b5060e39484e3279e1534003923f0cd601841b18183296a28fc23141838402312c2cf8521028206ac0c18eff077a161a231c72909c64f3c2a68007247e01841b1896687ff159c17bc1f529f5045e5728b1d0ba2045a0e8c2ef07fd025617b808503a2153c64080950b62158444894a8812b02140e88023000e4024231846d06aa11cc2ae889106aa005c25c94b1074202b42858095217e1a1225cc50b1a321a12239c0170046543c1dd446d8b0a377a231c00703a2153c1bf84630ac90f961f284678b9617f452d8a9701fa33fa231c3590572091c1f0840686eb144450941d185ee021400381d108c60dd4205c5b103c607d4205911a88c716c4218c12f0663078c01281f51a9d07461cf82f702920214003866f06620dd400a81f506aa10c46ef8341058e4b3ca8789ed07860be438486e9209207440774431802a07d4205c04507bd0dd61c583748663001c0478331025e04aa047c01503ea023c9674331800e52d4198837585de53ea198c5212012157464b8331069b0a141e88cad059d0cc680485570aba199ca6a89b885ef021427286f523020bdc186c20115fe12fc39e87631a2906ae8e284e70a42) (q (ReplayFast.packedGroup 6 0x46748c08557283e0d54341848a8073142463d40298072153400380cd0abe0de47e581f503c600a4043822b262a0214007904d0f1e037c5a58a2103c1037e2a6855f0cd62d8c271922d232103360148087262a02140078007019a037c3c7810f03c2138c4ca410f85de141c089845a81bf001c01c80870b5203340149315017a10f4151822b001e4e5c1e78b6901b903360148087262a00e42d480bd087a0a8c0428149000e003c0bc822d06f2157464b80cd0f1e17441b080df1ce63bdc6e882951cad037e1b884e2819b15742a680910fc60dfc1c388d529d604bc22b40878e5200e60428029000e003c01c81e3013e021c0c180c304562cf41c8816d262a1e3c21b80bd0b46430204fc1e30271021e8048039801e171c333867918de0334191859f010a00a400784a709be037c04f827f04da450414f80ad0a46021c1d08039161a05340ef81fb0b9610e45ff409f801e021406f80cd025e027c4f681590321027e0428007001e04bc08e814102ae091416a800705de0214007802918de199ca7182c7021e1a0c20c85a713b603bc7e483c315662b4404f904882af0bbca87824c828302444d69114823b15943da81570e35037e003800f010a137c63780cd0052157406f826d1705037e786824b27ea543a066c00f0b8e02140148007001e199c0668679257231bc333859f0292129c06f82df196a2f040a4829502820f0c0b58ba913f9037e0e882ef0cde05e4163820b209600c405a80b90a560e842d3814d13b61c9c7e481a103821b8c36182f8819b31bc33380850052001c00783790aba080c16f8d41230231bc1018e9b26a2167c0a484a7028204740b5843d01be033413f8349007104760a48bf5052a05040b58fe3023a177456f414195d62b345858abb15ee06e4587411d97ea05ac7f18ad717de2b62042c0291776199c9608029187e2eec6378bdd0cce321462a80850cf6129c28994030f821a6c90e8ce510aa1392042c02918aa2eec6378bdd0cce3214003800f072202141f1923d00c20474a2a855d07020cb410194b51f99047617786670a0e116c60e81dc821f05547d1410185de543c12540298052001c007819f0cd6153408e84e3279e0504080810f1f96157c6ad81f507162d8c1b28031224e0d8c16b8588821f003c014816d021e0d643dc80550b35043e0078029000e067c08e84e3279e0504080866b29520d8c097810f06aa0b543d682ef1a5e076a080c16d012204bc046810100be035c12d41018a12024408083630402096e8f78350840302341458add11b62d6a0a0c029023a138c0cf800f000e08040a08fcb23ea07d417a4141800e003c014811d04024f3c2cf816d06aa05045b98c0e84034f3c271808f00c2530208ec00f07fa003c014800702da080420b84eb0282148408e8c0f21ae10f45b5411d8a0e544408e419f801e00a4003816d0b62078c0cf84e304b60d6409c87b902da16c40a8840b05e9054662581510661096e9e784e302da102c2d891f506c6445417a419f82da16c40f1840b245a5264012812f09d500a6003800f0e5231bc80491810b3e129c8908029279a0d641aa808304fe0c8c03ec039033e192412d8cdd03be34ec68d865700f9096e0fd85d104b610e403f425b9a2e2fb46348d2706224b8a0fdccd9198e333c64e9232833f33f467a8cbd1a0217442c54039833e18b401c81df1a2645dc6654039807207ec28885dd0cae10f43078cc480731e2c01c8cc8833f499461b900b086e10f46604029a30213941b887a700c217bc01483d503be17740fd408381222832014cc7d06e1003e007802918de2eec09b800f005231bc11593150546020c0f0819f0cd64d7c2d4854d06f2144c32c8bef071a3d0a0cfc02918de020c00782a30456030c0f08447262a25ac52287490d921e8c3e0873d0eca46342dd887908b9020e007802918de2eec0038083261e4d7c0f681f504b5020e007802918de030c98a80070106007c0f6951123ce067a115cbb515fd020e003800f005231bc5dd9315010648b48dc82f701862eec0cf812f23cd020e007802918de030c2cf8082833f031c57f8513033e1c2a041c2a30e161fbc2f0819f168a2bfa014c029000e003c04187c50cda0ac40f181ed0b56080c9db82df044604f419d4083800e00a415881ed003e003c041866b040a0794a8182df04462e62041c029000e078c2d886670cf2001c01481e30b620bbc2a88015001e020c9fa8dcb197e30fc03082671909020e003802903c60bbc15881ed0aa2007c00a9511025616c433384e5192e1fa41a689b8805300a409b808283c34c6457940dd83c22c22041c22b010619ac18693ab001e0a8c98a854d00520d9c3c780dd002e09ac2cf8fcb0abe2d8c01882f484d702f42e8843d06b609ac1bd922886cf003c041866b061a4eac1158029000e0d9c1bacc4b08610d9e98a80bd087a347c2cf870b0b96176c45c928117422ed21adc75315fe354c579430d8456020c39484e2857717d4936422b810619ac014800f000e372c98a80bd087a08ac1be878f0ba20a8c73a8e731bfa27ec4f883f285474c5447c84b115fd08ae00380830a9a00a491e825b0abe167c253800f1b964c5405e843d04561e3c2e8826b25021fbc8aa426b817a10f47118aff16ca192c54d425b870253ea115cdcb001e4c548dd87ef0e1614dc2e585db0c15) (ReplayFast.packedGroup 6 0x164c55b8f50810751ac041408f9a12340c6798a4729ae195c5a04085874237a4570408395ca2bcc57f8a83088e45e2032c52102ce4e84566406183e61e4a020c0070052199c02082ab19861492020c66705563e1c8c281dd03de1e4a01cc793000d00a68c28006801f000c003c029026e003c0148e670072001c030816d017a08ac32c80410106078425580650f1e4fec2e8837b0e821a2c2f287a328424a5c04c4065812202340a88dd311aa0212020c039001e00a4733800700c205b406185b10082027c0f0837900c901860148137001e00a4733803900c2001c115808f261e16a40f681f5091e03fc3c781e127f61cec385875125d60372047c00f0052399c01c822b00c202f404181e1088e12ac04780950f1e27ec129409580520dd4003408f8072003c0148e67017a0184115808303c212ac22389fb04a61e3c280808f1712037433591090c7a0c0c807408f801e00a473380390456020c0f084ab06f21c2c06e85cb269502162a6855d06fe3504a758b3929f5020e0078029007215343358007247a03fc0f682b1040a079459382de80c300a409b800f0052399c01c80c3000e08ac1c8865d00c2078425584470106167c004809f13c22a6c1bc877b27ad020e00780291cce00e4115806103c212ac061865d0722020c042878f06f61aa47a140858cba078425587430a1a44343a685e9267a1c2a041c4ab0a021e3c06e837b1aad0196255803680c3003c9b18028808316c40ea81e3191500e6003800f06aa0ccc1ac80391ce236a404189ed048e261416c90068073001c007802906aa04dc01c866b0a9a01042af82d916c50106003800f00520d5419991db007201042a6866b06460d6414882b918e24d8c09b8e670b3e0184177859b03ea0154123812f05b20b5401283950b3a175c60d84a702aa3a242c18a4f201e2962030c55d27ea28741ef40418572103c1ac829118e20d040a4852d0a02023c342805f0a8636f41438173084e02840e594631436071419689e90dbe014c7a382fc80730d64148835518e24d8c73385b11146102c04f81e3239a017c2b082470306356c6bd90bf0e9d00a60078007005200e47198bbb00823f2c032800f007238cc003802900823f2c0fa8bbb18e247d40f1854d00c21cdc229839712da09c41038085106a3952042c1271c662eec0438095050a00245ec40619f9607d444e8e1c8083001c01c800f1c662eec01485a900820d641aa8da905161ecc16c8bfa808300a400780391c6616a42cf8bbb000e15340208061010a0bbc2cd81f525061cdc2298397012a395428e82b8812b049c7198bbb094e021c14282110a5e2f62043c48b06a9021668f859f17760de42ae80c7163a2b945ec8a250ba21464279868b15e6117c3138449191a34da030c12717761404047868500c20a141088bd9172e4b2a020c249181a387448a855d0246007c020406586b244847fb4039801e00e480480290cd6001c2a6855f16c63f2c0fa8bbb23ea019437d84e9010a0d8c3d682d306a901962a6855f1b2208ec9c48c40807300a400785ab177600e401485ab1776001c00785a90a9a19ac03286fb09d2021404382ef0b3607d49418363012a0acc1aa802505720e5460d859c812b41745dd40878aba031ca7b8116810b140404792070d0901962d4866b09fe36440ea863b00ca02141dd855d228e11da042c63d25c219fc00f950280cb451c2c74029801e001c0148e331776244403281e323ea31c4205813d027603f4012919d08a60214281941e810b24441aa872f0e9d019671980648053001c007802923ea2cf48048bbb18e2102c042808709d2268c8fa90090df613a41b18fd11ab62eec2ad8abc810f36440d585ef07a902168048bbb18e2140442a86850df613a40d585ef1d0500a600380291776019663885b08053003c63780291b5217bc01c8c8518aa2f741c885dd1bcd00e6281912117a500a60148c85001e203466d844718aa31bc5ee86670cf2129c2ee8c8503861a3a01bc447072219743bd906c8053003c406866718de001c01482ef08da0d54199803700721564941872f140900e6177856507be040432095130026540a01bcc6f101a1404342808f23561cba014c80d0cce31bc7a0802927ea4544236835505aa540a014c80d0a021a143978354801f00a409b80070072078c01b8bbb18e200a4336800f23ea02142a6855f010e0f0c1b0949f08c2242403240878a9a157c11d8b34810b00e400391f503c600dc5dd8c710052102c16d84ed0276009462582f48073001c01b8029001e05b42d8854d00720bbc2cd81f52506374c1e1808506c213b4a4f8025072e076a042c007001e00a401b816d0072166c0fa8dd325060bbc2d8854d0a0e116c0858025072e31ac68c86ef0cda0b5c2ce8429042500e601b800f02da16c42a680290aba3d0401c80c7114e0d84a4f846122564fd403240398a121f8c2768b49296500de014866d0cee00a48bd85ab005211f46378037012a30fa01bc007007216ac0078029010a1564014800705de11b409d800f010a07d4012845308fa375c0af9121233a31bc8c0803702f20f0c1b0874f06820b1c1a98493048203bc0f49049010e02940bd40879f62304c7ef408585de15941ef808b01f900e6007802908fa001c01c8c3f19b62cd4672940519c500e6014800f08fa001c890803922a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1534335801d0032013c1cd880105ae1672030c87f11fa20640308bf111dd014e003817700e249542cb802b00a6191c41886531c7612cc6218b451446176c5034053916221fc47e8819179a243a020c009026e001c008801b0082388463781f900ce38c40294067800e004400d8e2103f2019c637816d02fa1fc40bb884b11ba19d4a85879b02a60cd2033cc6f000e4954029c0c710950106003800902ee014c7338e1126c6010402b806700fb4424015406791ba05dc50186750f36347c279405794460d745034053800e002402980570022029c059801d0746016a030d467124d016e2d8805f1785015e05980af0a5202c42f9801d0746029c735817700e249542cb88d901ee16c46dd4053800e00240bb807700e240248c08dcb094e00a4481848d06aa09fc2ae8323080e01f2020c019002204ac05980b10bf201c4039887f11de02fc3d588188013001c00e804100c201c4008801b0012393c14c805300ae387c1558b850ff2153424a882d00b6140c6694061800e0024020805305562e143fc81fc80b72d248ff40578e52014e1558007016602c405780a7003239ac70f870c8083002400387d10cce4b0400480070fa231bc05980b1015e029c0388067003a00640088075003601cc2f98e6b18aa0a7c5ee80411c6630fc381843d00a6176441f4053a18640d482b8fe920f23dcc80c8053071e09740ce82332429010600480070fa2029c05980af016239ac19d8c028013001c00487290006003a004c003000e003c004800700e2006c6379009230238cc01492cf0ab2021a015c3f50f0217344914029814e02cc05885f3002201d400d81f9053a20fc41e884510724f7c2f0843d20ad003e41087cd05e2212a004cb85000f001c007802b005218e4030800300124d7c2d488cd00ad0026003800f00521a0c33682ab0c720b0401581370f2607bc02d808f000608bc61d8397027a002467582de8013001c155800f0cda00a43c982c1008e00ac09b80410d0607bc02d808f00064b04030829b060237b40048231045e042461d8397027a467411c9209065a014c48e82fd04aa01b416382070b020cec1ea823508420d1c0d19301065d023e42884cf0241016e003800f005600a433682ab05821e4c02381372582010402d8b49263d016e003800f005600a433682ab05821e4c023813703de000c960806100821a0ca2f810d10a21b34379857b26be0a1c14d83011bda0d3c183950a8057003c09b800700c2003c8c28029055619b448e80030f26011c020802b18de07bc341813b02da21a44288121099e2074143402b853600aa020c05b006246a416f402b8bde0bf418083d500560d3c143402ba4c62d5a014c007001e1e4c13a81ef01fa1a52007c0070056003c014806126be16a402092cd00af3e143cf861e808300ac00382ab00524d7c6e18369058100a6014800f000e018414d802b0cd6015c8c480412582023c33582ab05be3784a6993851359023e3c98119053600c41808ded02aa280c1b140418056001c15580570052003c6e1808f144e04640208c4b1ab5023e2a682ab03de2ce2020c59f001e001c015866b0052015c082811905564b0408a918901ea01842a68a271a5e0dac1b9808f05be167419185d70082280c7444041850651ac9c68040811f1e4c2cf8119231203d4030829b040e16041f780310af605545cc808f0c9e280c8ff83071885023e2bd829b1bda4e3404787070b21023e8ff81d91929015e01580070052003c030829b25121ca402b808f04620c040048dec811f00ac335854d000e0aac0148bdf040a015c3c98047011e4a246e180e71a5e0da44d14057811e001c01582ab00522f7c10287292512003c030829b013218ec341836300ae1bec2c684708133001c155802b00522f7c2cf808f040a1ca40078dc3088a37543f386fb01ea018414d91ff060e0264327950b0d4e2d0a04cc5e30081023e007800700560aac0148bdf040a1ca494480610536129c274945f2076214410c86a10602167c6f6864f013100ae0478007005646243c982ab230a0424626866728be003c04f84bb05e607aa04fc79323120aac8c28109189a002432680f528be19d43cd873d14860bcc5a8408f800e00ac8c48793055646140848c4d0cce05b4003802b23121e4c155918502123134333800f00c202f2041cb171636152c24e404183b22bca015c00700c2023c01480f5000600ac02086470012193c50180830cea1e6c39e87c9163d020e17d8b5f2a150106015800700060184047804100730a0c041402b800e000c0308039011e4cbc01481ef00820aac08c81dd0c62027c4fc8d9100060464004841709d6396c3d1869b0a4216842bd812d0ede32642ea802b174a2d5204fc1ef055604640ee86311b22027a05ec5b1053637b458e8c231a7d027e00181191a91026633a879d0c8e1fd438787ae811f00a4003803903ee07bc0208061013208bc0828a2717620dfc2d887ff000e00e40f7802900c2010404c808f0006193c00480f5279e19d43cd87a30e7a1a6c2bd872d16da2bbc2e78ba516a5023e0038041005200e40f781f70132000c07a8061013e04145138bb106fe16c4a7b87ff05062d749e78c4716ee023c2e78894814b2bcc56a8ac3162e2a0ca708b1a813f000c07a82ab0a4a18c48848d5081330aac08c8505254a077204aca470d6a) (q (ReplayFast.packedGroup 6 0x3ffc0a7802d0222042404b8072805b0cdc99d802d131a3b4a016c33700424cec81480510126418c12b80c923fe3ffc54f882b059a22947ee819d005a1aac35786b10d7e15c434f81c50512145421a900a805b4754016802f2042422484d83c90aba428a049c33700424cec81482b71ffe02c4049866f1be222944394093a6760cdc15b802120523ffc058933b066e3d744528873012637446b9822d17ce1db2058c73926de408411681c70059025e6b9814281270cdc6f894af10e500c6099927a80430cdc01080310d5a00c4010813b298e4ceca6c824b14d629b41708a70806304e4010d4c7132201cc19b933b027a46b40e98031016209e4769809303e251a40658b1b0042086c9fe836d21120eac8484093a98e0cdc99d813d255e418c8d680ab2086392409f82331eba010c0499115012d04f64c894c7066e4cec09e94d9049604fe4fb8a82827b47dc95e413ba252480209cd12923f504ce2ee85db1625039630f80550ac103662d7932d085e4ce2068c86f0d9d02761708a8c811312ac8864081a212001631c923f00ee488c00285610f6e157c0f381f306f2020439c80d913da187c1808361046218241d783c5065a0d8c39a86e719f2319452b920517d10206040805f0f7202ac04e824c810308c401983cf07ba0ebc1b0403380163a6485f40058d060394002855d048a1032002c0e525c201dc9118dbd0c720fac116856506fe325ca7982cf05a20144044825104fa401c019930b000a0d841ea81a50101022697082d100a201d41f5822d01b20224121800b06720d84180841101a2095c09983d523be1adc19683d106be0f640d281fe8267175c30288f70c364d8458340e58c7203941278565049603643dc8a6081cb1a0c2ae840d0d061574202914913da346203bc077026615746e9408da576467203bc13b00ee1424048813f1ace3eac0728139011a1ed42b288d50d0904ee03b896e8273359c7d580e5012214245914133826601de03b8e2a8267312c1988d6701ca3eaa096c5d1082901260f98fd10a6a01242b3400d82da4c842128a1d001904160db81048257196c1959382825317540c4412581ba04541738003159104860bf91a2823b33ec1bd8cd6822f144c38f8a16822b2a3c171894681bb000455240c195fe0b945474015802a0302067c0dd019e0edc1d78eb2819f40341e48eb0814733c479b8a0a8047005c00e8023021e045408b82d1023a002c19c9007066e46cc5a6950f00060bf462981cd233e028c13d8790814708b417e83d50c32066c2ae85af0dee0c140b680a3019e031208ec0170042008c8a48beb1a31045e95e820904f2186a08ac017021e008c08a820d1d2a4af411a8353019649cca574115802e043c1688115023a045c803411d802e043c168811507aa008c180811700160ce419183372a1e000c17e8c530b7a467c58c822d0c0618142ff807f0dd9045e1ea82d10c7218c41e7914924860f7208ac02100462824624929d046a0bf48ce82cb268e08e2087c9ed00be02b48d98124821b00745bd86ee8217174c8ab4105898208da080c44d09a219949ce944107020ab436840ff80020cda07ec5cd264503de5589251153503be0fa81ed0049037e000898e81bb0efc75b40cd83e6030e0008990817b16d459f409f83ae1bfa04cca8f05c22a92047c32b0ed1021e56a8327158501f658b89e11b7e2bfa039c0010bd5019e0cc819501ca04a2032cb1b162e309c8e740618002032a02dc7950c2d015e22384ab04a5014e1eb94550809013ea738e6280831264250913a805715fc6f44029816a02a414f401994ee2b241408afc801f0f241d78ece801b35a40f98d7680133a3409983b1039d001e1c185668003001c03b80af01620004005833b0006003409b80070012003a006c007015e000434180b30a56150c0038001014e004402f80b3015e14ac03b807307a21b9c3ed4009800e000403b800b014e01c4008800900be42fa004c0070162006c394820a8003002409b800700320aac000800d1476370a006c0010032001c0538029001246240068e671c9e15ec70f82ab02ee02cc05880af1cd60b7c3268e311c2a212c5018c42800300a400c8007001200347338e4f0532387c8c4817700e201d40398f9d023209dc26e84ff044a11e42ae8001005612dc418402b82ee01c403a88b110ca0c9c131400d80320aac01580071b8619ac0598f33147600640038011014e017c0148e4f053200248c482ab1f3a046413b815b044a00344ed402b800e02cc05780190052387c00482ab0162029c1638e6b05be199c7278299016602c400e83a3015e029c7358e1f002201d402f802b02fa138c02d91ff0bf60192015ce4f02321c72014c0030033002400c8029000e45ec01540298032002400380291cce00aa014c019000e00a4637802a8053006400380b301620074015839b0576001c00c80b100ea2234014402b900a212a00cc009026e001c0048041009e00ac708936300fa1ca40bb80191062015ca8584ad105d006605980b10bea0064008812b00e201cc43f8925124e206447785db0f55013e008801b1c421f5a015c00900821ca4029854d0cd6001c05980b1003a17d40158e47225a0d541cd94f0805700240208729000e014c0be8d1f02ee018472d879b009e00ac2e1950b1206288c503827f0e25013e05980b10bea) (ReplayFast.packedGroup 6 0x6c004850d028a187c00285a900c9009e01383550c36000463140278012004497486b706a9006e00d80610c3e185c0088d04803b4ba4898401b80c216a4004801102ce186c5a3861c801300440028bd50a3a006c00e80090e6639e430d4009800a2f54008801b003a1e24286800902a20192004c00517aa004400d801d0f1214740b686bb0a3e186ca5e94d100124864031805f018e04dc098803b02e252bc38a89e0801300145ea801100360074013878902da00240638050801314740028bd50022006c00e861b29a21e2496f816d0d76147c2ae8c0d00e228dc8cf91ed02e20e74393800903d2169c030834b146901c62ac8bd5232e05e406580518af6029200ec66926be153498785a90a3e0014898861f01aa014400e8e1d245a37ba00ec04b0a9a0e2c6ad93f5233e3994086401b8a3a147c653801b23fa52f200dc7890a3a147c653816d000a02ec62f86da80230014057878900ea004472780c2802300145ea80af0f1201d40b6829900221f3c30d401180e20074008801b0b524c3c9af805102e607e41c5836f019501d60b680a700ea0314008801b000607e4069884a815f02cc057852a8143028405780b30a5602842eb861b0bae03642d4861681b31e24008801b000a0364063806100063f9206cc9210bc22492050c5d70a1a00146288151265a185c2d480a10a3e147465380648143175c30b85a91b6e31440a880a101b24cb458b80050a1a195c02186850a7a030c58b83910a8e05ec27f85b9011212ac7a18749023a1cf41f440d98bae4cb462887330bae000c62881510c2e16a458b80d9014236a41498005027905ee02a8f1a827b04f463940a18bae00145ea80a1001606cc9968d0f2652458c58b816d18e6000c5fe851d027a03620a8c005018e19bc0bd81f302a105ee0b3806082f31a542954167800a000c14b828f142a031c51b80bb0a3a00040a3413da75a192c2f08d371a46221453340d98bc22a5a021c1671a4500163a180d902da1d0c2808043261e1a1431c80050aca097c09e40438e8614043429463000a1ce4021861e82e705dc4328819124a237c4e2890e80cb4eb4032416b875a431a0b3c54b0cae33345b785cd0bc2397a0b2c54f0ac9057e00180012675055e0ab83cb076a42520abc5ed1dad054e1ac80c282a30a4c061414d8cae10720a1cb1707222bfa021c55d0b52103402187e0828316bc061413f8cee030a09ec40920d61caa099c001156104a60a4811b80e6000c07b40c98192000401b8aa88193032400180c901ee00dca0388bf000252241aa41158cee18cc3188037280e11a433e40c98002046c0648c4b0a1251c45158c3a819304a408d80010192192432581151812065c5ca4115822a04a406481bf028104a60008aa08193045409481bf0192000409e40c98236065c0644129823601cc08a812902660bb40648001117e065c5cd40c9819201ca099c073006e000460588bf280d04a608d8115096a144c29c87630e7a00049fd81291812065c09e4129896a144c29c87630e7a4fec32c8d9d00020bb41a193050b9a2a5c0cb8aa282370004a388115027e06fc0398129117e04cc0008f1d15422c845368aa50236050621b8de4827f01cc09488bf026604540008c07141e302c0db8abf096a144c32c84370ec61d9436386c902762e5478e8b370baa1bf48c98623286e37aa09dc001276904a60998115000204ec6038c09141e192407c81b702523c7409ed3b5172904a6507889902522cda09dc133022a00040848f1d1546272c5508b2114da192407c85d500f61464340927e826701cc064813d00e504560998001022a04ec4b9813d8f2e1eda09dc001022a19f4253803712f622fc4bb8513086e4da408b8761220a25fc00085db269a26048b7897c8273196428984470952192428c86970909045609980c9a80e00de0008139027600dc4c193250cfa1a7433b866312ee129c4ba86330c9a25f41c88a5f1e86145c4bc40378272032409d8115126e19dc319855f06f2198c4999325125e1a74496867d094e00da08ac139027a04fc992869d0cee198c0a0899f1332265c3248447022a255419089a11bea0b247854115822a04fa0a0c13f0a024a9433b413d827a04fe09c813380e6000c099413d827a045633b86330c62198c33e932502723c742b09283022a1a1459e853d0912145c4a4413d827604e409e8963264a19f434e86770cc6256425389570c9a257c1c8837b1e86145c4ad413d827a04ec09c864912a61a744a2413d8baa0c8409d81390a321a2c4a993250d3a251c9fd8944827719bc03980030cde04cc09cc139264a04ec07bc00108aa03da09dc139264a000c0394139827604e4000813d08aa2ac209ec003027904ee09c813d05c60bac0018a9a82730324000813913961a7409c916d0cfa129c000813b154904e6064869d027a000c33b864d0cfa129c8b682e313922a5408a8139151904f606480730cfa1a7433b8663094e193409e82e7139e2b245678139158d04f60008aa5139604ee5558aa3118a0e4439d874709062a9a09cc447118a0e443bd4133800211544b888eb1305032606489bb0ced04260009470819300047d6807280cf0594033400f8846003c84783b71da102c632a9378812f00044ff4093952e01dc71b40518b524c3c2a680e5006500be1c88a4e805b4cec19b898d1da6))) (q (ReplayFast.packedGroup 6 0x12c49b4407192962514223921280ab00e48b780010086015404185af0086015404284a724de1cf404b80710731025e32c85130d261f045228aa305c22b1a042ca851512020c0588a8c8107137c0844055808616bc23d805509be110c8fa8085032e207406740558a26010c2d7847b094e49bc39e805500e341b41bc927680ab16bc2538aa3105e2b1c19488b513a6264c06886170c3e05146f48be7289e015420940438b5e129c001916f0a2619640218a950722011426f8677151a18cc52f8f428087010c022c5af0229010e32586590a2645bc2d784df0cee31c4319926f0abe1cf41bc915315da29d418e841d15dd00e603289df007e00e45878045036e25440388afd22f6010a038c06513be02541aa8b07064637640b18ac0808b025401f8a9900ca277c18f8039161e192c0008071155e2c74171895122f62bf40228e4b0c621dcc0508c58808b45ec57e8039161e011407a8d9f15e1019601f8a9900022abc041803f1532011407a8039161e044c5788097163a01941aa917b0646365457e404580022abc02280af01362c7428380a48177026c58e40af807e010c4ef804500022abc23e803f15320a9418f80450c962bf4171895109be392c8948635162a2c1c3a5844b0142197c58c40a5808a00fc54c82e327962542022c03f008a010a050d3e11631026e01f8096812b00fc0328a9881070b8c4a8404595e2011457e8447007200fc54c864b161e196452287c1142e2c645d58ac10a320a9c2d9847e808b45ec01dc951000200ec557403f80022abc0018ad301062b0401c8b0f007e277c0018ad300022abc19282a9008a03d408c8af10c92026c57182dd0129026e25e84f706f6443a022c045163a0b1416086371c962bc43248001155e0aa40018ad3064a0adc87e80959502219c58c403f80062b4c0008aaf008a2c7401f811f05820b9c321935112a100fe01c8b0f00062b4c0008aaf15e2192425e803f12a24ac4088948d055e2b041878325012a2b8c1e1837b01360d3c0f98ad315020a6c447906100f2064204dc03915c62c3c63681f31501025601f907b12a101262848193237a27b496984d91b7100fe001803e808b01140018ad2807300e40008ad3155e01241748b1c81070b9c4a8404980922b0203ec0f90209012e18c804a80eb168c651407180024bba032c00124d5018e92a91b880c30004a40405f812e2fda028c5cd07f1012e2e9823c80932c1c02489df02c600045578e3300262bf2024c04912a200e401fcad305ce00fa024c5031e622c7401c8ad3008b0004876403980722544022917b09c244a457e8b1526c62bc42238f310a022b8c5838517163249ec26440458006010e04b8b1c807300e401fc001155d00e6171803880770b9c1718ad30073000c54c403584fe174401a403780460a32019c001165500760008aa9283a2a4a009c32b1bb100362e98e348017176c08b40098b5e501a002c00d00c200040028003152e4bb400640058026002c002800d0b3e0024019801d01be31c41f8401d8002273432791c28013002400e4033804e0032009c77500150036009800b0b5216bc0048005162e05b401b8a67147a291c52c800d06f603f43bc873f006500de00585af000a16a40098b17006e2c6c579837b0b9a17842a58573161203f4736803902421df201cc3d31852376c07e4037801616bc0028ae4806746d400ec4a70a89004e00585af001213fc2a084dd023500461bd90e8801b299c52c83d31479002e01b80010022137400284e109ae002c31985610abe006c1c5800d019605b406180490071002e002801109ba004c2b0855f00360e2c005800d800631c48cf400b8026001400884dd1af6356c26b84e1001a002c32280c3000a157c8a880490556187c6d18146801b004c002801109ba006c6bd85611ab6135c270800d018601240b6809b006603b43224013802218e4002864109ba004c3d6854d09ae13d400686708027007400983550022135c017c0011b19007600884e1003a159c0fb80c2803b18e46d4801109c21534002804b018e01142a784dd263a135c27a88a500f900460088009002e150427f800d000a00742b3931d02b50076008800d2391006e5c6856080230014004854109fe140c00680110abe19f400d801d004f000c030401d800a00242a084ff001a140c008855f0036000c1c583650002056c19b94af02ae00b200dcc6102b500460048541000a13fc7e8800d0a9e15342ad805b134500360048005001a004400d85610ace18e43208633007e1d643d6401ba3a200462d4801124320154a5e40118b5e0034004854502b20b1400887b902a50046004800d0a8a056416284d7000a4d8c6d88e630b5216bc0638b1713da159427a80c3031e0d6406b821d276602540ba8ae5042a0dec730802f2155003600685a90f6630ca006c009000a47442b085670a9e00fc130838a8013009c01d80050366006c62d80a9001200340614009803a009c2d48009002202840028151010500ee004801d0b5236dc01380110142143400292e90c3a00ec0a88b170086014429e83912186431c0b583b9234242ba028c0090c3a006c5fe852b017200145ea833b111100760048011003a009c00d80b70366316c96f91c10185009e2d78009002200749398b472659006e0048027003616bc0a2861e8077187430d401b804e) (q (ReplayFast.packedGroup 6 0x63404b88bb286222dc05780b1866e220c1959044815f461409b886b01f61f5204bc09100da020c19380ff20890246033806b00da024441d809710a6213c6b587170c5e02bc8b78862815f01bc03685c510bd025e048883b015e01bc034806d012e224c8b788af00961be488285bf0c4a22aa04bc0af012220ec033806b00d201b4189830b0e2e06f405880971226173c993823e8163020c057806d00020cdc7f78533208102460578085016202440c5808300da000419b8fef1f4a052c03a40b1810601a403680af01fe3d3a057c0b1000202ba058c3290656224a057c883064e2202048c067015e0244035806d0a26195c44f9145117502be04180ff0d1a01b47f790410a6617844894083810602160338085044e08a405c929e812f01ac034806d015d0216035806d1fae025c04240af91862aec42d89171ad63294025408580da01ac7ec808512261a342ed85e11fa6245c41d85ad066d0216035806d010a3f5204bc06b00da3f5c2eb806700d601b47e280910a663f52048c06b00d201b44618abb10b645146b586570e2e20ec0de916f0096245a042c5331f89019e0338085238e06a2042c08500ce471c48f4085a6164aec6948083010a019c03580691e723cec3468f2c810b06c403385f1226601bc0348d97035203c407986450a4e01a4037806d1ea602e4217842b0e0220ec4548dfb1e99019e0338dbd06e2024404680850e76025c46988bd1142239418786490f521734483409780d601bc6a685110eb61a6435e87c1012e224c45b91d3175e11244358f2b1105025e035806f1a9a1d6c35e806d1ad6225ca02889a811b01ac037806d118623fc55d8aeb0c4235aa042c06b00da1c4404288bd1ad62282042c75100d601bc6a64067831a019c342407d9b52019e8e38dbc802301f4424805d09c2136c00180110a06019c037806d1b5236f417e833901074afc046401180fa212402e800309c2129c041801112761fcc07c8d4b10ed0046044805d09aa1384253910900220212044d2231b79004600887c725f61f7a008c06b00d203ec6a5801110161d1435188f2810b01ac03488030fb2234436b88f2810701f4424805d09c2136c001803b0fb901f603e88490006020c01d87ca8107021402e84df11ca45ec04188f0810b017426f917b010a1d6c35e808923a6025a044c0850eaa1b2443a808910e1025e04287550d92226c44f80898a1e0224049d27310750216035806f14aa43dc470407d80d601bc48c88ff00fa23d4225800309f62a4c3ad86bd23a62aea03ec05d094e000c268917b15262bac3f280fb1a9501d68bd8008809f00043fb403b809e01f41718129029202bc01d8075151e49cc54a8433152d01d60278149015e00ec21e807500fa0b8c09486650cee167c9398a95010a2a2c2e88096810b024c04b407580fa0b8c4e4804f0252052454b80af007602143b386a500ea02c2057c129015e0174027852d029216bc0219407117e0492027c07d05c604a402780b1a4e62a52027c07d05c604a45498e33151e02bc02e84db151a111c2538661000205241c884870e921cf4462804f139101f603e80c5000249cc555407d829202c4062807d01a238cc06780c90b3e00045528aa3118a1d042f48c1f1559034626d805d027501f6058814902760314000805d00fa11f45548aa5009a015203ec0cf00022aa4551807d154d033e06281490002033c719804f1395033e0628149019200044e585af029202bc32b8001155215a4064859f007617741aa83231cba1a4488a87bf119e2a82062c14901ed02c60008a84815f00040a49470814b11f408d40a188fa45cc08d409b95aa27840dd8b10810b132c29d4071810a01c204bc65b0bba456c2888a90810b0884156407180e2049a02ed18106aa01741ac408386aa0c8c7c7407f94e60a045624071889a1b42026c4b10099014e3ba899280130024029893b062224fa029c00900062504187893e8013046c03f8943001214040388947010616ac4a68053072200242808be1220d020e93989470012001401c894d167a0e442d185dd0bde433203fc009000a00e4038894700fe015c4a2407f8012001401c85d10cb2136c21c807f11ae253433185ab0dc101fe00484ff135d01c6004800500721f3403884cf0392250c21c85d10106254c992859f0b5625342ee865700fe24fc8ad832b0a1a131449e40838cde046a038c11b128a19240048005007201c400493250b5625340028039010610e44a185010a7e143432b83848107002499285ab129a167c0028bb3007101c62e5894e801300244a5811b00e210f42d5894d010a167c253894f1df21e3434d80830a6d01c6038940702350026038811b001200e2042c071128a046c4a5808500724cd42d789470cf6111c254863324de157c39e8d86810b02144a3811b2252253403889451b9a252a042cd73023501c608d894b0f9a0214038894709a2351499a894304e600e42e88e751ce6025c494812d1282000c49d9129063e0a844a640719296021408d85130136198c4a6804d00e2253a04dc11b1296026c01c80551c01026e042894b087a002c4a7409789a244a49ce82690201021608d894b0962251c6a28943094e4cd401c85d104e644a44a6865711ae020e288894880e300e44a585af00aa19ec319934d0abe1eec3e083790e7a1a6c0388d851286) (ReplayFast.packedGroup 6 0x134403c40818102020c0244079809202041f5804d00ba129c03c4083886e10e46954081809a0044519807c8093000c0268011000201ec56d80c106aa012408189e503163eaa03ec003018101ee00b804c80f3013400b89bd136a27044cd843b001626fa02bc05700220224173819700122ba4a46864903e601e202bc057152101e653c8ab91c7e2c1202bc2e101110136584804d0106000c548404d800250d45844011811201341708acb0002015c0088b0880af020c026c07915210046026805d0022138404280171381013602b805d0022138426d84d51856013202bc05d0022138426d84d5009a01f4008809700ae111c02e84a709c2136c26a804d00f6020404289310216256a026c079012e280449d8bcf17b612bc02b85d3178a0204594401180f202548bd8b0100222f6c00b8be924e601345f24011960202548bd8149012202bc00b92731a26242c0088d30815f0254580917b24e62bd40268b02812345ec0488ce9002e49cc67c804d19ed02560048085807601e605881f31c9e025405880af00f202140228d38810b01e400b803e80f302c40f98e4f232a02c40008003010a02e403c8ae88173174456d40858b3e168c8e08b0280f3192404b84f30f7602c405c808500f2334460c914d18fd01e6324843906f62edc72b827f00f24c8205cc0af161102c60018001016202bc04b8b0914f200fc5538acb0ba6196c19482e70012024c574864910f6176c58240b1815e005c58440af80060004a1a4097812e2b2c18d89d6812f000c4eb831f1521023626b808c808700040018ad5008616c2030cc790bb631da02ac09b1e3a031a022c09b1e39010e02183410185010e0028ab100861dd458489e116220c2456140439e3a0d0400b800101962b540218649002e05b400080cb05062c5c58d8ab126b22a0a021c0010196083c00b806115e6005c00080cb162e195c0b68283245a018c02d93ad066e52bc05c887b1c9a38142b78e40802f01542d780050162017463784a7008a4cdc9c086770006005c318863300361b3c2af81e706f20e2c88a8097015e16940c08042818300ec00440b1816201548b78783265902c62d7861e802f005c8cf922d18963f4202ac09b0f2e026c2b081f318e200142fd8001003a04fc33e80550cca02bc56482e1016102be00285fb015e2a4a04dc5af18e2033404d848d01820312063cc710185031663881408137000406385af18e20014061940d00a652bc19b809b1ff9025648d80950c5603aa060d1711b1102e62b58574816300142fd8aa500aa2aa2057c055151d025e0028aeb0bf60154573409587020592021c9d900862752049ce4b0232364a048c4df00b9023647385450a3e1474046815b171e127c9b1885d03b502361aa835904da13ba008c01101b502260008aa6810700041728aa680fb26a41718c2480f73064171899a80df19a47c8406d80025092035c0c101b901a62818195035a39c2033cbcb141601ec599404b8c6218e41188169007a165405f83d480230004411801105d2012a027c5cb09e5012e41580010006004441182e5103d004602580111055012e025804f1035012e057801100d201b4000806f037606d441b87cb00ce1b640de804b000a0252033c84909c202bc18d804f00ce00440358069030e03d40ad8337267649144528f2c80df02bc18d806b00d20614036800110461b4c38890f9104d013e027806f00fa2bac47f8011118621240358abb064e376423e88f480fb004422c808c80df01f43be868900ce0224002806f121a024488488d280df0014041884900fa1df434c80b10eee1e1c3bf86bd0b7e013c008806b00de295427d86230172136c8948097012615dc41d40b9916e23b418d85cb0f5101f6424806b00de01b403e80b10b8a172441d80052252243426d8a5511d902c6035806f120e29546b784f911d223ec2868fae80fb1d6c35e801100d601b403e88c71ad622aa03ec84900de01b403e4083809e019c037806d101e020c3ab862f10261714002881681072124033880b00d601bc52a8d6f100e11f4404404f80ce004405887fd1016020c02740b1802201ac03780b106360c7c45e886b1a9a1d5c31788c7109201bc03685c9010a20ea058c0b100d601bc05c8a650da61d446a6887705c2000444540b9802201ac037806910d622f43258d4d0eb61a64351851911e622dc4638067011200442e68773116502c6008806b00de01a405888bd1a9a1d6c351818701ea46144418309112502c6035806f14ca1b4c3a88d4d106502be03387ec812f01ac03688af1ad6232a049c09300ce022400888b32212230a049c06f00da17143bf86bd00ce02240358d6b1576442444b409180de01a421c83fa810b07cca65407d8b92024a033c849002201f40334083865201ac0378d4d255a4b22033c0010106019c035806f00d2131c19b8085012e22041948090812f019c0418085066e131c035806f00d20c9c048cfdb1eb60634342408580d601bc42988931186220c18992930e321a646a688bc8107019c03580830a1a000404288531126220c189929325862eba042c00101061434035806f00da209c6b594a50e32189c32d869909fa222a041c06d01060244042889300020cdc440832920890216048806d010601ac0428659294a000403680b0810b01b40488083010a01a47aa818b1f52)))) (q (q (ReplayFast.packedGroup 6 0x17440684035807210e403e402780de173c02b40258b9e013200dca93087a017a00ac47d002a38746b1801b01f600940528a3100220e241c080270ac200d402b83e7026243443da83d301e1009e01d8015014a28c41c08389034e00443419173004a11f470e8d63003603ec01381ed026a04c40b8803717d63f9c86e84f121a1009e01d8027002a02945189173004a11f470e8d63003603ec7288f710082000c51b8175019e05fc7f3404181f20a6c83b403b82ee00540528a310ab60e041c481a70d06006c23e8001089a047c08486690075009e00a80a5034e28c41c083890d0611f426980251c3a358c00d80fb089a3ee47db817707663ecc0138035814a04c48f3402588fa005401281a70235009623e8015004a1574020402588fa006c01a8025223500d623e80151ac601f2012c0510b3e011c025847d002a004400d8e1d0002009404180950612022a012c37908fa00540128e1d1ac6006c07d85d1006a2a4c325831f011a35fc13f8250806b11f400a80250022141c70e8d63003603ec024806d04a2192c18f80348093028c033804880a311f400a80110a0e167c70e8d63003603ec06680c922360de40288056809711f400d911b002a141c6b1800107122874a8991b306ad012608e86d4808f005423e80c3004b02bc0b7401b802a029400d809b08fa05b46b180470aba0de470e94830049011e00a8a310149006e00a847d00360106518811a803711f400d84d30235006e1c4922d002a387423e811b0036156c0208669119a51d400a8e1d245a356400d8683089a000425282ff004d010600a8e1d245a0e2423e8d630236006c09892df02da48b41bc80b316e203bc0124037808244f4293401ba61e158402d855102624a6489e81350a4d005623e811b0036005423e8d35020e01241bc8381006e011c077817701e203b402b801108720142023c44d08fa005400d804722e634d402480370aba0464000932f22ce012c90c810f015602b437585f7021202fc08f81248097006c00a80490aba0464226847d22e634d401b91671b564cbc269804b0dd6042408f81031d263ddc1e38f70806f11f401b8c711a6a01c201bc47d006d01c6002801500920de40508119004900de08c80c2804b0414090401b80020bfc071847d089a006c1c183890702009403880d9057e039c8b98135024648dc01b86eb021216c408f80bf0bde04960818f7a806f476401b412388fa00041dd81e3044616c419f80370ff1039e07180a10245036623e816d00360004071838900e20afc073812280e300542a9401b802a11f4024811a802b0004283846f08d600542b281650c6615442a682ff14a640ec038401581c611bc0008047002a157c17f87b4802b1564341847d01b2005404d85b0802b1a0c2ac80d90a0e000423e801b03de0054073c0c3026a09ba06cc001089a19a43fc80e722760af415a401b803641ba046c12501a10216284803f0109014e04685d1011500fe03e85d50ba2030c01f805300dd021604285070a06004409d813901b2347c0f0812d2629036604285090f1d0216284807d0022140c28381390276021406c83270279036656380d90c9204ac09480b8810b04ec09c80110a0e142404680850c9204dc09480f6827b04dc3248064826f497431381368277140c0088511016104e6040830f00d504de88980568267000c036409f812e10f404f412da91e0fb2094d189023504761e9805680a30144905811c824f4d8c08d41259cb2025a090c07d00de01b440a80ce822f12c408b411f8b4600e208ec5cb27ed015600b8054804300040104115802e05b2033c64b00ce3662089caa302722aa2063c017018d010e15382a50111006e00d804280c3006c030411180362902033c01b00cd043600d81328217006c0a140bd803602f2084c01b162d021e00d8086820b006ca064103803628b2080c01b043d03fe00d8b4e8147006c05140fd80360c5207dc01b114d03a600d80e881f3006c6f640bf803602fa07bc01b295d03ce00d936c81e3006c46f40ed8036249a075c01b1a49039600d8c2c81bf006c62e40dd8036347206dc01b17c5036600d8cae81af006c65d40d580363082069c01b1999034600d8cde819f006c4f040cd803628f2065c01b14b9032600d8a68818b006c5d140b98036305a058c01b162102be00d884a813f006c5c9409780362e2a04ac01b1a85024600d8c34811b006c627408b803631e2044c01b1809021600d8c568107006c61c408180362b0a03ec01b15c901ee00d8b7e80f3006c57f406f80362a0a036c01b153501ae00d8ad480d3006c558406580362bca02bcb1b0037000400d402380fa3db4281868500ee01a404589ed0002008c1c5911d1a32135c59d404da2220d14391404989a61e9201ed05f069e3fea019c00915520b9c56640278262128c8be401b807a009c54e80271c1e19bc0618049003629bc01c401b804e2a74024866f0c9e00f433a8799220a1e842f4879b0c8e031c002816d0066006c03685e10af23a241658a6d1e46272a00dc54d261e16a400d916701ca08c4026934f00d501368cf8a37004a074c375849b00dd01263378027018612dc592806b011a030201dc6452986027a008c057159601ec040803b0092000c026801101822ba4032917b24e62bd458183910b460f3201dc0030076013402e8011279a) (q (ReplayFast.packedGroup 5 0x1c2378264801b18fc228844f08ca03bc2b2400b800a167c27f801500ba14840068acd000a017400a8ac90022141428784b1002e001402e800b21ad00360028015002213fc29080930a0e01746e585050026006c14d800d086e144486b90750962006200dc0170009004e00284ff0126017400e400d800a01744f186b3000a017414d807f087a003483984b116c1002e21b843d190d001e6c780071236001433c86670cc60054290805d0016486419e801d000a017499d8530800f001c31985648017076c21683a0800f19e4002c007000a030a003c007032e008a003c0050102021c0088023002a01e471780ce800b008c0938027004600540028001002200d400580db01ba03ac07281110c960c4409580070ba601dc03d400b806a008c00a801101e60004a248005004e006c3258311004a002c04a809106562ebc71787bb019600fc279400b8962004c041843d0016015a009c4b1061204ac1958013000e1da40ae843d1f56032200dca93018a006c258884c804b000401380ff006a0044002864b004a025404880970ba60cac97140258086192c2258023002a03cca2484b1006e009402b40378046005405e809f01d100d60118015000a022c55d80df087a018408b40078046005407d803700a600d42e880eb000e020a01ac023002a034c06a80078962023a002c00500461cc4638802702da028c0034005800a31c401180150b622cf401d400780460054036806f00f201f405881050c96175421f4005804e001c00281090046005408a80a30022015c079806d00de192c0a64007804600542d88041000e00d427a94550ac501060118015004e467c1cf85b1007700ec01ac109023e16c40118015021600d4860403b8046018c08d402780463a2c08d4023807604cc0118027063e033a013c0010c96009c27987bb007601041aa80690646196c6c580568047011401d80230c96009c058808106220004034812b0021011601d80410bf600044f240418082347c01d803918e2009c036806f063a020428d86bd000201a40b080568083000c01dc041017601ac02280cf00ca015c32485db008a03f402787bb245e00ec013851b0d7a0c9c43d86290fd6058c0084045800203dc0208045056e04043258027008e035c05c865b10f6176c02b4047808a0b840344045810201ac034806d066e03dc0208027008a45fc0394045861e021407c829b1c5a22b40ae8f3f00e50106035805500de0c640328649021a0ca4013851b0d7a02041548b8100ad009e0138041008a0adc0634045808201b402280268083010401c403f8bf601dc01b8023007d01062e58056807700040444037812a) (ReplayFast.packedGroup 4 0xc060800506aa45ec0d7802f025e09ba004c0c100070004002800900ea0044001814900660cdc0af800b000a005c01c843d1ffa053c76840098026003c013800b02be009405b83a10012003400c81551ac9003e002800b02be009c01280b7074200340d880b500062f9c0158017007217dc01880230756425a006c00b004e057ca2a800d0eda0b142ae800e801b001400b8005016e02d4013945500160024049800302be004401c80290bee003c10b855d291a0b1407a8155003e0032015c00302be00447fd803d210e422c2998acc804f49cc002400982be0022012c1470eda4c22011ced91d8a1814768401f803e36548538ac8803f2b1c0dd89d28027000c19b401182be00140018001002238cc00984e1288a36bc31b866300160cdc00b855d003200ac1608031005a3b641e0908c8033006400f8ecf0782424200fc3a707563b4a00cd0891d9a0ed4842401380020cdc00080051c66002600494930eba1b92008c005002200047198013083e0b0a009c00500220004719949280230fdc002400b9952002c90c80e0801700148bd800a801b2bac01684ab15ed002e02c80a9014e00040a3801f12b9001e002867d000a001c00a86790c6a199c005949308e9002e00280070cf218dc23782c10181001e0028017000a002c02e87d3001a))) (q (q (ReplayFast.packedGroup 3 0xe4485e4017862e116400081130b962ab2006c011001e0c5c00480050bf619240008aa5266e167c0068aac8023004400240138002004a007c00b000a009c004801709be2b1c26c8ac9088e129c00d801f0042002c000800f182900860058001001e0964608401f800a002c00480170006138400e4017800a44a400b4019801637a46db83a121b6435c30085de802f002c00b801b00022b3c54f80390042177481990db0596426c0d78724802f00140058003002e00547198ac7097a007200bc00b00062b2425884ab158e36b400e400f801e144c6ae4013813a2a8a008c0170071003e3a385132831003664480388017) (ReplayFast.packedGroup 2 0x4c26f80070022151c00e4011800a000c007800d00260054008800909be12c43b48349202500460008098801b0014004917b00160014007800d00060b84194800900022a3c2558769003a1384a228663152a006400f400d800600045428005001a12ac23d8011001e0024000801709c249cc00c8aab003f)) (q (ReplayFast.packedGroup 1 0x400d80030072002c003843910fa003454582e11541002e0018007007210f4005801c800b1384002400d80162b12003c00b000a00240078003001a) (ReplayFast.packedGroup 0 0x1b0016000400280088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40032 : (runProg 6 (evenMask 217) (s40032,get4 s40032 0) p40032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h75 h80 h84 h93 h94 h100 h104 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40032 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4077,(R Z7458 u80 80),(R u1 Z5 1)⟩,⟨Z943,(R Z4944 u109 109),Z943,Z943⟩,⟨Z1957,(R (R Z5427 u93 93) u117 117),Z1957,Z1957⟩,⟨Z2884,Z6404,Z2884,Z2884⟩⟩,⟨⟨Z270,(R Z4315 u93 93),Z7731,Z270⟩,⟨Z1197,(R (R Z5070 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2206,Z5601,Z2206,Z2206⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6692,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z462,(R Z4624 u109 109),Z462,Z462⟩,⟨Z1459,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1459,Z1459⟩,⟨(R u126 Z2388 126),Z5771,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,Z6879,Z3547,Z3547⟩⟩,⟨⟨Z663,Z4810,Z663,Z663⟩,⟨(R u114 Z1746 114),(R Z5285 u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2646,Z6028,Z2646,Z2646⟩,⟨Z3820,Z7059,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4128 u20 20) u84 84),Z7535,(R u65 Z32 65)⟩,⟨Z1049,(R (R Z4975 u93 93) u117 117),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z5462,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2935 57),(R Z6476 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4391 u93 93) u109 109),Z7791,(R u7 Z309 7)⟩,⟨(R Z1234 u84 84),(R (R Z5091 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u75 Z2234 75),Z5623,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3328,(R Z6743 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z486,Z4704,Z486,Z486⟩,⟨(R u62 Z1520 62),Z5195,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5811 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3611,Z6898,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z714 7),(R Z4855 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1816 u67 67) u100 100),Z5324,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2671,Z6100,Z2671,Z2671⟩,⟨Z3862,(R Z7079 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4177 u20 20) u84 84),(R Z7655 u104 104),(R u65 Z66 65)⟩,⟨Z1103,(R Z5013 u109 109),Z1103,Z1103⟩,⟨(R u36 Z2049 36),(R Z5516 u93 93),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2962 121),Z6573,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4441,(R Z7825 u104 104),(R u7 Z336 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z5112 u20 20) u84 84) u93 93),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2255,Z5714,Z2255,Z2255⟩,⟨Z3385,(R Z6824 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R (R Z4755 u20 20) u84 84),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1606,(R Z5222 u93 93),Z1606,Z1606⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5848 u117 117),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3712,(R Z6937 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z779,(R Z4880 u109 109),Z779,Z779⟩,⟨(R u36 Z1833 36),Z5363,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2740 u61 61),Z6252,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3885,Z7169,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R Z4240 u117 117),(R Z7700 u104 104),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1145 7),Z5048,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u46 46),(R (R Z5561 u93 93) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3034 57),Z6640,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4555,(R Z7848 u104 104),(R u1 Z405 1)⟩,⟨(R u28 Z1395 28),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2287,Z5744,Z2287,Z2287⟩,⟨Z3470,Z6859,Z3470,Z3470⟩⟩,⟨⟨Z606,(R Z4780 u117 117),Z606,Z606⟩,⟨(R u1 Z1677 1),Z5259,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z5956,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3758,(R Z7011 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4919 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,Z5387,Z1898,Z1898⟩,⟨(R u63 Z2836 63),(R Z6324 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4020 u109 109),(R Z7378 u104 104),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4087,(R Z7464 u80 80),(R u1 Z15 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z4949,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5433,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2897,Z6420,Z2897,Z2897⟩⟩,⟨⟨Z289,Z4332,Z7772,Z289⟩,⟨(R Z1207 u20 20),(R (R Z5075 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2217,Z5606,Z2217,Z2217⟩,⟨(R u63 Z3229 63),Z6712,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z472,(R (R Z4636 u109 109) u117 117),Z472,Z472⟩,⟨(R Z1470 u61 61),(R (R (R Z5170 u20 20) u84 84) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2394 126),Z5781,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3581,Z6885,Z3581,Z3581⟩⟩,⟨⟨(R Z678 u46 46),(R Z4819 u93 93),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u114 Z1758 114),(R Z5294 u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2652,Z6048,Z2652,Z2652⟩,⟨Z3829,(R Z7063 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7601,(R u1 Z36 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4982,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),Z5471,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z6488,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4405 u93 93) u117 117),Z7799,(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z5095 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z5629 u109 109),Z2243,Z2243⟩,⟨Z3341,(R Z6764 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z490,(R (R Z4733 u20 20) u84 84),Z490,Z490⟩,⟨(R u63 Z1560 63),(R Z5200 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2452 u127 127),(R (R Z5819 u109 109) u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3649,Z6919,Z3649,Z3649⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4860 u109 109),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u36 Z1821 36),(R (R Z5336 u93 93) u117 117),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u114 Z2693 114),Z6124,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3873,Z7115,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4183 u20 20) u84 84),(R Z7662 u104 104),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R Z5021 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z5534 u93 93) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6588,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4456 u117 117),Z7830,(R u7 Z340 7)⟩,⟨(R u28 Z1342 28),(R (R Z5118 u20 20) u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u36 Z2259 36),Z5720,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3415,Z6832,Z3415,Z3415⟩⟩,⟨⟨Z546,(R (R (R Z4760 u20 20) u84 84) u109 109),Z546,Z546⟩,⟨(R u28 Z1612 28),(R Z5228 u93 93),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2507,(R Z5869 u117 117),Z2507,Z2507⟩,⟨Z3718,(R (R Z6941 u80 80) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4905 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1837 36),Z5370,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2745 u61 61),Z6272,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3976,(R Z7299 u80 80),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4260 u93 93),Z7705,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z5054,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,(R Z5567 u93 93),Z2173,Z2173⟩,⟨(R u121 Z3058 121),(R Z6656 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4575 u117 117),Z7852,(R u65 Z422 65)⟩,⟨(R u28 Z1401 28),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2292 u100 100),(R Z5753 u109 109),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3498,(R Z6864 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z620,Z4790,Z620,Z620⟩,⟨(R u65 Z1694 65),Z5265,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z5976,Z2613,Z2613⟩,⟨Z3762,Z7018,Z3762,Z3762⟩⟩,⟨⟨(R Z885 u20 20),Z4924,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5394 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2848,(R Z6340 u80 80),Z2848,Z2848⟩,⟨(R Z4036 u117 117),(R Z7391 u104 104),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4096,(R Z7472 u80 80),(R u65 Z20 65)⟩,⟨(R Z969 u67 67),Z4956,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1981 7),Z5438,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2903 u64 64),Z6440,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z293,(R Z4356 u117 117),Z7778,Z293⟩,⟨Z1222,(R (R (R Z5080 u20 20) u84 84) u109 109),Z1222,Z1222⟩,⟨Z2223,Z5612,Z2223,Z2223⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6723,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z478,Z4656,Z478,Z478⟩,⟨(R u62 Z1507 62),(R (R Z5176 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2404 63),(R (R Z5792 u109 109) u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3589,Z6889,Z3589,Z3589⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4829,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1773 36),(R Z5308 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2658,Z6068,Z2658,Z2658⟩,⟨Z3835,(R Z7070 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4156 u20 20) u84 84),(R Z7613 u104 104),(R u1 Z40 1)⟩,⟨Z1078,(R Z4987 u117 117),Z1078,Z1078⟩,⟨(R Z2024 u104 104),(R (R Z5484 u109 109) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2954 121),Z6508,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u93 93),(R Z7808 u104 104),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R (R Z5100 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2247 36),(R Z5643 u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3357,(R Z6786 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u75 Z523 75),(R Z4743 u109 109),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1584,Z5205,Z1584,Z1584⟩,⟨Z2461,(R Z5829 u109 109),Z2461,Z2461⟩,⟨Z3672,Z6925,Z3672,Z3672⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4865,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u36 Z1825 36),Z5342,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6144,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3877,(R Z7147 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4200 u93 93),Z7674,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5029 u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R (R Z5543 u93 93) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6600,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4519,(R Z7835 u104 104),(R u7 Z344 7)⟩,⟨Z1359,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1359,Z1359⟩,⟨Z2271,(R Z5727 u109 109),Z2271,Z2271⟩,⟨Z3447,(R Z6851 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4765 u20 20) u84 84),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5236,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5906,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3733,Z6975,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4910 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,Z5375,Z1876,Z1876⟩,⟨(R u62 Z2786 62),Z6288,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3988,(R Z7303 u80 80),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4275,Z7714,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5060 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2183 u122 122),(R Z5578 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u28 Z3080 28),Z6672,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4591 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1410 28),(R (R Z5154 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2310,Z5758,Z2310,Z2310⟩,⟨Z3505,Z6868,Z3505,Z3505⟩⟩,⟨⟨(R Z646 u93 93),Z4797,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1701 65),Z5270,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2626,Z5996,Z2626,Z2626⟩,⟨Z3787,(R Z7029 u104 104),Z3787,Z3787⟩⟩,⟨⟨Z907,Z4930,Z907,Z907⟩,⟨Z1928,Z5409,Z1928,Z1928⟩,⟨(R (R Z2873 u117 117) u127 127),Z6356,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4056,(R Z7428 u80 80),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4116,(R (R Z7482 u80 80) u104 104),(R u65 Z28 65)⟩,⟨Z1038,(R Z4968 u93 93),Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z5456 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6460,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z297,(R Z4380 u93 93),Z7783,Z297⟩,⟨(R Z1229 u84 84),(R (R Z5085 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u75 Z2228 75),Z5618,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3319,Z6734,Z3319,Z3319⟩⟩,⟨⟨Z482,Z4667,Z482,Z482⟩,⟨(R u62 Z1515 62),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2417 63),(R Z5798 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3595,Z6894,Z3595,Z3595⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4850,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1808,Z5317,Z1808,Z1808⟩,⟨Z2663,(R Z6081 u104 104),Z2663,Z2663⟩,⟨Z3858,(R Z7075 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4164 u20 20) u84 84),Z7628,(R u65 Z62 65)⟩,⟨Z1089,Z5007,Z1089,Z1089⟩,⟨(R u36 Z2042 36),Z5506,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2958 121),Z6524,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4432,Z7813,(R u71 Z332 71)⟩,⟨(R u28 Z1302 28),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2251 36),(R Z5648 u117 117),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3376,Z6810,Z3376,Z3376⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z4751 u20 20) u84 84),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5211,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5835 u109 109),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3696,Z6929,Z3696,Z3696⟩⟩,⟨⟨Z773,Z4871,Z773,Z773⟩,⟨(R u36 Z1829 36),Z5347,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2729,(R Z6236 u80 80),Z2729,Z2729⟩,⟨Z3881,(R Z7165 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z178,(R Z4224 u109 109),Z7682,Z178⟩,⟨(R u7 Z1137 7),(R Z5034 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R (R Z5551 u93 93) u109 109),Z2136,Z2136⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6620,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4536,(R Z7844 u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u75 Z1384 75),(R (R Z5139 u20 20) u84 84),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2278,Z5733,Z2278,Z2278⟩,⟨Z3455,Z6855,Z3455,Z3455⟩⟩,⟨⟨Z587,Z4775,Z587,Z587⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5243 u117 117),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2590 114),Z5926,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3739,Z6988,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4914 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5380,Z1893,Z1893⟩,⟨Z2826,(R Z6304 u80 80),Z2826,Z2826⟩,⟨Z4007,Z7342,Z4007,Z4007⟩⟩⟩,⟨⟨⟨Z247,(R Z4284 u109 109),(R Z7726 u104 104),Z247⟩,⟨(R u71 Z1174 71),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2188 u122 122),(R Z5584 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z6680 u104 104),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z453,Z4604,Z453,Z453⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R Z5160 u20 20) u84 84),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5765 u109 109),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3527,(R Z6875 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z652,(R Z4805 u109 109),Z652,Z652⟩,⟨Z1712,(R Z5277 u109 109),Z1712,Z1712⟩,⟨Z2635,(R Z6012 u104 104),Z2635,Z2635⟩,⟨Z3805,Z7033,Z3805,Z3805⟩⟩,⟨⟨(R Z911 u84 84),Z4937,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1945 u46 46),(R Z5418 u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6384 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4068 u93 93),(R Z7441 u80 80),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4079,(R Z7460 u80 80),(R u1 Z6 1)⟩,⟨Z954,Z4945,Z954,Z954⟩,⟨Z1968,(R Z5428 u93 93),Z1968,Z1968⟩,⟨Z2885,Z6408,Z2885,Z2885⟩⟩,⟨⟨Z285,Z4319,Z7732,Z285⟩,⟨(R Z1203 u20 20),(R (R Z5071 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2210,Z5603,Z2210,Z2210⟩,⟨(R u126 Z3198 126),Z6700,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z467,(R Z4632 u109 109),Z467,Z467⟩,⟨Z1461,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z5772,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,Z6880,Z3550,Z3550⟩⟩,⟨⟨(R Z675 u46 46),Z4811,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u114 Z1755 114),(R Z5287 u109 109),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2647,Z6032,Z2647,Z2647⟩,⟨Z3823,Z7060,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4131 u20 20) u84 84),(R Z7557 u104 104),(R u65 Z33 65)⟩,⟨Z1050,(R Z4976 u93 93),Z1050,Z1050⟩,⟨(R u7 Z1997 7),Z5464,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2936 57),Z6477,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4392 u93 93) u109 109),Z7792,(R u7 Z314 7)⟩,⟨Z1235,(R (R Z5092 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u75 Z2235 75),(R Z5625 u109 109),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3333,Z6744,Z3333,Z3333⟩⟩,⟨⟨Z487,(R Z4712 u117 117),Z487,Z487⟩,⟨Z1553,Z5197,Z1553,Z1553⟩,⟨(R Z2449 u109 109),(R Z5812 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3613,Z6899,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),Z4856,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u67 67),Z5325,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u36 Z2672 36),Z6108,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3863,(R Z7081 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4179 u20 20) u84 84),Z7656,(R u65 Z67 65)⟩,⟨Z1105,Z5016,Z1105,Z1105⟩,⟨Z2054,(R (R Z5517 u93 93) u117 117),Z2054,Z2054⟩,⟨(R u121 Z2963 121),Z6576,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4443,(R Z7826 u104 104),(R u7 Z337 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u36 Z2256 36),Z5715,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3386,Z6827,Z3386,Z3386⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R Z4757 u20 20) u84 84),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u28 Z1607 28),(R Z5225 u93 93),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z5850,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3713,(R Z6938 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z782,Z4886,Z782,Z782⟩,⟨(R u36 Z1834 36),Z5364,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2741 u61 61),Z6260,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨(R Z3918 u93 93),(R Z7294 u80 80),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z4243,Z7701,(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),Z5049,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z6644,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4556,Z7849,(R u75 (R u65 Z415 65) 75)⟩,⟨(R u28 Z1397 28),(R (R Z5145 u20 20) u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2289 u100 100),(R Z5747 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3471,Z6860,Z3471,Z3471⟩⟩,⟨⟨Z609,Z4782,Z609,Z609⟩,⟨(R u1 Z1678 1),(R Z5260 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R u114 Z2610 114) u122 122),Z5960,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3759,Z7014,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z856 65),Z4921,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z5388,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 Z2839 63),(R Z6328 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4021,Z7379,Z4021,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4091 u109 109),(R Z7465 u80 80),(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z4950,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1975 u118 118),Z5434,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2899 u64 64),Z6424,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z290,(R Z4339 u109 109),Z7773,Z290⟩,⟨Z1210,(R (R Z5077 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u75 Z2219 75),Z5608,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u63 Z3230 63),Z6713,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z473,(R Z4637 u109 109),Z473,Z473⟩,⟨(R Z1471 u61 61),(R (R Z5173 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2396 u109 109),(R Z5783 u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3583,(R Z6886 u80 80),Z3583,Z3583⟩⟩,⟨⟨Z683,(R Z4824 u93 93),Z683,Z683⟩,⟨(R Z1760 u100 100),Z5296,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2655,Z6052,Z2655,Z2655⟩,⟨Z3830,Z7064,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4139 u20 20) u84 84),Z7603,(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4983 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),(R Z5473 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6492,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4407 u93 93) u117 117),Z7800,(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),(R (R Z5097 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2244 36),(R Z5630 u109 109),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3351,(R Z6774 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z491,Z4740,Z491,Z491⟩,⟨(R u63 Z1566 63),Z5201,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5820 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3653,Z6920,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z745 71),Z4861,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1822 36),(R Z5337 u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u114 Z2694 114),Z6128,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3874,(R Z7123 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4184 u20 20) u84 84),(R Z7668 u104 104),(R u65 Z71 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5022,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z5535 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6592,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4459,Z7831,(R u7 Z341 7)⟩,⟨(R u28 Z1346 28),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2260 36),Z5722,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3443,(R Z6834 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4761 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1614,(R (R Z5231 u93 93) u117 117),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z5878,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3719,(R Z6942 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4906 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1838 36),Z5371,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u62 Z2774 62),(R Z6276 u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R (R Z3979 u20 20) u84 84),(R Z7300 u80 80),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4263,(R Z7707 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5057 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,(R (R Z5568 u93 93) u117 117),Z2175,Z2175⟩,⟨(R u121 Z3059 121),Z6660,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4576 u117 117),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u28 Z1404 28),(R (R Z5150 u20 20) u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2293 u100 100),Z5754,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3500,Z6865,Z3500,Z3500⟩⟩,⟨⟨Z621,Z4792,Z621,Z621⟩,⟨(R u65 Z1695 65),Z5266,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,Z5980,Z2619,Z2619⟩,⟨Z3763,Z7025,Z3763,Z3763⟩⟩,⟨⟨Z895,Z4927,Z895,Z895⟩,⟨Z1924,(R Z5395 u109 109),Z1924,Z1924⟩,⟨Z2857,(R Z6341 u80 80),Z2857,Z2857⟩,⟨Z4044,Z7392,Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4107 u117 117),(R (R Z7479 u80 80) u104 104),(R u65 Z21 65)⟩,⟨Z1023,Z4959,Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z5439 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2904 u64 64),Z6444,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z294,(R Z4371 u93 93),Z7779,Z294⟩,⟨Z1223,(R (R Z5081 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u75 Z2224 75),Z5614,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6729,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z479,(R Z4659 u117 117),Z479,Z479⟩,⟨(R u62 Z1509 62),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2407 63),(R Z5793 u109 109),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3591,Z6890,Z3591,Z3591⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4835,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1791,Z5310,Z1791,Z1791⟩,⟨Z2660,Z6072,Z2660,Z2660⟩,⟨Z3837,(R Z7071 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4159 u20 20) u84 84) u109 109),(R Z7623 u104 104),(R u1 Z41 1)⟩,⟨Z1079,Z4988,Z1079,Z1079⟩,⟨(R u36 Z2035 36),(R Z5485 u109 109),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2955 121),Z6512,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4427,(R Z7809 u104 104),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z5644,Z2248,Z2248⟩,⟨Z3372,(R (R Z6788 u80 80) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u75 Z525 75),Z4746,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1585,Z5206,Z1585,Z1585⟩,⟨Z2463,(R Z5830 u109 109),Z2463,Z2463⟩,⟨Z3675,Z6926,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z751 71),Z4866,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1826 36),Z5343,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2720,(R Z6152 u104 104),Z2720,Z2720⟩,⟨Z3878,(R Z7153 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4203,(R Z7678 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R Z5031 u109 109),Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z5544 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z6604,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4523 u109 109),Z7838,(R u71 Z361 71)⟩,⟨Z1378,(R (R Z5124 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2272,(R (R Z5728 u109 109) u117 117),Z2272,Z2272⟩,⟨Z3451,Z6852,Z3451,Z3451⟩⟩,⟨⟨(R u75 Z574 75),(R (R Z4766 u20 20) u84 84),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5237,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z5910,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,Z6976,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4911 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5377,Z1879,Z1879⟩,⟨(R u62 Z2787 62),Z6292,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨(R Z3996 u93 93),Z7334,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4276,(R Z7723 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2185 u122 122),(R Z5579 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u28 Z3091 28),(R Z6673 u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4592 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1413 28),(R (R Z5155 u20 20) u84 84),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2313,Z5759,Z2313,Z2313⟩,⟨Z3519,(R Z6869 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4802,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1703 65),(R Z5273 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2631,Z6000,Z2631,Z2631⟩,⟨Z3789,(R Z7030 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u114 Z908 114),(R Z4933 u117 117),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1930,Z5410,Z1930,Z1930⟩,⟨(R Z2874 u117 117),Z6368,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4059,(R Z7435 u80 80),Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4123 u20 20) u84 84),(R Z7483 u80 80),(R u65 Z29 65)⟩,⟨Z1044,(R Z4969 u93 93),Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z5457,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6464,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z298,(R Z4383 u93 93),(R Z7787 u104 104),Z298⟩,⟨(R Z1230 u84 84),(R (R Z5086 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u75 Z2230 75),Z5620,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3320,Z6736,Z3320,Z3320⟩⟩,⟨⟨Z483,Z4668,Z483,Z483⟩,⟨(R u62 Z1516 62),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2423,Z5799,Z2423,Z2423⟩,⟨Z3596,Z6895,Z3596,Z3596⟩⟩,⟨⟨Z705,(R Z4851 u109 109),Z705,Z705⟩,⟨(R (R Z1813 u67 67) u100 100),Z5318,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2664,(R Z6084 u104 104),Z2664,Z2664⟩,⟨Z3859,(R Z7076 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4171 u20 20) u84 84),Z7630,(R u65 Z63 65)⟩,⟨Z1098,(R Z5008 u117 117),Z1098,Z1098⟩,⟨Z2044,(R Z5511 u93 93),Z2044,Z2044⟩,⟨(R u121 Z2959 121),Z6528,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4435,Z7821,(R u71 (R Z333 u67 67) 71)⟩,⟨Z1313,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1313,Z1313⟩,⟨Z2252,Z5650,Z2252,Z2252⟩,⟨Z3378,Z6811,Z3378,Z3378⟩⟩,⟨⟨(R u75 Z535 75),(R (R Z4752 u20 20) u84 84),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5215,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5844,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3707,Z6931,Z3707,Z3707⟩⟩,⟨⟨Z774,Z4874,Z774,Z774⟩,⟨(R u36 Z1830 36),(R Z5348 u117 117),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2731,Z6240,Z2731,Z2731⟩,⟨Z3882,(R Z7166 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4227,Z7683,(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5038 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2157 u46 46),(R Z5552 u93 93),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6628,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z387,(R Z4540 u117 117),(R Z7845 u104 104),Z387⟩,⟨(R u75 Z1386 75),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2280,(R Z5734 u117 117),Z2280,Z2280⟩,⟨Z3456,Z6856,Z3456,Z3456⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4776 u109 109),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1659,Z5244,Z1659,Z1659⟩,⟨(R u114 Z2596 114),Z5930,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3741,Z7003,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4916 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5382 u109 109),Z1894,Z1894⟩,⟨(R u63 Z2827 63),(R Z6308 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4008,Z7364,Z4008,Z4008⟩⟩⟩,⟨⟨⟨Z267,Z4288,Z7727,Z267⟩,⟨(R u71 Z1175 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z5598,Z2189,Z2189⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6684 u104 104),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z456,(R Z4607 u117 117),Z456,Z456⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5766 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,(R Z6876 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z653,Z4806,Z653,Z653⟩,⟨(R u36 Z1723 36),(R Z5281 u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2642,Z6016,Z2642,Z2642⟩,⟨Z3806,Z7036,Z3806,Z3806⟩⟩,⟨⟨(R Z938 u20 20),(R Z4938 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1948 u46 46),(R Z5421 u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2878,Z6392,Z2878,Z2878⟩,⟨Z4069,(R Z7453 u80 80),Z4069,Z4069⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4080,(R Z7461 u80 80),(R u1 Z7 1)⟩,⟨Z958,Z4947,Z958,Z958⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5429 u93 93),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2888,Z6413,Z2888,Z2888⟩⟩,⟨⟨Z287,Z4320,Z7769,Z287⟩,⟨(R Z1205 u20 20),(R (R Z5073 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2212 u11 11),(R Z5604 u117 117),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6704,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z469,(R (R Z4633 u109 109) u117 117),Z469,Z469⟩,⟨Z1464,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1464,Z1464⟩,⟨(R u126 Z2391 126),(R Z5779 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,Z6881,Z3564,Z3564⟩⟩,⟨⟨(R Z676 u46 46),(R Z4816 u93 93),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1756,(R (R Z5288 u109 109) u117 117),Z1756,Z1756⟩,⟨Z2649,Z6040,Z2649,Z2649⟩,⟨Z3826,Z7061,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4132 u20 20) u84 84),Z7561,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1072 u117 117),(R Z4977 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R Z5465 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z6480,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4393 u93 93),Z7793,(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R Z5093 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,(R Z5627 u109 109),Z2236,Z2236⟩,⟨Z3335,Z6745,Z3335,Z3335⟩⟩,⟨⟨Z488,(R Z4716 u117 117),Z488,Z488⟩,⟨Z1554,Z5198,Z1554,Z1554⟩,⟨(R (R Z2450 u109 109) u127 127),Z5814,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3620,Z6900,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),Z4857,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1819 36),(R Z5327 u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2674 36),(R Z6112 u80 80),(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3866,Z7109,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4180 u20 20) u84 84),Z7657,(R u65 Z68 65)⟩,⟨Z1108,Z5018,Z1108,Z1108⟩,⟨Z2083,(R Z5518 u93 93),Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u122 122),Z6580,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4444,Z7828,(R u7 Z338 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5116 u20 20) u84 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2257 36),(R Z5717 u109 109),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3388,Z6830,Z3388,Z3388⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R (R Z4758 u20 20) u84 84),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1608,(R Z5226 u93 93),Z1608,Z1608⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z5864 u117 117),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3715,(R Z6939 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z783,Z4887,Z783,Z783⟩,⟨(R u36 Z1835 36),(R Z5365 u109 109),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2743 u61 61),Z6264,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3973,(R Z7295 u80 80),Z3973,Z3973⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z4248,Z7702,(R (R Z193 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R Z5051 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2167,(R (R Z5563 u93 93) u109 109),Z2167,Z2167⟩,⟨(R u121 Z3047 121),Z6648,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4559 u109 109),Z7850,(R u65 Z418 65)⟩,⟨(R u28 Z1398 28),(R (R Z5146 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2290 u100 100),(R Z5748 u117 117),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3472,Z6861,Z3472,Z3472⟩⟩,⟨⟨Z615,Z4788,Z615,Z615⟩,⟨(R u65 Z1689 65),Z5261,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z5968,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3760,Z7016,Z3760,Z3760⟩⟩,⟨⟨Z859,Z4922,Z859,Z859⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5392 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u63 Z2840 63),(R (R Z6329 u80 80) u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4023,Z7384,Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4092 u109 109),(R (R Z7469 u80 80) u104 104),(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4952 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5435 u109 109),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2900 u64 64),Z6428,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z291,(R Z4340 u109 109),Z7775,Z291⟩,⟨Z1212,(R (R Z5078 u20 20) u84 84),Z1212,Z1212⟩,⟨Z2220,(R Z5609 u109 109),Z2220,Z2220⟩,⟨(R u63 Z3231 63),Z6715,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z476,(R Z4639 u109 109),Z476,Z476⟩,⟨(R Z1472 u61 61),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2401,(R Z5784 u117 117),Z2401,Z2401⟩,⟨Z3585,Z6887,Z3585,Z3585⟩⟩,⟨⟨Z687,Z4827,Z687,Z687⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨Z2656,Z6056,Z2656,Z2656⟩,⟨Z3831,Z7067,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4140 u20 20) u84 84),Z7605,(R u1 Z38 1)⟩,⟨Z1076,Z4984,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z5479,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6497,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4408 u93 93) u117 117),Z7801,(R u71 Z322 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z5635,Z2245,Z2245⟩,⟨Z3353,(R Z6784 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z492,Z4741,Z492,Z492⟩,⟨(R u63 Z1568 63),Z5203,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2454,(R Z5821 u109 109),Z2454,Z2454⟩,⟨Z3663,Z6923,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z746 71),Z4863,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1823 36),(R Z5338 u93 93),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2697,Z6136,Z2697,Z2697⟩,⟨Z3875,Z7124,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z87,Z4192,Z7669,Z87⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5025 u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R (R Z5538 u93 93) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6593,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4464,Z7832,(R u7 Z342 7)⟩,⟨(R u28 Z1350 28),(R (R Z5120 u20 20) u84 84),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u36 Z2262 36),Z5723,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3445,Z6848,Z3445,Z3445⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4763 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1617 28),(R Z5232 u93 93),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5894 u80 80),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3721,Z6965,Z3721,Z3721⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1839 36),Z5373,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u62 Z2780 62),Z6280,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R (R Z3980 u20 20) u84 84),(R Z7301 u80 80),(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4264,Z7708,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,(R Z5570 u93 93),Z2177,Z2177⟩,⟨(R u121 Z3060 121),Z6664,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4579,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u28 Z1406 28),(R (R Z5152 u20 20) u84 84),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2294 u100 100),Z5756,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3501,Z6866,Z3501,Z3501⟩⟩,⟨⟨Z623,Z4794,Z623,Z623⟩,⟨(R u65 Z1698 65),Z5268,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,Z5984,Z2620,Z2620⟩,⟨Z3784,Z7026,Z3784,Z3784⟩⟩,⟨⟨(R u114 Z897 114),Z4928,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1925,Z5398,Z1925,Z1925⟩,⟨Z2858,(R Z6344 u80 80),Z2858,Z2858⟩,⟨(R (R Z4051 u20 20) u84 84),Z7393,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4108 u117 117),(R (R Z7480 u80 80) u104 104),(R u65 Z22 65)⟩,⟨Z1025,Z4963,Z1025,Z1025⟩,⟨(R u7 Z1986 7),Z5440,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2911,Z6448,Z2911,Z2911⟩⟩,⟨⟨Z295,(R Z4372 u93 93),Z7780,Z295⟩,⟨Z1224,(R (R Z5083 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u75 Z2225 75),Z5615,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6732,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z480,(R Z4660 u117 117),Z480,Z480⟩,⟨(R u62 Z1510 62),(R (R Z5184 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2409 63),(R Z5794 u109 109),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3593,Z6892,Z3593,Z3593⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4836,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1803,Z5314,Z1803,Z1803⟩,⟨Z2661,Z6076,Z2661,Z2661⟩,⟨Z3840,(R Z7073 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7626 u104 104),(R u1 Z42 1)⟩,⟨Z1080,Z4989,Z1080,Z1080⟩,⟨Z2038,Z5492,Z2038,Z2038⟩,⟨(R u121 Z2956 121),(R Z6513 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4428,(R Z7810 u104 104),(R u71 Z330 71)⟩,⟨(R Z1282 u93 93),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2249,Z5645,Z2249,Z2249⟩,⟨Z3373,(R Z6790 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u75 Z526 75),Z4748,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R Z1600 u93 93),(R Z5208 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2472,(R (R Z5832 u109 109) u117 117),Z2472,Z2472⟩,⟨Z3677,(R Z6927 u104 104),Z3677,Z3677⟩⟩,⟨⟨Z770,(R Z4868 u109 109),Z770,Z770⟩,⟨(R u36 Z1827 36),(R Z5344 u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2722,Z6160,Z2722,Z2722⟩,⟨Z3879,Z7154,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z141,Z4204,(R Z7680 u104 104),Z141⟩,⟨(R u7 Z1132 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R Z5546 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z6608,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4524 u109 109),Z7839,(R u71 Z363 71)⟩,⟨(R u75 Z1379 75),(R (R Z5125 u20 20) u84 84),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2274,(R Z5729 u109 109),Z2274,Z2274⟩,⟨Z3452,Z6853,Z3452,Z3452⟩⟩,⟨⟨(R u75 Z576 75),Z4773,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5240,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z5918,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,Z6979,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4912 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5378 u117 117),Z1885,Z1885⟩,⟨(R u62 Z2792 62),(R Z6296 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3999,(R Z7338 u104 104),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4279,(R Z7724 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2186 u122 122),(R (R Z5581 u93 93) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3092 u64 64),(R Z6676 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z440,Z4595,Z440,Z440⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5761 u109 109),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,Z6872,Z3524,Z3524⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4803,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1704 65),Z5274,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6004,Z2632,Z2632⟩,⟨Z3801,Z7031,Z3801,Z3801⟩⟩,⟨⟨(R u114 Z909 114),Z4934,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1931,(R Z5413 u117 117),Z1931,Z1931⟩,⟨(R (R Z2875 u117 117) u127 127),Z6376,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4060,(R (R Z7439 u80 80) u104 104),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4124 u20 20) u84 84),(R Z7484 u80 80),(R u65 Z30 65)⟩,⟨Z1046,(R (R Z4971 u93 93) u109 109),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5460 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6468,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4384 u93 93),(R Z7788 u104 104),(R u7 Z304 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2232,(R Z5621 u117 117),Z2232,Z2232⟩,⟨Z3322,Z6739,Z3322,Z3322⟩⟩,⟨⟨Z484,(R Z4696 u117 117),Z484,Z484⟩,⟨(R u62 Z1518 62),(R (R Z5190 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2432,Z5800,Z2432,Z2432⟩,⟨Z3609,(R Z6896 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z707 7),Z4852,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5319 u109 109),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2665,Z6092,Z2665,Z2665⟩,⟨Z3860,(R (R Z7077 u80 80) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4172 u20 20) u84 84),Z7634,(R u65 Z64 65)⟩,⟨Z1100,Z5010,Z1100,Z1100⟩,⟨(R u36 Z2047 36),(R (R Z5513 u93 93) u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2960 121),Z6532,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,(R Z4439 u109 109),(R Z7823 u104 104),Z334⟩,⟨Z1322,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1322,Z1322⟩,⟨(R u36 Z2253 36),Z5710,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3382,(R Z6813 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u75 Z538 75),(R (R Z4753 u20 20) u84 84),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R Z1604 u127 127),Z5219,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2481,Z5845,Z2481,Z2481⟩,⟨Z3708,(R Z6933 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z776,(R Z4876 u109 109),Z776,Z776⟩,⟨(R u36 Z1831 36),Z5349,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2735,Z6244,Z2735,Z2735⟩,⟨Z3883,Z7167,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4228,Z7684,(R (R Z189 u67 67) u100 100)⟩,⟨(R u7 Z1141 7),Z5040,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u46 46),(R Z5557 u93 93),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3032 57),Z6632,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4544,(R Z7846 u104 104),(R u1 Z392 1)⟩,⟨(R u75 Z1387 75),(R (R Z5141 u20 20) u84 84),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2281,Z5735,Z2281,Z2281⟩,⟨Z3458,Z6857,Z3458,Z3458⟩⟩,⟨⟨Z599,Z4777,Z599,Z599⟩,⟨(R u1 Z1666 1),Z5245,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2602 114),(R Z5934 u104 104),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3754,Z7005,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z5383,Z1895,Z1895⟩,⟨(R u63 Z2830 63),(R Z6316 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4011,Z7366,Z4011,Z4011⟩⟩⟩,⟨⟨⟨Z268,(R Z4300 u117 117),Z7728,Z268⟩,⟨Z1177,(R (R Z5068 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2194,Z5599,Z2194,Z2194⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z6688 u104 104),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z459,Z4616,Z459,Z459⟩,⟨Z1450,(R (R Z5162 u20 20) u84 84),Z1450,Z1450⟩,⟨(R Z2321 u61 61),Z5769,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3545,(R Z6877 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z654,Z4808,Z654,Z654⟩,⟨Z1743,Z5282,Z1743,Z1743⟩,⟨Z2643,Z6020,Z2643,Z2643⟩,⟨Z3808,Z7055,Z3808,Z3808⟩⟩,⟨⟨(R Z940 u20 20),Z4939,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1949 u46 46),(R (R Z5423 u93 93) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2881,Z6396,Z2881,Z2881⟩,⟨Z4071,(R (R Z7456 u80 80) u104 104),Z4071,Z4071⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4083,(R (R Z7463 u80 80) u104 104),(R u1 Z13 1)⟩,⟨Z961,(R Z4948 u117 117),Z961,Z961⟩,⟨(R (R Z1973 u104 104) u118 118),Z5432,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2894,Z6416,Z2894,Z2894⟩⟩,⟨⟨Z288,Z4328,(R Z7771 u104 104),Z288⟩,⟨Z1206,(R (R (R Z5074 u20 20) u84 84) u93 93),Z1206,Z1206⟩,⟨(R Z2213 u11 11),Z5605,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u63 Z3228 63),Z6708,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z470,(R (R Z4635 u109 109) u117 117),Z470,Z470⟩,⟨(R Z1469 u61 61),(R (R (R Z5169 u20 20) u84 84) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2393 126),Z5780,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,Z6883,Z3570,Z3570⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4818 u93 93) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u114 Z1757 114),(R Z5290 u109 109),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2651,(R Z6044 u80 80),Z2651,Z2651⟩,⟨Z3827,Z7062,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4135 u20 20) u84 84) u93 93),Z7598,Z35⟩,⟨(R (R Z1073 u93 93) u117 117),Z4981,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z5466,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6484,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4396 u93 93),(R Z7798 u104 104),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R (R Z5628 u109 109) u117 117),Z2242,Z2242⟩,⟨Z3337,Z6746,Z3337,Z3337⟩⟩,⟨⟨Z489,Z4724,Z489,Z489⟩,⟨(R u63 Z1557 63),Z5199,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5818 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3645,(R Z6917 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),Z4859,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1820 36),(R Z5333 u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2683 36),Z6116,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3868,Z7112,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4181 u20 20) u84 84),Z7658,(R u65 Z69 65)⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z5519 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6584 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4455 u117 117),Z7829,(R u7 Z339 7)⟩,⟨Z1341,(R (R Z5117 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2258,Z5718,Z2258,Z2258⟩,⟨Z3390,Z6831,Z3390,Z3390⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4759 u20 20) u84 84),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u28 Z1611 28),(R (R Z5227 u93 93) u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z5866,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3716,(R Z6940 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z811,(R (R Z4904 u20 20) u84 84),Z811,Z811⟩,⟨(R u36 Z1836 36),(R Z5369 u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2744 u61 61),Z6268,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3975,(R Z7298 u80 80),Z3975,Z3975⟩⟩⟩,⟨⟨⟨Z194,Z4256,Z7703,Z194⟩,⟨(R u7 Z1149 7),(R Z5052 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R (R Z5564 u93 93) u109 109),Z2171,Z2171⟩,⟨(R u121 Z3048 121),Z6652,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4564,Z7851,(R u65 Z421 65)⟩,⟨(R u28 Z1400 28),(R (R Z5148 u20 20) u84 84),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2291,Z5750,Z2291,Z2291⟩,⟨Z3495,Z6862,Z3495,Z3495⟩⟩,⟨⟨Z618,Z4789,Z618,Z618⟩,⟨(R u65 Z1692 65),(R Z5264 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z5972 u80 80),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3761,(R Z7017 u104 104),Z3761,Z3761⟩⟩,⟨⟨Z864,(R Z4923 u93 93),Z864,Z864⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5393 u109 109) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u63 Z2843 63),(R (R Z6332 u80 80) u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4024,(R Z7390 u104 104),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4095,(R Z7470 u80 80),(R u1 Z18 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z4953,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1977,Z5436,Z1977,Z1977⟩,⟨(R Z2902 u64 64),(R Z6432 u104 104),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z292,Z4344,(R Z7777 u104 104),Z292⟩,⟨Z1217,(R (R Z5079 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u75 Z2222 75),Z5610,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6716 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z477,(R Z4644 u109 109),Z477,Z477⟩,⟨(R u62 Z1504 62),(R (R Z5175 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2402,(R Z5791 u109 109),Z2402,Z2402⟩,⟨Z3586,Z6888,Z3586,Z3586⟩⟩,⟨⟨Z696,Z4828,Z696,Z696⟩,⟨(R u36 Z1771 36),(R Z5307 u117 117),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2657,Z6060,Z2657,Z2657⟩,⟨Z3833,(R Z7069 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4152 u20 20) u84 84),(R Z7607 u104 104),(R u1 Z39 1)⟩,⟨Z1077,Z4986,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z5481 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6500,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4411 u93 93),Z7802,(R u71 Z324 71)⟩,⟨(R u121 Z1271 121),(R (R Z5099 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,Z5636,Z2246,Z2246⟩,⟨Z3355,(R Z6785 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u75 Z522 75),Z4742,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1574,(R Z5204 u117 117),Z1574,Z1574⟩,⟨Z2459,(R (R Z5828 u109 109) u117 117),Z2459,Z2459⟩,⟨Z3670,Z6924,Z3670,Z3670⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4864 u117 117),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u36 Z1824 36),Z5341,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u114 Z2703 114),Z6140,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3876,Z7127,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4199 u93 93),Z7671,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5027,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z5540 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6596,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4516,(R Z7833 u104 104),(R u7 Z343 7)⟩,⟨Z1352,(R (R Z5122 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2269,(R Z5725 u109 109),Z2269,Z2269⟩,⟨Z3446,Z6849,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z563 28),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1623 28),(R Z5233 u93 93),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5898,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3722,Z6973,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4908 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R Z5374 u109 109),Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z6284,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3984,(R (R Z7302 u80 80) u104 104),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4272,(R Z7713 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,(R (R Z5577 u93 93) u117 117),Z2180,Z2180⟩,⟨Z3071,Z6668,Z3071,Z3071⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4584,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u28 Z1407 28),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2308,(R Z5757 u117 117),Z2308,Z2308⟩,⟨Z3503,Z6867,Z3503,Z3503⟩⟩,⟨⟨Z625,Z4796,Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z5269 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z5988,Z2623,Z2623⟩,⟨Z3786,(R Z7027 u104 104),Z3786,Z3786⟩⟩,⟨⟨(R u114 Z899 114),(R Z4929 u109 109),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1927,Z5401,Z1927,Z1927⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6348 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4052 u20 20) u84 84),(R Z7425 u80 80),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4111,(R (R Z7481 u80 80) u104 104),(R u65 Z23 65)⟩,⟨Z1032,(R Z4966 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z5441,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z6452,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z296,(R Z4379 u93 93),Z7781,Z296⟩,⟨Z1228,(R (R (R Z5084 u20 20) u84 84) u117 117),Z1228,Z1228⟩,⟨Z2226,(R Z5617 u109 109),Z2226,Z2226⟩,⟨Z3318,(R Z6733 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z481,Z4663,Z481,Z481⟩,⟨(R u62 Z1513 62),(R (R Z5185 u20 20) u84 84),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u63 Z2413 63),Z5797,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3594,Z6893,Z3594,Z3594⟩⟩,⟨⟨(R Z703 u94 94),Z4849,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1805,Z5316,Z1805,Z1805⟩,⟨Z2662,Z6080,Z2662,Z2662⟩,⟨Z3854,(R Z7074 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4163 u20 20) u84 84),Z7627,(R u1 Z44 1)⟩,⟨Z1082,Z5005,Z1082,Z1082⟩,⟨(R u36 Z2041 36),(R Z5503 u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2957 121),(R Z6516 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4431,Z7812,(R u71 Z331 71)⟩,⟨Z1288,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1288,Z1288⟩,⟨(R u36 Z2250 36),(R Z5647 u117 117),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3375,(R Z6791 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u75 Z529 75),Z4749,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5209,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5833 u109 109) u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3689,Z6928,Z3689,Z3689⟩⟩,⟨⟨Z771,Z4869,Z771,Z771⟩,⟨(R u36 Z1828 36),Z5345,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2723,Z6168,Z2723,Z2723⟩,⟨Z3880,(R Z7163 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4216,(R Z7681 u104 104),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R Z5033 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u109 109),(R Z5549 u93 93),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6612 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4528,(R Z7843 u104 104),(R u71 Z366 71)⟩,⟨(R u75 Z1381 75),(R (R Z5138 u20 20) u84 84),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2275,(R Z5730 u109 109),Z2275,Z2275⟩,⟨Z3454,Z6854,Z3454,Z3454⟩⟩,⟨⟨(R u75 Z581 75),Z4774,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5242,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u114 Z2589 114),Z5922,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3738,(R Z6987 u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z5379,Z1888,Z1888⟩,⟨Z2825,(R Z6300 u80 80),Z2825,Z2825⟩,⟨Z4000,Z7340,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4283 u109 109),(R Z7725 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5064 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2187 u122 122),(R (R Z5582 u93 93) u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z6677 u104 104),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z452,Z4596,Z452,Z452⟩,⟨(R u28 Z1417 28),(R (R Z5158 u20 20) u84 84),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5763 u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3525,(R Z6874 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4804,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1706,Z5275,Z1706,Z1706⟩,⟨Z2634,Z6008,Z2634,Z2634⟩,⟨Z3803,Z7032,Z3803,Z3803⟩⟩,⟨⟨(R u114 Z910 114),Z4935,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1937,Z5415,Z1937,Z1937⟩,⟨(R Z2876 u127 127),Z6380,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4063,(R Z7440 u80 80),Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4127 u20 20) u84 84),(R Z7485 u80 80),(R u65 Z31 65)⟩,⟨Z1047,(R Z4972 u93 93),Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z5461,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z6472,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4387 u93 93),(R Z7789 u104 104),(R u7 Z306 7)⟩,⟨(R Z1233 u84 84),(R (R Z5089 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u75 Z2233 75),Z5622,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3326,Z6741,Z3326,Z3326⟩⟩,⟨⟨Z485,Z4700,Z485,Z485⟩,⟨(R u62 Z1519 62),(R Z5194 u93 93),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2434,Z5809,Z2434,Z2434⟩,⟨Z3610,Z6897,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z713 7),Z4854,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5320,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2666,Z6096,Z2666,Z2666⟩,⟨Z3861,(R Z7078 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7654,(R u65 Z65 65)⟩,⟨Z1101,Z5012,Z1101,Z1101⟩,⟨(R u36 Z2048 36),(R Z5514 u93 93),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2961 121),Z6572,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4440 u109 109),(R Z7824 u104 104),(R u7 Z335 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2254,(R Z5713 u117 117),Z2254,Z2254⟩,⟨Z3384,Z6821,Z3384,Z3384⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5220,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5847 u117 117),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3710,(R Z6934 u80 80),Z3710,Z3710⟩⟩,⟨⟨Z777,(R (R Z4879 u109 109) u117 117),Z777,Z777⟩,⟨(R u36 Z1832 36),Z5350,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2738,Z6248,Z2738,Z2738⟩,⟨Z3884,Z7168,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z4239 u117 117),Z7697,(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1143 7),(R Z5047 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u46 46),(R (R Z5559 u93 93) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3033 57),(R Z6636 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4548,(R Z7847 u104 104),(R u1 Z404 1)⟩,⟨(R Z1389 u92 92),(R (R Z5143 u20 20) u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2284,Z5736,Z2284,Z2284⟩,⟨Z3469,(R Z6858 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z603,Z4779,Z603,Z603⟩,⟨(R u1 Z1672 1),Z5258,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z5942,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3756,Z7007,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4918 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5385,Z1897,Z1897⟩,⟨(R u63 Z2833 63),(R Z6320 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R Z4019 u109 109),(R Z7372 u104 104),(R Z4019 u109 109),(R Z4019 u109 109)⟩⟩⟩,⟨⟨⟨Z269,Z4308,Z7729,Z269⟩,⟨Z1182,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨Z2200,(R Z5600 u109 109),Z2200,Z2200⟩,⟨(R u62 Z3192 62),Z6689,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z461,(R Z4623 u109 109),Z461,Z461⟩,⟨Z1455,(R (R Z5163 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u126 Z2386 126),(R Z5770 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,Z6878,Z3546,Z3546⟩⟩,⟨⟨Z657,(R Z4809 u117 117),Z657,Z657⟩,⟨(R u114 Z1744 114),Z5283,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2645,Z6024,Z2645,Z2645⟩,⟨Z3809,Z7056,Z3809,Z3809⟩⟩,⟨⟨(R Z942 u20 20),Z4942,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1950 u46 46),(R Z5424 u93 93),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2882,Z6400,Z2882,Z2882⟩,⟨Z4072,(R Z7457 u80 80),Z4072,Z4072⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40032 ok40032)
