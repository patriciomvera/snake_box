import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s36196 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375461) (lf 6493992585651732906004) (lf 286725)) (node (lf 6778331173) (lf 1117012562409111563) (lf 6778331173) (lf 6778331173)) (node (lf 8486430125394151096454) (lf 1035927976698921014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15235375275) (lf 1103472078725873686) (lf 15235375275) (lf 15235375275))) (node (node (lf 80999653353768227677749252) (lf 864776894657298443) (lf 936849887629803542) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 900805693153017884) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 1035937872303685690) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 101164465094664) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946329107) (lf 94567328825388) (lf 936856480001851424) (lf 1946329107)) (node (lf 11437512784544503578662) (lf 475176) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 9371972915721065496640) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 792724797103849480) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 105562176667712) (lf 118759605272624) (lf 86322065875085)) (node (lf 864796144030826654) (lf 900814488306401324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095056) (lf 1117009263874195540) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359035) (lf 7305604284502109274124) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3424627) (lf 972874286467776532) (lf 1597579)) (node (lf 56628540137507) (lf 1144050653854679160) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399367) (lf 8486403093894271664182) (lf 14027399367) (lf 14027399367)) (node (lf 1958063) (lf 134702523777060) (lf 1958063) (lf 1958063))) (node (node (lf 1187975) (lf 1008892087498440732) (lf 8781650060673777647638) (lf 1187975)) (node (lf 7449468971) (lf 8486457122796149047324) (lf 7449468971) (lf 7449468971)) (node (lf 1531274456545771588) (lf 1144030862041055290) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16712130745) (lf 909808493555515400) (lf 16712130745) (lf 16712130745))) (node (node (lf 3691241495) (lf 900819990092513334) (lf 7305703376888051138596) (lf 3691241495)) (node (lf 135802505322663) (lf 954873077803057192) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305051) (lf 981894675970048072) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 108863999754248) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 1035937874518523976) (lf 1071961177267748926) (lf 6375612447)) (node (lf 106115624304824) (lf 8486367059599694495788) (lf 106115624304824) (lf 106115624304824)) (node (lf 55531981545509) (lf 1144034160575987798) (lf 55531981545509) (lf 55531981545509)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 693636808134836246) (lf 10000375941)) (node (lf 1333091880732508196) (lf 8412490002516081475612) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465223) (lf 9371900852629469298742) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 1103503965637296166) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 100064618266664) (lf 8781415875692177211418) (lf 2214731789)) (node (lf 35737416605737) (lf 9371954881531346681884) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 1144040757645852730) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 936831191234035720) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 153933775552520) (lf 1035927978913873974) (lf 972870989140803622) (lf 153933775552520)) (node (lf 34638576050203) (lf 1117009263874179112) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 9150620998433449492552) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 936859778536783880) (lf 3162407) (lf 3162407))) (node (node (lf 6509830173) (lf 15435874315) (lf 122060287705182) (lf 6509830173)) (node (lf 15235342531) (lf 126455380754476) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 9372063005305799114848) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195211) (lf 6493929535256949604372) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2751602697) (lf 126452897726475) (lf 6125057705276382412822) (lf 2751602697)) (node (lf 1417261) (lf 981870486714007580) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 9372062982216054931510) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 134704671522884) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 125351036780555) (lf 118758396182560) (lf 1812127763)) (node (lf 417827) (lf 1116987273641295912) (lf 417827) (lf 417827)) (node (lf 136354476007636) (lf 136352327729216) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195139) (lf 96760244731912) (lf 3195139) (lf 3195139))) (node (node (lf 981871590655615114) (lf 9328836666) (lf 7674737338654227218470) (lf 981871590655615114)) (node (lf 69823350956063) (lf 1035953265466703912) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621381278) (lf 123159932829786) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178801) (lf 7305577262904345001996) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 1117009264881107028) (lf 999917877820375110) (lf 11476967587)) (node (lf 1026930679425286276) (lf 9150593961442522431532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 134703462531080) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473751) (lf 7305604288900155785236) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 7674584206371291693076) (lf 548899)) (node (lf 125905692565667) (lf 1026943867054456839) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 105565330604086) (lf 1646665) (lf 1646665)) (node (lf 15168258218) (lf 101165137092630) (lf 15168258218) (lf 15168258218))) (node (node (lf 95118293082253) (lf 10470088732) (lf 7305766419586253045782) (lf 95118293082253)) (node (lf 846773498580123812) (lf 9150485866255372320796) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839151171) (lf 704570) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 118756651139080) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704491029) (lf 1008900883591462956) (lf 118760543928352) (lf 5704491029)) (node (lf 101717107957927) (lf 125351036928040) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867210) (lf 116561655005256) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 936839987327189000) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 981890281211904064) (lf 7305793455477668479024) (lf 103914386137229)) (node (lf 9371810785588483047582) (lf 981879282807029804) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040483) (lf 8412724220483030745172) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 738667307118886924) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 936849887495585812) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 10469310492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 12214517814) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 1103490771363348516) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302667) (lf 1026906486007955484) (lf 101165404782618) (lf 1302667)) (node (lf 11879702699) (lf 1008892084881113116) (lf 11879702699) (lf 11879702699)) (node (lf 1531274456545656852) (lf 136347495612474) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1040507) (lf 1071938082556772360) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488019) (lf 954863185621057590) (lf 882806693040783396) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 1117002666804314152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 1117002666804428872) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 122058139484168) (lf 3391773) (lf 3391773))) (node (node (lf 4228112407) (lf 14228217940) (lf 118760410644548) (lf 4228112407)) (node (lf 1597507) (lf 7822320301741961707564) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1035953265466703958) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162439) (lf 828759097855049740) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 738672804677025814) (lf 13221666949)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1035927976699150390) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 1103492971191943216) (lf 1007699) (lf 1007699))) (node (node (lf 3288473609) (lf 105557411561483) (lf 936849887898239002) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 9371981903129110954012) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 900825484362317888) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 747682203089190920) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738724379) (lf 105557411708939) (lf 855785095410728998) (lf 50031738724379)) (node (lf 11585104749883086422042) (lf 125351037157416) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664121374) (lf 119860995244116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 130856380121096) (lf 3309863) (lf 3309863))) (node (node (lf 6509830161) (lf 17046683655) (lf 7674737351848366751806) (lf 6509830161)) (node (lf 1613893) (lf 8486457131592242069548) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 81372115009544) (lf 15504007367) (lf 15504007367)) (node (lf 3211601) (lf 7305586274501646270484) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 85764591550475) (lf 7231871356900223533078) (lf 1138699)) (node (lf 26941055082509) (lf 1116978477548388380) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 105558888153146) (lf 53331750412361) (lf 53331750412361)) (node (lf 1108019663920054450) (lf 134704671572042) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 139647037456424) (lf 101166881308704) (lf 10134659219)) (node (lf 3959840787) (lf 900819985864507432) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 9371900858127027437632) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 111055640723464) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 123151745237003) (lf 999917875672891430) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 1144040757645852712) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690051105) (lf 139652607492186) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309873) (lf 8191020978444014092300) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 123154362794070) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 9371972904725949218860) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504023753) (lf 134705073340424) (lf 15504023753) (lf 15504023753)) (node (lf 3440987) (lf 738671705165398036) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 6494001592850987663380) (lf 1204357)) (node (lf 1026915284114751620) (lf 1144037459110920203) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 8412580088802280210486) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 1071939182941552662) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 774698310208405636) (lf 954848888546885643) (lf 972885281718435862) (lf 774698310208405636)) (node (lf 846773498580074636) (lf 119857237147676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569923) (lf 15435874362) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 738671705165299720) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 1035922481355735084) (lf 130856380121120) (lf 954848892909928580)) (node (lf 135802505339063) (lf 12885426216) (lf 135802505339063) (lf 135802505339063)) (node (lf 999919527894007962) (lf 125357748158536) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 882798990016725000) (lf 3293455) (lf 3293455))) (node (node (lf 990895282651873428) (lf 1116998269764829248) (lf 972886382974910512) (lf 990895282651873428)) (node (lf 175926223028272) (lf 1116987273641410604) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 9150611997831264501844) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 855760899175350284) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 8191210134026410508308) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1008892084880736284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1486230763019452426) (lf 126456051843126) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 140203773452495) (lf 1103478676869480486) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433735) (lf 1116978478555529244) (lf 936833390257373210) (lf 1433735)) (node (lf 11745452199) (lf 8265123215508996046876) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 1117012562409111610) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007709) (lf 747680004065902600) (lf 1007709) (lf 1007709))) (node (node (lf 100066162565254) (lf 100061329932299) (lf 999900283352629284) (lf 100066162565254)) (node (lf 9076653868811560468630) (lf 15033172008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 8486484168583169130568) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 118760006991880) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 14630838362) (lf 936857586492899398) (lf 12819095707)) (node (lf 5570617411) (lf 8412616112101741101100) (lf 5570617411) (lf 5570617411)) (node (lf 15369789605) (lf 9150593986731289870426) (lf 15369789605) (lf 15369789605)) (node (lf 3293511) (lf 891813890684928012) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 3539327) (lf 101165136347158) (lf 188423)) (node (lf 90067113590792198824411146) (lf 8412535038512355262492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 9150566945342316298294) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 134702926594110) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 116553870016523) (lf 747687700647411744) (lf 5436219409)) (node (lf 106114751766673) (lf 864785690750451752) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 9150485886046581620800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140203773386943) (lf 882790193923571720) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590957989897477251082) (lf 1105978) (lf 936849888703545382) (lf 85232590957989897477251082)) (node (lf 105565801250972) (lf 1008926169741606952) (lf 105565801250972) (lf 105565801250972)) (node (lf 123710025195679) (lf 136353669906516) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457321) (lf 666609712812425228) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 116557292945492) (lf 972886384317087812) (lf 1335331)) (node (lf 11953940559313576148996) (lf 1026915279752052780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 16441933832) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 8781325800401094754324) (lf 3391829) (lf 3391829)))) (node (node (node (lf 614411) (lf 774704907143184412) (lf 972870988067061782) (lf 614411)) (node (lf 11068262641749675245580) (lf 7822284264148849655836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513262256791076880) (lf 1035933474257109050) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023543) (lf 134706148081774) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 864785690750451723) (lf 107764488110112) (lf 10403111059)) (node (lf 20669939748) (lf 981884780365135912) (lf 20669939748) (lf 20669939748)) (node (lf 104576584825608357357961242) (lf 1116998268757917760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 765702099425329160) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 136347495383051) (lf 118759605223466) (lf 18143888187405)) (node (lf 96114251522628260181950494) (lf 7379517379178834346028) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457250336) (lf 139653010145376) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 7231799293808627335180) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 126452897726550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 864791188308705334) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040037) (lf 134700106776596) (lf 2040037) (lf 2040037)) (node (lf 3277151) (lf 101165002129428) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 8781397857995132813332) (lf 1335431)) (node (lf 1368103) (lf 1117018059967332363) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 109963377180726) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538181550126) (lf 16443441184) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647185) (lf 85771235803164) (lf 972886381230080022) (lf 647185)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 51132995625029) (lf 981901273039798330) (lf 51132995625029) (lf 51132995625029)) (node (lf 25233924214) (lf 101165002031112) (lf 25233924214) (lf 25233924214))) (node (node (lf 116558702747780) (lf 100064618299446) (lf 8191102056431446442020) (lf 116558702747780)) (node (lf 105015642841255) (lf 1008911876090232872) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869853) (lf 8412670170690432434248) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 936845484885409800) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 109960223178824) (lf 891817192172601406) (lf 1302559)) (node (lf 106115691421873) (lf 864785692227010604) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859779) (lf 1008926169741606998) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 118756651302924) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 7674737328758622568468) (lf 4630618117)) (node (lf 26940786663461) (lf 1144000075715117084) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698504387) (lf 8043735279319965663286) (lf 14698504387) (lf 14698504387)) (node (lf 16040730801) (lf 1103490771497566246) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695919) (lf 1144000076588236828) (lf 828753601236353050) (lf 1695919)) (node (lf 16040452263) (lf 9371927859933582409756) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 1144037459110920250) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 855766396733407240) (lf 2007229) (lf 2007229))) (node (node (lf 2214780937) (lf 1008906378532012043) (lf 8191246171619522560036) (lf 2214780937)) (node (lf 136352328261814) (lf 17046683688) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701911) (lf 8486511190180933402696) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293473) (lf 999906875724562440) (lf 3293473) (lf 3293473))) (node (node (lf 14966841503) (lf 15033171979) (lf 936859785516154954) (lf 14966841503)) (node (lf 14161584323) (lf 11543429164) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 9372063002007264231514) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424585) (lf 5682272796012252938260) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1368199) (lf 9060171787) (lf 909809593067241494) (lf 1368199)) (node (lf 11745468587) (lf 900805692213379100) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 9371954895824997842998) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 14497022075) (lf 2007251) (lf 2007251))) (node (node (lf 114361021636748) (lf 119855827861544) (lf 118758261948448) (lf 114361021636748)) (node (lf 864788446912544912) (lf 981879282806915112) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136903762026697) (lf 119859653066816) (lf 136903762026697) (lf 136903762026697)) (node (lf 140203706269886) (lf 118757590777864) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120407060603027) (lf 116553870163979) (lf 972881984257245222) (lf 120407060603027)) (node (lf 35738356244511) (lf 1026943867054456872) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202699612319) (lf 15301640278) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 6493920523659648335884) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 981901273039798283) (lf 999917877686157380) (lf 3422871587)) (node (lf 117111478853765) (lf 8486484153190006341676) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 134701985955848) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 6493947549655459119124) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1663115) (lf 85770967138332) (lf 8191147084731138834454) (lf 1663115)) (node (lf 97318390292621) (lf 9150449837458353291292) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 109956934729786) (lf 15101206729) (lf 15101206729)) (node (lf 8121147447) (lf 76967961526280) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 954857684640038923) (lf 122058139484192) (lf 14161240211)) (node (lf 1499191) (lf 1116992771199516712) (lf 1499191) (lf 1499191)) (node (lf 122610379350227) (lf 8412724209487914467392) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293449) (lf 891802890870751240) (lf 3293449) (lf 3293449))) (node (node (lf 10478164982626875818004) (lf 12886007872) (lf 999917875941326890) (lf 10478164982626875818004)) (node (lf 140200686117039) (lf 8412535047308448284716) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025179345) (lf 136354877866086) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359031) (lf 6272586616372495335436) (lf 3359031) (lf 3359031))) (node (node (lf 6778298403) (lf 139646433148939) (lf 6778298403) (lf 6778298403)) (node (lf 98531217785703672605851654) (lf 100061329965110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136354878750920) (lf 1103478675661520916) (lf 136354878750920) (lf 136354878750920)) (node (lf 3440993) (lf 936830091722489876) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 828752501322055700) (lf 548869)) (node (lf 6778363941) (lf 1144034161180262490) (lf 6778363941) (lf 6778363941)) (node (lf 1035937878814244998) (lf 1116992771199549494) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15973761226) (lf 1103473178237517846) (lf 15973761226) (lf 15973761226))) (node (node (lf 9887580933094851559428) (lf 900805692213133319) (lf 118759605059606) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 8043681221830785957916) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1117002666804314170) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 882782497342062600) (lf 7986798647) (lf 7986798647))) (node (node (lf 237589) (lf 981879282806915079) (lf 118760409694240) (lf 237589)) (node (lf 11437512784544503578646) (lf 116553870164008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 9150620994035402981440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 101166210138120) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186389) (lf 105558888153099) (lf 999900284157935664) (lf 103914386186389)) (node (lf 1144019871287656622) (lf 11543199788) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123709958062288) (lf 1144030862041071700) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391803) (lf 7453178237092054122508) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3539315) (lf 855785094202769428) (lf 1335443)) (node (lf 56628540203047) (lf 774704900767809564) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 9150485880549023481910) (lf 14564270279) (lf 14564270279)) (node (lf 17114718439) (lf 101166076616740) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302673) (lf 1008892084880637963) (lf 738675003700281370) (lf 1302673)) (node (lf 4228243495) (lf 9150539909450900865052) (lf 4228243495) (lf 4228243495)) (node (lf 1531274456545771540) (lf 119852807929914) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 136905775325369) (lf 936830091722391560) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838725143) (lf 900819990360948790) (lf 7674638258362913259556) (lf 5838725143)) (node (lf 135802505322647) (lf 109956934729768) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 1008916274136924232) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 111063023042568) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 1117002667811340360) (lf 891820490707484740) (lf 2080595991)) (node (lf 106115624304816) (lf 9150449846254446313516) (lf 106115624304816) (lf 106115624304816)) (node (lf 59930162274341) (lf 1026943867054456918) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195205) (lf 828755799320117260) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 828747003898052630) (lf 11074117765)) (node (lf 1333088032240467976) (lf 9150359765465805717532) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6376005711) (lf 981884780365398070) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 134702523875376) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 100064886702120) (lf 855785094605422618) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 8486529180390187106332) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834291348) (lf 1144050653250650170) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902529118) (lf 118757322309640) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 153933775536136) (lf 1116992772206690358) (lf 828759099599880230) (lf 153933775536136)) (node (lf 11585104751532957909034) (lf 1144030862041055272) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 9371981927318366765128) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 118761215098888) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732817) (lf 16644104312) (lf 130856380727406) (lf 35736342732817)) (node (lf 14161633475) (lf 136350985551916) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 9371981942711529554020) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244363) (lf 828744804740546580) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899086345) (lf 136348502523915) (lf 828752501456273430) (lf 4899086345)) (node (lf 26941055131685) (lf 1008892084880883740) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 900825483422728250) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 1103496271203270726) (lf 1859795) (lf 1859795))) (node (node (lf 3422740499) (lf 126452897726504) (lf 999890383049900064) (lf 3422740499)) (node (lf 417811) (lf 1144008871808172072) (lf 417811) (lf 417811)) (node (lf 136354006204616) (lf 139650862661696) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227907) (lf 12348293128) (lf 3227907) (lf 3227907))) (node (node (lf 981870491076804746) (lf 119852807700491) (lf 972886382303821862) (lf 981870491076804746)) (node (lf 69823216705591) (lf 1117018059967332392) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144036915530023070) (lf 125358956118106) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211569) (lf 7453151215494289850380) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 1117009263874179083) (lf 1071975471858434118) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 9371954890327439704108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 134703730999304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 7674539170375017906196) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 972867689397911572) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1035951068658057312) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 7822284278442500816950) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857051963562) (lf 855766400827375638) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 95118293049477) (lf 10469212171) (lf 972881983183503382) (lf 95118293049477)) (node (lf 792728653582860428) (lf 9371846795140289593372) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 14630469690) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 675621309442588680) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 1008900880973791243) (lf 999907975236206624) (lf 117108525670547)) (node (lf 101717107957911) (lf 126450682773544) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253867162) (lf 13422477384) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 118758396182536) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 1008911876090232843) (lf 7674728336952530599984) (lf 121506572181645)) (node (lf 1144019320927797406) (lf 1008900880973905964) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6778806339) (lf 9150593983432754987092) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 747674506507845644) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3424633) (lf 118759605043220) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 954848888546983964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819716) (lf 119858981978166) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040911055) (lf 1103496268921569316) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433739) (lf 1026906486276390940) (lf 855768595756744730) (lf 1433739)) (node (lf 11879702695) (lf 1026906483659030556) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 139646433148986) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007707) (lf 693636807732150280) (lf 1007707) (lf 1007707))) (node (node (lf 819742003734659206) (lf 954863182198259723) (lf 891813892295540772) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 14227767336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 1144024264971305032) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 130854232637448) (lf 3440925) (lf 3440925))) (node (node (lf 6375596055) (lf 1106006) (lf 999906881764573252) (lf 6375596055)) (node (lf 4765294659) (lf 900814489246040108) (lf 4765294659) (lf 4765294659)) (node (lf 13134568224772871192612) (lf 1144039658134208598) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211591) (lf 972874285930905612) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 747680004065984534) (lf 13221798021)) (node (lf 25841543503907) (lf 819740899860201500) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449731147) (lf 1144014369366655030) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 1103496269726875696) (lf 1007667) (lf 1007667))) (node (node (lf 5435957257) (lf 109960223064104) (lf 118759605092378) (lf 5435957257)) (node (lf 106114751783085) (lf 9372062967922403770396) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 8043681241621995257920) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388959) (lf 765696601867108360) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50031738740763) (lf 109960223064122) (lf 882806693175001126) (lf 50031738740763)) (node (lf 12953559213) (lf 126450683002920) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424395685918) (lf 123159530176596) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 1071978764487606280) (lf 3326247) (lf 3326247))) (node (node (lf 6510092321) (lf 17046757502) (lf 972886383914434622) (lf 6510092321)) (node (lf 55530236715075) (lf 9150539918246993887276) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007335) (lf 134700240912392) (lf 15504007335) (lf 15504007335)) (node (lf 3244369) (lf 7674521155976508391444) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106507) (lf 85771235426332) (lf 7305658333195195957270) (lf 106507)) (node (lf 59926672416805) (lf 1144000075715264540) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 981890277923356730) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040053) (lf 134704671621200) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 139646432772107) (lf 891809487940616224) (lf 10403094675)) (node (lf 12282388643) (lf 12214255656) (lf 12282388643) (lf 12282388643)) (node (lf 52233044189211) (lf 981890277923536960) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 114354578259976) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 125351036928011) (lf 828759099868315690) (lf 18143888236557)) (node (lf 96114251527134608856891422) (lf 1144050653250650152) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 53332689952801) (lf 125359358771296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326257) (lf 8781316788803793485836) (lf 3326257) (lf 3326257))) (node (node (lf 15235080355) (lf 123151745466379) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 9150620983040286703660) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040039) (lf 1103463281961631756) (lf 2040039) (lf 2040039)) (node (lf 3490139) (lf 747678904554356756) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3260783) (lf 828753600833699860) (lf 1335429)) (node (lf 125355399856260) (lf 1144037459983581280) (lf 125355399856260) (lf 125355399856260)) (node (lf 1477224663142154308) (lf 8486367065097252634678) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 69826438291503) (lf 134701180551200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774704907479523466) (lf 954848892238331932) (lf 8191237156723686408214) (lf 774704907479523466)) (node (lf 1433647) (lf 123155772080156) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 16643981370) (lf 14698569875) (lf 14698569875)) (node (lf 1144050661371723958) (lf 747678904554258440) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 116558702747794) (lf 1116987273641295883) (lf 828753601907441700) (lf 116558702747794)) (node (lf 101717107859607) (lf 954868679756480552) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 126457259802696) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 891806189405683720) (lf 3326223) (lf 3326223))) (node (node (lf 990895282651873420) (lf 1144019867529101376) (lf 972891880533131312) (lf 990895282651873420)) (node (lf 175926223028256) (lf 1144008871808286764) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 9371972926716181774420) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 882782497342226444) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 7305793440084505690132) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1026906483658653724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256455500754599946) (lf 136351656640566) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140203773452463) (lf 134702523793446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695879) (lf 1116978477548142603) (lf 118757590827034) (lf 1695879)) (node (lf 12819226795) (lf 8412697168098940895260) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 1144034160575987770) (lf 121510599237829) (lf 121510599237829)) (node (lf 893021) (lf 765694402843820040) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 100064886964278) (lf 1071957877390688292) (lf 819742003734659206)) (node (lf 136902151184567) (lf 15301640232) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034767) (lf 9150566955237920948296) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 891820483057057800) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 14630469643) (lf 118760544862278) (lf 14966579355)) (node (lf 6644359235) (lf 9150485875051465343020) (lf 6644359235) (lf 6644359235)) (node (lf 15369543845) (lf 8486529214475047567450) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 118759604977676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 85770966892555) (lf 855766396733489174) (lf 319495)) (node (lf 10994466657705893576714) (lf 9150404801462079504412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 9371927874227233570870) (lf 14027448523) (lf 14027448523)) (node (lf 13651140118577370775602) (lf 134703731900490) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11879456909) (lf 9060401192) (lf 792723697592205344) (lf 11879456909)) (node (lf 12953460909) (lf 900814488306286632) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248573974) (lf 9371846814931498893376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204243271902) (lf 891797393312530440) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85232590957989897410068490) (lf 475147) (lf 118759605190694) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 1026940568519524392) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 139652204838996) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 6051198665889813790732) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 116554004594699) (lf 8191246189211708604484) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 1116987273641639980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 134701180551176) (lf 16577781959) (lf 16577781959)) (node (lf 3424597) (lf 6051225691885624573972) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155211) (lf 819740903148535836) (lf 8191120063133374562326) (lf 1155211)) (node (lf 11068532857727317475340) (lf 864776896133988380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 1116998268757737530) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 666609712007053320) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 900814492534374444) (lf 108863999754272) (lf 12013723795)) (node (lf 20669939732) (lf 1008906378532012072) (lf 20669939732) (lf 20669939732)) (node (lf 104576584825608357357895706) (lf 8265123235300205346880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 792723697592205320) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521685) (lf 139647037456442) (lf 999900283755282474) (lf 51129505521685)) (node (lf 106115691372719) (lf 100067101294636) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401323032608) (lf 126459138850916) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3473717) (lf 972859992279531532) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 136348502523990) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 900819985864540214) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876169) (lf 1103472078591655956) (lf 1876169) (lf 1876169)) (node (lf 3318163) (lf 855765297221861396) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 6494019607249497178132) (lf 1597575)) (node (lf 56627600613411) (lf 1144039658738401380) (lf 56627600613411) (lf 56627600613411)) (node (lf 119310502125765) (lf 900819986804178998) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958119) (lf 1103473179177041956) (lf 1958119) (lf 1958119))) (node (node (lf 647179) (lf 981870489734168604) (lf 8191246163922941165590) (lf 647179)) (node (lf 7449485359) (lf 139648446742556) (lf 7449485359) (lf 7449485359)) (node (lf 51132995624981) (lf 1026937269984591930) (lf 51132995624981) (lf 51132995624981)) (node (lf 25233924214) (lf 855765297221763080) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 100059450884107) (lf 828755800930730020) (lf 1237015)) (node (lf 105015642841239) (lf 1026926274868150312) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321749) (lf 8486457146985404858440) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 118759067353096) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 981894678989979720) (lf 936853188446388286) (lf 2214846491)) (node (lf 106115691389105) (lf 8043645201829859950636) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 1026940568519524438) (lf 1859747) (lf 1859747)) (node (lf 3440961) (lf 1071933684510359564) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 972886381095862292) (lf 2483200005)) (node (lf 22542605918217) (lf 7379472334386467536924) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 8412670160794827784246) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1712305) (lf 1103492970520854566) (lf 1712305) (lf 1712305))) (node (node (lf 7600842271574581133446) (lf 94567060045864) (lf 828755800259641370) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 8412724189696705167388) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 1035953265466703930) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1810621) (lf 882787994900283400) (lf 1810621) (lf 1810621))) (node (node (lf 2214764553) (lf 1008906381418037302) (lf 972891879727824932) (lf 2214764553)) (node (lf 16644513974) (lf 116554004594728) (lf 16644513974) (lf 16644513974)) (node (lf 53332690001951) (lf 9150593976835685220424) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326241) (lf 936857579513495560) (lf 3326241) (lf 3326241))) (node (node (lf 2214846493) (lf 15033524320) (lf 118761215950928) (lf 2214846493)) (node (lf 15235326147) (lf 119858310889516) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 8486529217773582450784) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457353) (lf 675621310113693716) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1630343) (lf 109960223064075) (lf 936831191234117654) (lf 1630343)) (node (lf 11611234467) (lf 10469457948) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 8486529194683838267446) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 134704671473726) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 123154362794024) (lf 792724797103849504) (lf 1204243)) (node (lf 1466419) (lf 1008900880973791272) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 123158187999296) (lf 136904298930377) (lf 136904298930377)) (node (lf 1148553160883421374) (lf 999883785980035080) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120407194820755) (lf 116557561364538) (lf 7305793449980110340134) (lf 120407194820755)) (node (lf 69823350956091) (lf 1035951066443415592) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621479630) (lf 15435874390) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391789) (lf 828743704692031500) (lf 3391789) (lf 3391789))) (node (node (lf 6644097059) (lf 981901276328181844) (lf 1071975471724216388) (lf 6644097059)) (node (lf 125908377182341) (lf 9371927868729675431980) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 16443179016) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 828747003763834900) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155085) (lf 85765799510027) (lf 855785094336987158) (lf 1155085)) (node (lf 103915460059301) (lf 9371810766343270563868) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399313) (lf 981894675969933370) (lf 14027399313) (lf 14027399313)) (node (lf 8523800679) (lf 738667307118723080) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 954857688331354156) (lf 130854232637472) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 1144014369366392872) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350219) (lf 9150593972437638709312) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 936838887815544840) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875817996) (lf 12885426187) (lf 855785096081817648) (lf 10478164982626875817996)) (node (lf 140200686117023) (lf 8486322023603420708908) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709890961617) (lf 139653412798566) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408183) (lf 828747003226963980) (lf 3408183) (lf 3408183))) (node (node (lf 3020234789) (lf 1008926169741606923) (lf 3020234789) (lf 3020234789)) (node (lf 98531217821735768226848774) (lf 981884780365168694) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040878283) (lf 134702523645972) (lf 16040878283) (lf 16040878283)) (node (lf 3490145) (lf 118757188173844) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 7305649324896429572116) (lf 286739)) (node (lf 6778298373) (lf 1144034160575987723) (lf 6778298373) (lf 6778298373)) (node (lf 1035941177416278150) (lf 1144014369366425654) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15973761194) (lf 747680009770287126) (lf 15973761194) (lf 15973761194))) (node (node (lf 9887652990688889487364) (lf 900805696441352220) (lf 999900282413105174) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 8265042150715703230492) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1144024264971190330) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 891789696731021320) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704491029) (lf 981879282806915083) (lf 999906875724562464) (lf 5704491029)) (node (lf 11437512780695877238806) (lf 5771837480) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 9371981922920320254016) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 882796790993436680) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 981890280943468608) (lf 1071957878195994672) (lf 103914386186381)) (node (lf 1144019871287656606) (lf 954857684640153644) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123709823844560) (lf 8412697198885266473044) (lf 123709823844560) (lf 123709823844560)) (node (lf 3440955) (lf 7674539165976971395084) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3252619) (lf 882806691967041556) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 864776894657396764) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013061) (lf 9371846809433940754486) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718415) (lf 1103486373316771876) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433745) (lf 1008892087766876188) (lf 747682203089240090) (lf 1433745)) (node (lf 7449468967) (lf 9371900838335818137628) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 123151745466426) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16711884985) (lf 118757188075528) (lf 16711884985) (lf 16711884985))) (node (node (lf 5838921751) (lf 12214919222) (lf 972874287541518372) (lf 5838921751)) (node (lf 135801968320663) (lf 1008916274136809512) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 1026930672914841672) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 114361557975048) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 1144024265575612488) (lf 909834889216999492) (lf 4228112411)) (node (lf 106115624272048) (lf 9371810775139363586092) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603340847750594628) (lf 1117015860944044118) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3227973) (lf 7453250294686092181516) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 7010456384819777716246) (lf 13221601413)) (node (lf 1333091880732508168) (lf 819740897981153308) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449747535) (lf 1008906378532274230) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 1103489672657010736) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 3892641803) (lf 882806692369694746) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 9371972895929856196636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641470535) (lf 109964048269376) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902529086) (lf 999881586956746760) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 1144014369970962486) (lf 7305703377987562766374) (lf 1269787)) (node (lf 11585104751532957909018) (lf 119852807929896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364418591) (lf 9372062992111659581512) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227943) (lf 999913472794427400) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777233) (lf 16643981323) (lf 7674728344649111994430) (lf 53328528777233)) (node (lf 15235375299) (lf 139649520484396) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 9372063008604333998182) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342667) (lf 7010438369321756573716) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899282953) (lf 139647037456395) (lf 972867689532129302) (lf 4899282953)) (node (lf 26941055131661) (lf 1026906483658801180) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 12885426234) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 134704671539270) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 136348502523944) (lf 101166478606368) (lf 5570224147)) (node (lf 3959873587) (lf 100059450884136) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007624) (lf 954868679890862144) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293443) (lf 107756703186952) (lf 3293443) (lf 3293443))) (node (node (lf 981871590588432522) (lf 119856096297018) (lf 8191246172719034187814) (lf 981871590588432522)) (node (lf 69823216705583) (lf 1144039658134208552) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 126458467762266) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 7674512144379207122956) (lf 3244337) (lf 3244337))) (node (node (lf 15235063971) (lf 119855827861590) (lf 999917878491463760) (lf 15235063971)) (node (lf 1026937276495052932) (lf 8486529189186280128556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 134704133701640) (lf 1892581) (lf 1892581)) (node (lf 3359067) (lf 972862191839690772) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 8191093040436098662420) (lf 1106053)) (node (lf 94569074278532) (lf 1117015860944044043) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 864791189785149494) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 1103489670912180246) (lf 7315693613) (lf 7315693613))) (node (node (lf 6346382602072256233604) (lf 10470121500) (lf 7305793441184017317910) (lf 6346382602072256233604)) (node (lf 846773498580123788) (lf 116558702215196) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916739) (lf 15033172026) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 693635708220506120) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670533) (lf 1008900883859898412) (lf 118761215098912) (lf 117108525670533)) (node (lf 105015777091751) (lf 136347495383080) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253801626) (lf 119860189937736) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 792726996127137800) (lf 3244303) (lf 3244303))) (node (node (lf 846763051944411276) (lf 1026926277217255488) (lf 972885283463266352) (lf 846763051944411276)) (node (lf 1581121) (lf 1026915279751823404) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 9371954912317672259668) (lf 15504023779) (lf 15504023779)) (node (lf 3211583) (lf 765688905285763084) (lf 3211583) (lf 3211583)))) (node (node (node (lf 872488965) (lf 3449251) (lf 999900282278887444) (lf 872488965)) (node (lf 100617059360931) (lf 85767678656540) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 134704671260708) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695883) (lf 1035913685262712860) (lf 882790193923620890) (lf 1695883)) (node (lf 12819243183) (lf 1116978477548617756) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785989) (lf 1008926169741606970) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007675) (lf 82465519747080) (lf 1007675) (lf 1007675))) (node (node (lf 86871553228934) (lf 954863185889493046) (lf 936849888569327652) (lf 86871553228934)) (node (lf 9076626847213796245654) (lf 704552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008927827197329564) (lf 8265123239698251857992) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3490077) (lf 891817184522125320) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 704523) (lf 1071964475802632260) (lf 6375858207)) (node (lf 5033730115) (lf 8043681230626878980140) (lf 5033730115) (lf 5033730115)) (node (lf 1603340847750348836) (lf 1144050653250650198) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3227975) (lf 855785093665898508) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3441023) (lf 765694402843901974) (lf 1105927)) (node (lf 32438747504683) (lf 8043600157037493141532) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 8265123229802647207990) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 134704671359024) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1105960) (lf 999900282681540634) (lf 3288604689)) (node (lf 11879702701) (lf 819749693805658152) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 8265042170506912530496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310388927) (lf 101165404733448) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85231410240267290920763402) (lf 109955995090955) (lf 891813892429758502) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 136347495612456) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 125358553464916) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408169) (lf 5534689831825006821388) (lf 3408169) (lf 3408169))) (node (node (lf 53330676293649) (lf 17046683659) (lf 972891881472655422) (lf 53330676293649)) (node (lf 55531042054213) (lf 9371900847131911159852) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 82471626653704) (lf 16577847527) (lf 16577847527)) (node (lf 3342673) (lf 972859992816402452) (lf 3342673) (lf 3342673)))) (node (node (node (lf 221195) (lf 774704906874748956) (lf 972868789043773462) (lf 221195)) (node (lf 59926672416781) (lf 7379562406379015110684) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502259728) (lf 1008911876090232890) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007269) (lf 1103503968455868496) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 819749699509993516) (lf 118759067353120) (lf 12013707411)) (node (lf 12282388627) (lf 954863182198259752) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1026926274868330560) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 14495776776) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 126452897726522) (lf 972874287944171562) (lf 15944730714125)) (node (lf 96114251527134608856825886) (lf 819749694074175532) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457348688) (lf 126458870415456) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375413) (lf 5682272791614206427148) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 123154631229526) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 9371981911925203976236) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892553) (lf 134702523580428) (lf 1892553) (lf 1892553)) (node (lf 3539291) (lf 765693303332274196) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 7674593213570546450452) (lf 1597573)) (node (lf 1026915284114751620) (lf 1035953267681312868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477220814650114056) (lf 9150449851752004452406) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1648378493358686254) (lf 16443179040) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 774704907278172292) (lf 85770967367708) (lf 8781532967083465801750) (lf 774704907278172292)) (node (lf 3288719403) (lf 125354795368476) (lf 3288719403) (lf 3288719403)) (node (lf 981901281160872082) (lf 17046683706) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 765693303332175880) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 1144008872412823596) (lf 7305658340891777351716) (lf 116558232961156)) (node (lf 135802102669479) (lf 105558888153128) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 136352864600136) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 101166881308680) (lf 3227927) (lf 3227927))) (node (node (lf 8117414155484147122316) (lf 1144019866924613643) (lf 999917876343980080) (lf 8117414155484147122316)) (node (lf 175926222913568) (lf 7379562415175108132908) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892579) (lf 9371981933915436531796) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 891789696731185164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 7674728321559367811092) (lf 1409392645)) (node (lf 1035927981531652230) (lf 1035913683047612444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198019) (lf 139650191573046) (lf 13893198019) (lf 13893198019)) (node (lf 1958097) (lf 101166210834470) (lf 1958097) (lf 1958097))) (node (node (lf 1433759) (lf 1144000076319801372) (lf 828752501724708890) (lf 1433759)) (node (lf 16040452267) (lf 8486484144393913319452) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237781) (lf 1026943867054456890) (lf 121510599237781) (lf 121510599237781)) (node (lf 208915397443676) (lf 792716001010696200) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 2214780949) (lf 981884783385329718) (lf 972881984123027492) (lf 2214780949)) (node (lf 12886417590) (lf 15435874344) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701915) (lf 9371927884122838220872) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 936856480001851400) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 14630871130) (lf 999907981276201030) (lf 12819095703)) (node (lf 13356277955) (lf 9371846803936382615596) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 9150612001129799385178) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375433) (lf 999900281742016524) (lf 3375433) (lf 3375433)))) (node (node (node (lf 581639) (lf 9060024331) (lf 882787994900365334) (lf 581639)) (node (lf 10994520702001000833034) (lf 9371765730346996776988) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027448519) (lf 8412724203990356328502) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 134704134553680) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 5771689995) (lf 101166075904032) (lf 14026940557)) (node (lf 11879686289) (lf 11543085096) (lf 11879686289) (lf 11879686289)) (node (lf 123709622493385) (lf 116561118134336) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204243271870) (lf 909811792090447880) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 87421711769747) (lf 1138746) (lf 999900283486847014) (lf 87421711769747)) (node (lf 35738356244535) (lf 1117012562409111592) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862815) (lf 14630469718) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 6124985642184786214924) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 116557561380948) (lf 972891881875308612) (lf 2885984291)) (node (lf 125908377182403) (lf 1144008871808516140) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781927) (lf 134701314785288) (lf 16577781927) (lf 16577781927)) (node (lf 3473749) (lf 6125012668180596998164) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1269899) (lf 819740897712504843) (lf 828759098526138390) (lf 1269899)) (node (lf 97318390292645) (lf 8412580074508629049372) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448521) (lf 13422362682) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 675616911396012040) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 11543863340) (lf 114361557975072) (lf 14161207443)) (node (lf 169328146415636) (lf 1026920777309929512) (lf 169328146415636) (lf 169328146415636)) (node (lf 104576584816600607743361050) (lf 8412697187890150195264) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 101166075904008) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521677) (lf 139646432919563) (lf 972881984525680682) (lf 51129505521677)) (node (lf 106115691372703) (lf 7822239236948668891180) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025212121) (lf 136354743648356) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506485) (lf 6051225687487578062860) (lf 3506485) (lf 3506485))) (node (node (lf 2751766563) (lf 136347495612427) (lf 2751766563) (lf 2751766563)) (node (lf 56630687948871) (lf 12214288438) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711983305) (lf 1103473178103300116) (lf 16711983305) (lf 16711983305)) (node (lf 3375457) (lf 882786895388737556) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 828755799856988180) (lf 1204363)) (node (lf 56628003282983) (lf 1117019160485757030) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 8043681236124437119030) (lf 13490512069) (lf 13490512069)) (node (lf 2089199) (lf 1103475378200330276) (lf 2089199) (lf 2089199))) (node (node (lf 81605370723245044590002182) (lf 981870486713761803) (lf 972891878788300822) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8043735265026314502172) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 1035944469373550650) (lf 46734814781461) (lf 46734814781461)) (node (lf 3080313) (lf 882786895388639240) (lf 3080313) (lf 3080313))) (node (node (lf 3691175955) (lf 100064886734902) (lf 972870989006585892) (lf 3691175955)) (node (lf 100617327796375) (lf 1144019866924613672) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 9150539933640156676168) (lf 6510321693) (lf 6510321693)) (node (lf 3162395) (lf 104465953177608) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 1008916276754251848) (lf 118760007991358) (lf 2214846487)) (node (lf 106115557171377) (lf 8265006130714777223212) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 1035947767908483158) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 828752500785184780) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 972891878654083092) (lf 4630683653)) (node (lf 26940786663433) (lf 94568469331996) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 8486457137089800208438) (lf 1695823) (lf 1695823)) (node (lf 15973613744) (lf 1103496269055787046) (lf 15973613744) (lf 15973613744))) (node (node (lf 1187857) (lf 94560953106443) (lf 7305676349792728727578) (lf 1187857)) (node (lf 1450033) (lf 8486511165991677591580) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 1144039658134208570) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376365244) (lf 891795194289242120) (lf 16376365244) (lf 16376365244))) (node (node (lf 153933775552532) (lf 1026920779659116598) (lf 999917875538673700) (lf 153933775552532)) (node (lf 136352328261814) (lf 981901273039798312) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701903) (lf 9371954905720602493000) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 118760543928328) (lf 3227941) (lf 3227941))) (node (node (lf 6509830175) (lf 15301959780) (lf 999913478834339920) (lf 6509830175)) (node (lf 13624729795) (lf 123156845821996) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 9371972933313251541088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 6051207677487115059220) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2751537157) (lf 9060401163) (lf 118757322391574) (lf 2751537157)) (node (lf 11745452195) (lf 954848888547131420) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 9371972910223507357750) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1103490773510832196) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 123151745089547) (lf 101166210138144) (lf 1812111379)) (node (lf 450611) (lf 1026915279751708712) (lf 450611) (lf 450611)) (node (lf 1117015867454554312) (lf 125357211287616) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162371) (lf 90162369658888) (lf 3162371) (lf 3162371))) (node (node (lf 711654513434574986) (lf 9060401210) (lf 7674728331454972461094) (lf 711654513434574986)) (node (lf 69823350956087) (lf 1117015860944044072) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 16643981398) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440941) (lf 7010429357724455305228) (lf 3440941) (lf 3440941))) (node (node (lf 3422904355) (lf 1008922874092453972) (lf 972891882009526342) (lf 3422904355)) (node (lf 1026937276696404162) (lf 8412724198492798189612) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805726941383) (lf 134702925594632) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408215) (lf 7010456383720266088468) (lf 3408215) (lf 3408215)))) (node (node (node (lf 24740957921293) (lf 85771235573788) (lf 882806692101259286) (lf 24740957921293)) (node (lf 95119232770189) (lf 109961632350236) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 1008916274136809530) (lf 15101206673) (lf 15101206673)) (node (lf 8523800663) (lf 765688905285599240) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 94567060389932) (lf 118760006991904) (lf 1220629)) (node (lf 34638307581975) (lf 105557411708968) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 9371954901322555981888) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 118758261948424) (lf 3178765) (lf 3178765))) (node (node (lf 10478164980977407000588) (lf 954868683179196480) (lf 882806693846089776) (lf 10478164980977407000588)) (node (lf 140200551833775) (lf 9371765739143089799212) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013431976714764496) (lf 139654620758136) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424567) (lf 7010456379322219577356) (lf 3424567) (lf 3424567))) (node (node (lf 55528357437477) (lf 1008926172627337306) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 1008906378532044854) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040878251) (lf 134704671129620) (lf 16040878251) (lf 16040878251)) (node (lf 3514795) (lf 999880487445200916) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548883) (lf 3457381) (lf 7453223277486374420500) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1144034161448697946) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 7379562420672666271798) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973564586) (lf 134702523662358) (lf 15973564586) (lf 15973564586))) (node (node (lf 95117487743109) (lf 900805696709787676) (lf 1071957876451164182) (lf 95117487743109)) (node (lf 103915460010125) (lf 8412616103305648078876) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 14227767354) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 936825693675814920) (lf 17114800375) (lf 17114800375))) (node (node (lf 696341) (lf 981879286095626284) (lf 936857579513495584) (lf 696341)) (node (lf 105015777091763) (lf 119852807700520) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410684874907) (lf 9372062987713613070400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 891803990382395400) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 981890277923356683) (lf 972881984928333872) (lf 121506572230797)) (node (lf 1144019871287591070) (lf 94563771826220) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859683) (lf 9150566961834990714964) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 972862191302819852) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3375481) (lf 891813891221798932) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 900805692213231644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 116560447045686) (lf 14027399365) (lf 14027399365)) (node (lf 17114718383) (lf 1103489671851704356) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695889) (lf 1026906483658555399) (lf 765696601867157530) (lf 1695889)) (node (lf 7449600047) (lf 981870486714236956) (lf 7449600047) (lf 7449600047)) (node (lf 12544200348022960848916) (lf 125351037157434) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1121531563521802424) (lf 999880487445102600) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517546408279781031942) (lf 12214951990) (lf 855785095276511268) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 1026930672914726952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 1035937872303800392) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 14497021960) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 14227767307) (lf 936856486981271620) (lf 6375596059)) (node (lf 106115490054320) (lf 109962706092076) (lf 106115490054320) (lf 106115490054320)) (node (lf 1603340847750594596) (lf 1144037459110920278) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3342661) (lf 972870987395973132) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 972862191973908502) (lf 11074183301)) (node (lf 1333091880732491784) (lf 7084369465202851627036) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5302214727) (lf 1026920777310191670) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 1103490772168654896) (lf 1007715) (lf 1007715))) (node (node (lf 2214731785) (lf 105562176487464) (lf 891813891624452122) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 9150620974244193681436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 7822320312737077985344) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902398014) (lf 84664543035400) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 32437539397651) (lf 105562176487482) (lf 972874287675736102) (lf 32437539397651)) (node (lf 11585104751532957843482) (lf 123151745466408) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105784551419033653416149022) (lf 14227783764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 122060286967816) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 16644137080) (lf 972885284402790462) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 8412670155297269645356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911075) (lf 134700106678280) (lf 16040911075) (lf 16040911075)) (node (lf 3178833) (lf 7231799298206673846292) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605864921497911300) (lf 85770966990876) (lf 828753600967917590) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 1035913683047759900) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 954868679756480570) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 1103503967784779846) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 136347495235595) (lf 891806189405683744) (lf 3422773267)) (node (lf 3959840803) (lf 864791188308672552) (lf 3959840803) (lf 3959840803)) (node (lf 1117015867454554312) (lf 8486457142587358347328) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 108856349032456) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 123151745236999) (lf 972891879862042662) (lf 1286173)) (node (lf 69823216705567) (lf 1117019159478976552) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690051153) (lf 136354072559706) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260721) (lf 972858892767887372) (lf 3260721) (lf 3260721))) (node (node (lf 11476983971) (lf 119856096297046) (lf 1071975472529522768) (lf 11476983971)) (node (lf 1026937276696404100) (lf 9150611975841031946284) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16711999717) (lf 16443441160) (lf 16711999717) (lf 16711999717)) (node (lf 3391835) (lf 8191048004439824875540) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 8781388850795878055956) (lf 1138821)) (node (lf 125355869642914) (lf 1144037459715145824) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 8265006136212335362102) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 134704671146006) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 954848891969896476) (lf 7674728322658879438870) (lf 702640716170477700)) (node (lf 846771849111306380) (lf 10469687324) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 15301640250) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 81366008102920) (lf 17114783927) (lf 17114783927))) (node (node (lf 85771907383428) (lf 1026915282100977708) (lf 122060286967840) (lf 85771907383428)) (node (lf 105015777091735) (lf 139646432919592) (lf 105015777091735) (lf 105015777091735)) (node (lf 990912328639266970) (lf 123158724870216) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 101166478606344) (lf 3260687) (lf 3260687))) (node (node (lf 990878240020267148) (lf 1035933476472012864) (lf 7674737344151785357360) (lf 990878240020267148)) (node (lf 35738356162593) (lf 1035922479140782124) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876195) (lf 8486529211176512684116) (lf 1876195) (lf 1876195)) (node (lf 3244351) (lf 101164465258508) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 972881983049285652) (lf 1409359877)) (node (lf 819750800901554310) (lf 981870486713860124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 125356540198966) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718383) (lf 1103503965503078436) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302663) (lf 1035913685531148316) (lf 891797393312579610) (lf 1302663)) (node (lf 16040468655) (lf 1144000075715493916) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785941) (lf 1026940568519524410) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007725) (lf 738672804676943880) (lf 1007725) (lf 1007725))) (node (node (lf 100065692762246) (lf 100064618528822) (lf 118759605174308) (lf 100065692762246)) (node (lf 9076653869361651826838) (lf 14630469672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 8412697192288196706376) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 936853181466918920) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 1138774) (lf 909835988728627270) (lf 10671579287)) (node (lf 5033746499) (lf 8265042159511796252716) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 8412724223781565628506) (lf 15369789637) (lf 15369789637)) (node (lf 3260743) (lf 882806691430170636) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 3506559) (lf 792716001010778134) (lf 73735)) (node (lf 32438613270563) (lf 8264961085922410414108) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731143) (lf 8412697182392592056374) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 1103503966308384816) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 116557292929064) (lf 972886381498515482) (lf 5436088337)) (node (lf 12953460911) (lf 94561892663336) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248672278) (lf 8412616123096857378880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310257855) (lf 855768595756695560) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85232590831888008332066826) (lf 475143) (lf 909828290939273254) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 139646433148968) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862875) (lf 126458065109076) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424553) (lf 5682263784414951669772) (lf 3424553) (lf 3424553))) (node (node (lf 87046201075363972919820304) (lf 17046790270) (lf 999917877283504190) (lf 87046201075363972919820304)) (node (lf 11953868501719538221060) (lf 981879282807259180) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911047) (lf 134700509380616) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 8191029990041315360788) (lf 3375445) (lf 3375445)))) (node (node (node (lf 352267) (lf 774704900767711243) (lf 8191102048734865047574) (lf 352267)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513254010252492816) (lf 1026926274868150330) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007253) (lf 134705074339934) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 94561892663307) (lf 104465953177632) (lf 14161191059)) (node (lf 100067571941522) (lf 100061329932328) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825608357357961290) (lf 1035933474257289280) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 122052099178504) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069845) (lf 136348502523962) (lf 855785095679164458) (lf 51129237069845)) (node (lf 96114251527134608588390430) (lf 7084369473998944649260) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457348640) (lf 136354475212896) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391797) (lf 675616912067182604) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 125351037157387) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 9372062976718496792620) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999689) (lf 1103464382010146836) (lf 16711999689) (lf 16711999689)) (node (lf 3162463) (lf 792714901499150356) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 972868788909555732) (lf 1204359)) (node (lf 125355869642884) (lf 1117018060974129252) (lf 125355869642884) (lf 125355869642884)) (node (lf 1477224663142137864) (lf 9371810780636921724982) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13503584176538181550126) (lf 134703462531104) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 253969) (lf 85767678558219) (lf 7674737329858134196246) (lf 253969)) (node (lf 3288719399) (lf 126454307012636) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 116554004594746) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 792714901499052040) (lf 25233924214) (lf 25233924214))) (node (node (lf 954848892909928580) (lf 1144008871808172043) (lf 972868789983297572) (lf 954848892909928580)) (node (lf 135802102669463) (lf 981890277923356712) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 139651399532616) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 891809487940616200) (lf 3408153) (lf 3408153))) (node (node (lf 990895282651824268) (lf 954873081225707592) (lf 882809992917844030) (lf 990895282651824268)) (node (lf 106115691421881) (lf 105564659515436) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 9372062998708729348180) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 936825693675978764) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 972885281584218132) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1116978477548240924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 954863182332723254) (lf 14698537163) (lf 14698537163)) (node (lf 1958065) (lf 1103489671985922086) (lf 1958065) (lf 1958065))) (node (node (lf 1695903) (lf 1144000075715018763) (lf 6272640667264605274138) (lf 1695903)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 1117015860944044090) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 101165136265224) (lf 2007261) (lf 2007261))) (node (node (lf 1543675913) (lf 981884783653765174) (lf 972886382169604132) (lf 1543675913)) (node (lf 136352328261814) (lf 16643981352) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001999) (lf 8412724213885960978504) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277089) (lf 118760409694216) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 15033491552) (lf 1071965575314260038) (lf 14966579351)) (node (lf 13624713411) (lf 116559775957036) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 9371972930014716657754) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 972886380558991372) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1237127) (lf 100064618266635) (lf 891795194289324054) (lf 1237127)) (node (lf 10994520702000933650442) (lf 864776894657544220) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 8486511180285328752694) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 16443441336) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 9328836648) (lf 891802890870751264) (lf 14027202705)) (node (lf 12953460881) (lf 94563771711528) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930389) (lf 12885606464) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243140798) (lf 936833390257324040) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407194837147) (lf 116557292929082) (lf 1071957877524906022) (lf 120407194837147)) (node (lf 35738356244527) (lf 1144034160575987752) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202699612367) (lf 15033172054) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 6272559594774731063308) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 981901276059746388) (lf 8191291225207982391364) (lf 2886000675)) (node (lf 125908377215173) (lf 8412697176895033917484) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 134701583253512) (lf 15503777959) (lf 15503777959)) (node (lf 3490133) (lf 6272586620770541846548) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1400971) (lf 819740903416971292) (lf 972874286601994262) (lf 1400971)) (node (lf 103915728511147) (lf 8486367050803601473564) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206735) (lf 954873077803057210) (lf 15101206735) (lf 15101206735)) (node (lf 8121147479) (lf 693631310173929480) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 954857688062918700) (lf 14497021984) (lf 12013756563)) (node (lf 20669825044) (lf 1035927976698888232) (lf 20669825044) (lf 20669825044)) (node (lf 104576584825607806998102042) (lf 9371927879724791709760) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 882795691481792520) (lf 3227913) (lf 3227913))) (node (node (lf 10477894764999764770828) (lf 900825487650652224) (lf 972886382572257322) (lf 10477894764999764770828)) (node (lf 140200686117047) (lf 819749695953223724) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025212113) (lf 139653278580836) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522869) (lf 6125012663782550487052) (lf 3522869) (lf 3522869))) (node (node (lf 3020202019) (lf 139647037456470) (lf 3020202019) (lf 3020202019)) (node (lf 98530627489893313900199942) (lf 954863182198292534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040009) (lf 1103475377126588436) (lf 2040009) (lf 2040009)) (node (lf 3408225) (lf 891794094777696276) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3391859) (lf 828759098391920660) (lf 1335435)) (node (lf 56628540153895) (lf 1144040758250029158) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013063) (lf 8412616117599299239990) (lf 119311039013063) (lf 119311039013063)) (node (lf 1958095) (lf 1103478676735262756) (lf 1958095) (lf 1958095))) (node (node (lf 1187979) (lf 981870490002604060) (lf 999917874599149590) (lf 1187979)) (node (lf 4228243499) (lf 8412670146501176623132) (lf 4228243499) (lf 4228243499)) (node (lf 51132995510293) (lf 1117009263874179130) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130777) (lf 891794094777597960) (lf 16712130777) (lf 16712130777))) (node (node (lf 5838659603) (lf 864791193073483830) (lf 828759099465662500) (lf 5838659603)) (node (lf 105015642742935) (lf 13422362664) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 9371900862525073948744) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 107764488110088) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 1026930675263766600) (lf 999903583229689918) (lf 4228128799)) (node (lf 869299194305118384) (lf 8412580083304722071596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162520133) (lf 1117012562409111638) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522881) (lf 972867688861040652) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 999917874464931860) (lf 4630814725)) (node (lf 26940786647049) (lf 7822194192156302082076) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 9150539923744552026166) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 134704671277094) (lf 1007735) (lf 1007735))) (node (node (lf 1140957193) (lf 94567328481320) (lf 7453250302382673575962) (lf 1140957193)) (node (lf 35737416622121) (lf 9150593952646429409308) (lf 35737416622121) (lf 35737416622121)) (node (lf 9002984002601856041108) (lf 1117019159478976570) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 909809593067159560) (lf 2089087) (lf 2089087))) (node (node (lf 153933104447496) (lf 1026920779927552054) (lf 828755801064947750) (lf 153933104447496)) (node (lf 16644571321) (lf 1026937269984591912) (lf 16644571321) (lf 16644571321)) (node (lf 52232909938767) (lf 9150611991234194735176) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 999907975236206600) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 15436144742) (lf 1071971072872398928) (lf 4362346525)) (node (lf 14161600707) (lf 125355869110316) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 9371981940512506298464) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 6272568606372032331796) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4899020805) (lf 119856096296967) (lf 999881586956828694) (lf 4899020805)) (node (lf 783720904639398026) (lf 85767678803996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 9371981917422762115126) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1103496271069052996) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 125353386082344) (lf 891803990382395424) (lf 5570207763)) (node (lf 483379) (lf 1035922479140667432) (lf 483379) (lf 483379)) (node (lf 123159866671304) (lf 126456722931776) (lf 123159866671304) (lf 123159866671304)) (node (lf 3187075) (lf 91262015504392) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 5771837451) (lf 972885282792177702) (lf 8043492070650799079562)) (node (lf 69823350956079) (lf 1144037459110920232) (lf 69823350956079) (lf 69823350956079)) (node (lf 1144037465621479582) (lf 17046683734) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3457325) (lf 7231790286609372577804) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 1035944471588290644) (lf 8191291226307494019142) (lf 11208532131)) (node (lf 954873085387358340) (lf 8486511174787770613804) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143297191) (lf 134703328296968) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 7231817312605183361044) (lf 3424599) (lf 3424599)))) (node (node (node (lf 24740957888517) (lf 864776899422322716) (lf 891813891356016662) (lf 24740957888517)) (node (lf 103915460059277) (lf 7822320292945868685340) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322158224) (lf 1026930672914726970) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 792710503452475400) (lf 8523800631) (lf 8523800631))) (node (node (lf 172051) (lf 94563771711499) (lf 891820483057057824) (lf 172051)) (node (lf 65424633159703) (lf 109955995090984) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 8486529200181396406336) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 999889283538255880) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875768844) (lf 954868679756480523) (lf 891813893100847152) (lf 10478164982626875768844)) (node (lf 140200551833759) (lf 864785690750566444) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958095064) (lf 981901273039814740) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522871) (lf 7231817308207136849932) (lf 3522871) (lf 3522871))) (node (node (lf 2751766533) (lf 1035947770123173978) (lf 2751766533) (lf 2751766533)) (node (lf 927851487757353094) (lf 1026920777309962294) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040681643) (lf 134700240994326) (lf 16040681643) (lf 16040681643)) (node (lf 3539297) (lf 6125057704176870785044) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p36196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b3c1ad8ae2901f174411847a98f521bca164c04f05911f0602c842126791c2e40f880e885f0a6404e83af0e1620dc3e0842e845308a404e534f853a4aa29a6c8370f814d2e03b82a901751c26027809d0e1220d437980670002085a9a4c2d501754d1e02583e0a68b0c7c1c5446d882211b29a1c4570ac54d0623285628e2300b40424617813a1c443f988170c2d0b2611e82c9255149ee04e927b0e111c36386809ca55b4ab404e533f81aa0a42386c70d0dee019a99ec5d708091c4e389809ca67712dc273408f814602a4047520b8ad6482a99cc70901394cc6360838f09da33da10bc217044d488e998809c8593488c164481f907a207c329470581021c143a4533786b62b92655c12519554cd6023810ea6670b4c1d147658dee1d92374c38f059108a63748228a6631c3c3c8c8150f214ad6005809d256a1b823acc7f30eb14cbe074932c825f015c097532d80ae06dc0965327834a01b499347a5904a1e92995c1e105191ece3ca87b2a65310a4271532786d205343c987f30e494c969769281a5024b8a373c6e701394c8e021827d26430784106531f8e16027295bc341013a4adc0a6520b813a11cc9058708a63b01d406d8162a637034c16c531987360cc298bc1df25794c5634a833a8257015c0da812aa6271a5419f425186820942988c515090e14c4278530f8a6236f2986c2ad070d090697682410ea220ba930c2c107291d3e930874ea6170d6c1c8530990961e0e41e87828eaf20543ab53078bca084a941c2df25054c1616f82f30eee1e8441992eca6071a9419f53018f9a1e5438343ff80b611541da83fea5ff1d64382c7f30e094bf6415879a8dcb1fcc37252fb855608ba97cc69925ef1ad4414883d10754bd63b9875190361d42951d2a3039d4bce02b80e9025d4bc62428517251d1bb637687d6a5df48d42b752ed8ce61a623f3c83d0fcd20ae416882aa5d71c4404e52e988f21612973d28125c91f8e3f187fd109d1f4641e87d0a5cb04d4179526d85be0bca3c0c39124da1e02363c67d0a721b1a971c2df05e14b860d8838a908f21244239284a5b30b7c96c474780a61c3c3a3809d0c2208aa96fc2530ea7027495a8752a5bb20943a252db836a0c3c09846f7904a1bda098c05702614b06028809d2582049a96cc2f124ba0d1296bc8490f014b5605b838aa5a70bc4962d2810d31024603980908dff4b1437f52d18ea64b1696282c4a59f20dc37f52a5a54a0b12901c6530d6a480c40e46f18de21b1a957c653255e2002964c06f00a6075c9648253257f1d0c3a0c8370ea51ba695f87448dcf1c2441a86fc8dbf1ecc04e86e90e25000e3a087490dbe1b9c37987b100054b36386809c8007000c03347ad904a1eb2965c7490fe61ec2964c1d7044d4b1e04082c30dfe4b1641b8762a58701e422980ba8e2b209438a52c18e2a4afe412870c858f027438882c70ed31b9c3b4400380060fe295ec2b700b20c3411752bb902a1c8a95cc073011d1c7e41b871e8f5320d43d452b78e3e4ad641b870aa55b4ab438852a3813a4a8c398416180ea0582959c0a305b14ac6074812aa55f212440e52ad844a4aae3738748842f1d2404e86e70e21083e1078013042d4aa60eb8224a54f0b0c952c09d0ec24a8e41a8708a543028c052838aa53f12dc08a529d8a5e16028fdd1fb0d2d4a6e02d83b508054a6600a9297804e0832378c8470de220e641c86b482cb01d40b251fd8ce647f21c2c4610af90e0e1c280b507054a5605b83868eff188c36a46ef8dde1dfa92ed25d0f014a4e0f481eb0cd14a4610f906ca51f128c946c7d70d361bb63768830a51714740e0856ea51319d434b5287829205e2942c67324c5492e9258780a5070bcc940c8290edf20f43b746eb8dd620ac34b527f90561bac3cd8390a4fb209c34d527b8dbe1f1c23752798d020fc4266527788ce18f293ac1b9070e49ce05c8560a4e31a2c33583330d4d49be90b8028a4db1bc43cb526b8cfe1b1a934c1cb0725499e3cb877990921de2932c1c70725498e35486c68ee31dc41c992618dd61e6a92fc84724bb21243b6521985e61ad490c8770a4b704941815259843e0c02410c8210ca5495e39587d3905a1f4a3f2c7e510921c9a92ac6870da9494e3ba81430e371bb438d525180ca3b0a927c3f100ca3c82926c8490fc9492e42488268efb1bac3be8302a4931f3c3edc8490fb5491e3959245905a1dc2921c2d7059e02ea920c685247f0494267523d869a1af291dc2b304bd48e634b92378ada48d6415882d0ff148ce24184a0a463004401283dea45f01241f3522d83c209ec12f522b81da043a904c3bd241148a6074810ea44f043c0118212a44b0b14911c741106a1d82910c0a3014e157290fc34b0d79487602d83fe8ba717242e98668a4371ad44029219905a20fa90bc1e303ca19a290ac05b08b60ffa909c6870ab5484623280baa41f03bc24a47ef906a1fba906c66b0d0e1a9a905c8350f8d482603c845b0875157e03c83b72411156e2af80b70ab54826229843aa40f1ad41c8883b107a1e62902c34f0d79480e4248838a403079c12f51ff8d32169c4148803907a200a8fec6990d8a47ee41391f99092211a8fbc6770d3547d607c815ea3e719e434d51f1891a123c01451ef8d5a0b941aa8342a3db079c1588236a3d714543558531090e13ba8f4c3f10825) (ReplayFast.packedGroup 6 0x50ae24584c0a8530d6c1a3542783e60bc2a12c5390add508e1eb84c2a8430b741ae8302a83f505ca0ec785248a49b2a0dc65105e550662c78602a82f01b403793f0a82b14d4279541385660e1aa08c82b0946190c34d540f839615caa06d40d05e54fbe28e93eea81b191434d540b891614229a4c2cd269150269f5863ca7d3145c9f454078c4e189405d847d0b01501631380baa8074bf41c95401890e13da9ffc10902f94ff61a98392a7f74b5c39353f98d6a18fc34d53f785a618f29fac35327e7187436a53f185be0d229f7c06d00d6071c0bd53eda6221bae37587e8a7d7115c23e80baa7d3121427a52e185664b829f3c0110419106e1da841b24391c2e38585c2a7cb011495c53e386820dc29f0c04704251ea61fc87a900cd4f7e3368212a7bb165430153db8a52065a9ecd19127af10348c653d5835e03c40ae51f58a0647d29e9c5b307c20f94214852309794f460ae816101f21422379c6f300cd4f3e0228090a79b06d409653658b364d922eec4570ac117662ec85dd0cd10a1614286bca79714ac35e53c98d1e1b4a1e0c3c1077e19a295bc06f053e4ada3a9c06f053e0d043a953c788aa10029e2c1150a56064a9e1c8150fd213ba9e0c02d27394efe02b81b501754ef640d93bb8046043a9dcc39d0d794ede17c8130a76b1f3423953b38be20cfa9d8c04101214ebe31686d2a75b06d4156839b061e0e029d5c61d0c0d4ea605c847ea74f06e41c053a5869e0a3a06bc2ad0372035a908c1b924211d560ea82530eaa081a9d1c3ab07ed4e8630f80ba8e971e543a5539f825a009490e539d81064b3c399539b86460c6c334539988c2101a908c2bb24214e5e2308404a72b163c3045393876a4e46230921ca59700b405f92caa71f0b7c1a1538d84ca4b2a9c5c45524394e26178876f0f320e429c3c5cf080d4e1614386bca70717c41075381876a48729bfc02707c14df633586bca6f70344913536ba6d60e029bcc3b5080d4dde00c820ca6eb010c95c5373a42e08529b8c6f700cd4dbe23183b508014db6371876ca6d70aec36953698da20aec1c4536780460852913c295244d4d8e204847ea6af06d4098535381aa4ae2915c82d2456043c2d880ef0cd20c44350833aa67316cc10752d981aa0242968c04101294b2e04092ff04a549ae14a926a87770eec1dc8668a5931de43b652c7852a098c935c1d5244f4b4412947558e7a1d5241dc0c3006e09a441d51fd81d204b2424c81d248a4b8a422c4230809210e2049362865f1bfc0404327864e19841974841a5960fe241ec1ad0a7d20ee03592c68e0b01ac382483780d64d5a41ac06b26a5085e02982168453014c11446f18d521bc23a3c2a50e8d0b2614b82c880070154001425180de0942236c0cb08d91ba614c86e8905b011c913471180d61c42412c29d2591208635692d89037011c10648198d5247f240bc6a924d5019e027806689ef1aac27b44f38d5613ca277c6ab09dd0536036814c844b014c112408580d60212129c06f04a5053e036814e82a701b40a943f980aa0fe2040c06b010110c6038843087ef01541fb43fd80aa0ff21fdc05507f5054603681508457014c115422780a6089a093c051024d020e035808284af01bc12b443380e210ca361c6a90d850d0e356834289eb1aac27a44f18d5613c21a4c6ad06910d1e3568346868b1ab41a246c58d521b12364c6a90d9109560378254902b20b441047df905a1f7a3dcc82d0f711c664168718900b20b440247fd907a20ea3adc83d0eb51ca641e872880172094005473d904a1cf23dfc83526711b7641a86dc8f4320d43df479f8f421e7a3c5c7a10f151dde3d087768e5f1e8439747fb8ffa1fea3f5c7fd0fd51f5e3fe87d68f7b1ff43de472d8ffa1cb2408c81b10211eee40d87ba900f206c40346e390921b8a406c84910191e563ca88188f9b1e543e647a78f2a1e9a3f9c7f3102d1cfe3f9873e8fe320543f84737902a1cda370c8370dc11e8e41b87a28d6b211435a483f90861ad241dc83b0d69208e42086b4903b20fc35a46539046194a371c81d0ca5002e371800a8dc31b8400546dd8dba002a9a7c053269d1f0622a87c0a5f7016497d53118d564c42363c6a90d8d48ee03b923aa457011c915522d80ee48b221dc079087502560398094845f0164117423780b208da119c059046508c602c8230846b016411a425f80ee097a900c077240112f633784bc8803016c200413380ae04ca046c0730119024e0398092825b015c09645b58cda16d2261c66f098512fe33784be897719bc25d44c18cde1302353c66b0d4d47d603a91f482bf01d40af415d80ea05720b1c07502c5100e02d8402880b016c2025215877a48528f6c05923d94ac602b92b0a6cb1664014475f90361d7a0c7c34b051106360c786bb0319488e14c80cd071e0b0a29fc5410a7e488c1b8440780b6101a9b1c6a509c91d5e30e86d88e471d5c39147938fe61e4a3a2c745104a1e3a954c539179d1f163ca87c48e3b20d438e4705852e030c95482650e091d2603580c304d200dc04046e580161b943a45361804a0f929afc1df26bb0ae4407c059101d4d6e0ef8212a6b3028c05385628ea71d4c12b535784d2030c953470f88ae18f204ec70f0139035e06b845701754d562648d54a6a71b9c0424a45948a0d7452b535181760074096533d95a2)) (q (ReplayFast.packedGroup 6 0x1dc47d889f0a2a47cc41487fd0c1a4e5445548fb80e601d41a6852b296121f643b807900ea536c289851b0a2a276c8f9850d0a1e209c4ea852f09021f6c92048778aca21dc1a6887c907323b4356851d11f6537c49f892d1072235c926893702924c4449954dfa9be23b2a70c55d0db1537e28e94db8d5a230ca3d48fb91da21ac47d49018c1e1b1247dc51d11f61f5c24b81670d5a01cc00e800f0212045c25186430d363d6ca52882891f71ab4418883f23e624fa476d4cf11da240447d54d19fe23f6c0b58f5aa99b14844de490191da21aca6788d7120e2404295852710e20524a68490191ae241c03a94cd10e205248218125120153464388075121a070485454cd80e601d41a694b1832a03f494191f292471dbc93648fb85ca0074007807700ea23ec08a810705e61db43bc89231201508e0849411a58a0bca928c51913693de6039800f00ee007c109828e92c32584a5883411ef1418626a84ba9fdf169c7f6c8070ee53e361a5807300ee0b4c146495b85ba040c179493b85ba0bca48ec34d00e601d44ad487d8d5a24fc49d887d24da24743bb892d0d6a235c28a89369efb3fa40b58f529edb3db47bb82fd1ef93de60398075299a52c24f6c76f25c521ae435833a937b01e403a854f0a19258603b8f7912c205ac0b68fec92c33de403980771eae05a47c6495b8a52064a48ec51b107e20743eb9410918701e403b860d137921ae435834d278922be24284a290fb01cc03a80fd020e0654295892c90d7533c4ad887d0206235c00e800f021e02ac00f822f10ee21ac48e8899024a230c2939251110e508c2f788ab042622bc100821f20c1230e44c889f015a02a4452855d0a62427a43ec01d001e043ca67807700ea230c43b887d05ca0bcc3b687791132248e17294da923b235c44f80ad0152136426b8887113215744528065024a14c476248d780f201d429194d09187230c00e800f021e533c039807512c2230c00e800f021e02ac00f822f299e01cc03a94e5024a24744918fef11ad248e0e089ec923b230c4ad801d001e043ca2094e29187256c00e800f021e533c0398075123a230ca7282df05e61dd438d872d1246146428e8937288224ea491c923038204e449d84d71d49248e0bc81430292019449b892309b250ba4adcff312b6247443b892d05be0bcc3ba87d70a3e512c4994ff38206041c449495b92b63fcc28f888c92b70074007810f299e01dc03a895b05ca0bcc3b6877913aa536e342812529c20c0a7f9c01d001e043c055801f045e533c03b807529b621f443582e505e61db43ba87790fae3fbc7f98e8b024a22627f9c2e502725384181864309453fbe7f58e8f1f760bf411e8ff307363fbaa6dc01d001e043ca6794db00e601d44b0d4e5024a2582a6dc01d001e043c055801f045e533ca6d94dea9cb3ee47a6816b1f75538ea6780ab003e08bca6fc2e500ee01d4179876d29be538409282fd13ce05247ea54e19f7e0d047dc54df85ca1de496b83450292279c92dc68524b5536e03c807529b6143c24082e529ad53763ba87d709455366a6c89eca9b70b9400e800f021e1484a6d82f30eea1f5ca2589eca9b707043528ffaa9b3147c3428125020a133c92484a2a9af128ca6ac2f329a71ddc3ec53c580e600740078075278a0632a68c48b0a1d5336a6682fd1f7241040b88f6ca99f02a400e81328b8f171c33454cd80e601d48528fd502e23dda853c823100e16927bcc07300ee01d47bc90a702e23f5aa65ca0706c624daa64c00f003e084a4ded3951379531e35687fca96701e403b93aaa96301cc03a884d909a52ca7c8c67929852136a588ff302da3e423bec77d109952cea5990aaa98b01cc03a90a91ef605c47ed54c38606530634d86ef8dde20ca49fc07900ee183449f54bf85be486249fd395127d52f696483029f0b05c40b48f84a977205442654b9a86a1282a5bc6bb074d52d630e863ca9673f740b88f7ca96305a40b58f5ca95f05b47cc54ad8dbe0fdaa55c2b103ce08c2a54c2ab293d529e320864d099952963b787fd04de0bdaa51c1ed03de19a2a50c7e70fee15baa4fc1df0461527696c834f2571526e0c2827f01291b7602981d30db952662de83faa92f01c422487bea92b030c0668e78a24703240659122a9270104a475491a3b215ac881548f81a609e4048548d83620572a45c67b0d8952262af850b096615ec2735487a35210448dd5485a0521044812548388c61012a40c2a904ea51fe0f0825ea8fb03840d18051263e4b3496086e125ba0fcc1154847908e209aa3dd2f723e551e621d860aa8ef0cd43535019852e0a6c80c5475805a020aa39c4ed086551c62089090a8df011c08a546d855a0e02a35c2ad05b151a603b82b30175519e15b822ea8cb1b8437a5463809616cc10954618e3e0532a2fc04b005151763488668a8b706bc0788132a87f116ca1f545983620acc1c0545781a60242a2ad2450f355146a2883a6a8a747e4361545181ae1612a27c21f229151362c485a6a897120c25154498ff6213aa23c52709750466075815c822704640088112a88b122c25d5443856a48b2a20c4d7285d50fe1de8400a87b0bd432785aa87cf19ac90243dd87ba00541f3543b80960f9aa1cc045076e0f7aa1bc2dd0eee0bc2a1ac7d7107d50ce29a94318a2a15baa17c523091612f2a16c54109ed) (q (ReplayFast.packedGroup 6 0x539493880591e16015c761800d0032537c1098efd04723c6c1cd8f3105fa080449e54eda9b6016402b800d003254bca8494f729da49c4a968ec31e1653942f882131dfa08e478d9531873618dc92a48c185fa2302a76d52d1dda016c79e94ed07e254c42f58a0aaa63072c2f5898eaa5f016c7a3840f23c154b602d8057081e54ae84c8139221154a62fb88caa7130b749c455278be20f8aa92c2011319451688a823f22894db69b682f0a9bf179c2fa94deaa3308e411d8f1aaa2f3fb4178550d80b63d242de8f3c8ecb1d9416254f7816602bc2b054db8be25464a8683352a2e541ca6d800d0032084ca8f95232a4a3d0c77694f7047218ec78d552580b2015c11d88db118e53dc2b8905d0fee1ffc09b876f0f3e0bcc1c982db06a60cc2a91c0572a43419477e813921b1547e02c80572a3d5466a6d805900ae5464a8fcf0b20da04e4870551d93be087c4945507816602bca835519aa1a0ccca6d8057001a0064a8c8ec31e86539431d8f1b0472532c77e5519a9b65464a8dc057213a04e48865519aa1a0ccca8b94db016602bc02b95190aba18ec83b823d11a6236c4609249119e122c29184bb084e52c2a8cd4b1001a00642fa82130666539431d823d04764492a8bd4db2a2b015ca89d09f1e8e04e4887551187e2238aa87c8d3125e087c2f589f0aa1b536ca8491c0aa1727c4497821f11a5542605980af0d4e541e3438560aa075404a818e9900ae541609a8eb6aa07015c7719501aa0204e409d8fc2aa033fc409b9050a9ff005c0068114a9fb04e487c54fb826e04e47fe54f980ae3b1477781351d4d53de46d81cb118d492628d9248a8a7514c3fa54f580b646d2428c79f10a153ce3b782f2a9e326740e58976a9df04e409d8fcaa9db27a40e58980a9b71a94a6d490f83f6080448754eb8a4a1af2a74d4d324d9536e2fb80b3014211fca6d54e780b6015c83f8f21027243caa72c8d3024a2302a71c23d0476447aa6fc921043e2682a6dc05721023c9409c90f4a9b30fc41e691a2a9af08f48bf54cf801a006410947e18f761f82a65c5f10425531602c805706ee0c9aa58c0b3014211fa924c483288649249205443820e512aa1ec297042d000e0018226a763499c1c95361835e04b29a8c2a5044d4d1608a810f24a314ac25d47cba6e21f2a3e1c0150036008401391f1097d1e963d287c2a407118c2005183856e4d128b9c3b70875433634786d48a07140c0b25073a52608ba82cc3c50cd1413614e822aa08703d40994fb587b6011c2da4a138396281ea01869c93fb060c08c49dd8bf619a24edc34f03264f6c4eac0eb02c9271e0818107153d223e0818107111d237e10181fb11bd26f602b935093770164118801f017526be41488030b49258627887e58fca05ea49bc6230d1a1b4a493c3cd124e129432686510b563fb417949278faa1f64403877728792436321864529ad241e294858091db1a3c1bb86d6893b193424e85aa91734ec40c848ab8b1e4e54a218602914b163c12c8604913f145429a84ee913300449b0489386ba0e4a443c045012921ae8d68f2b081a46da42fcf03229610348a6407d80fa255241cc07900ee181a3bfc7db099d01f6493807d0efe21ac48e94cf1072226403c8021001e01dc9ca885f11561a9c26b84db1126221c1f18125079a41f241cc86b123a20e40a4889f10be1a9a44fc01d001e135c08894c4907321ac486891d10be1a9c26b88390a4226d242fc07900ee19743044839803a003c08889b5299e02ac05489bd07162582082c51f020a512a3bfc839138d051e346877e80fb20e403e89c680ff09a47d1407d935e21ac03e834d028e14bc43e885f00fd21f603c80750a4a14320a3c07d069a21ac493814710bf1a1c3538877107f19ac9e5424f80e60074007807511ae149443e414790d6533c05680ab01520e2c2b0807700ea43348cf8341024a41ca03ec92710d602b405580a900ea20fc2ae807d0d0e0e2c03f90cd233e0d8ca658149117101fe03f89fd0a72281a03fc5310a82284a03ec0ad015220fc2ae892710d6533c01080750d4e23b426c921d11f60494821807d114a14c444f407d834e01e4039806900ee05240a3890710be27f429b81c1209a3dbc82c9057049a093c03e807f075e4ad247dc125210923b643580ad015220fc2ae807511f6224c4ee88ed13b523ee4358927107e23ec48680ad015215744ea89bb0a7224da4eac68505ca533c0398fb522e627548aa517389061ab403c8077099e41cc3ee8265103e41e42c386370c15275605580a900ee0bf48b9919f04ca0e2c8c186370da52436055801f045d23ee05680a90aba01d44868871120e23b60a48531219920fe493807900ea235c41f850d0a1e14bc24088f51352230c35688fb0a3623b247dd4d9114920fe41f88f491db50d4476483f9186144c46b86ad135220fc3eb88fb2895273e177866891f7042444648ed9fe6512a43bc5f709bd20e649388ed107221dc47d888d1186235c92886ad0d6a1ddc49fc10324d924dea5989ce92671ad43bb892c91f726a4476883910ee24cc446851f05ca19e4356807900ee01d430486630b0e143c47d493391da20e44dd85210a260b9433c86ad00f201dc304858711f7230c4d49203090a26d243ec115032921de48e89ba907323b441c887711f621f2496c20325c523ee46b86ad00f2) (ReplayFast.packedGroup 6 0x3722505cf3b013602cc0578f472012282c2b094e500b601642ca86230bc540261f889e89b931034207805923aa457c31d8dc927ad24261a789089e77526402d8f3d1e76102405980a100b6474420895329e77026c79d80e291b7016400c95452a7a236a7a0c8290ede24ea79dc409003600341ef84b71e6a016c00c8f3d0b7f55142df91369e6b016c02c916281c7038c429c05b1d3e015c7e481391fed0beea4e86bc81c7038c04d840905f652c44294dc9847a236a429c40d081e40d442990af2011214e02c90150b7f08ec46d42fb81c6103c02b82fb2a6e015c2bc8fcd02723fea1d8c0af002e059217dc05703b753ec7e741d98b663a42071cea70812038c09084e51d49038e02c8e9300ae3a2c74c80b3009a3a3c0ce8ea50af23a8c81984410816033c35280e307e2131c26581db05f60764038806d1d423a3417fc50522e50bee02c8e93054a0a5c75486371d2d07660ce92eb255607620edcea51d321a946e480591d26074c0ed80e51d22200441385b30b521a5c50b41d9824a08aa072c1db03b21b8a071cdc900b23a4c02b8e8b009a21744f982fb05fe0a8c17e92cd25821eb400380e301ca0ff42df85bb1df50bfe4298ea885f716f415292cd0f5a0ff400383b307624b0417f82fb1df71a5c371882690a73a6c40c86d113ed026e20480b3014215942349039013611fc751409b8aca40e4234840900b6026ca588f3a8f7b005c00686bd069a043a38cc21f11c9090e3b987510485026e23490390136102400b800d003252c46f28efb1e8651bc25a810f240a206a04dd03908d2026c2b887f90e32050a04dc4090166028481c847f0135105e20b87bd1061026e2348f4308d23d147928de50812048499d8f3509ce0eac01f84b510a6026c78c8e878d7a0e7419f409b80ae3b040ce80591e12074c11c80cd01363d02429c06b00da3a1c76b81c10302214a7a0c297009a4bac955811d0449026e02c8f09052e015c76080af009a005c04d83ef088e089c7a087430dc2038476b850502c954fe0879539869a0cfa81cd49908d2102481c869d10621fec2b880b3014211fca9c553b8b121692a9cc0570272427281cd539081a40e4234812100b20064aa08a1d2a76550ca9f95458b664f82aa1d1d50c6a476aaa0c059003217949f0953f91ca54f6a9e823b047e459c31d9146aa7b445c89d823d0c764492a9dc4090166028402c85bd08fe459aa9cc4690242016c02c91dd22c618ec8c8823d11ca016c02b9539213154ce23f91dca99f1dbc17b503988d2102405980a100b6533c23f9038a99f11a4204840d296240d4a99953b299e4022a9dc059202a015c7e5812104762394a9cc69d10621fec09c8570aa6f53bc7fc553380b240542d99533201154d683e813921e1469e20691a6a6d3062404650af8b66533a7c0cf81215e05b47ca4f8182e205a47c04469a6d2104423484090242016c27291d100b601648b1801b001a0f842d991372a6708ec466552f8ca2191426650ff827243faa96c66d0d79415e02d805720ae04dc7fb54f78ce61b0a9b4c05b08d2526479e52ad86b64a12430c05b00b2015c32f86630cce178c198894088d3102c207840908d24da479b446b875e10ca234c409024254cc26e801b001a1024a9983e30b661794207846908d60484a978efd29ee016478580571d861afca7292ad0da254344ef8861143a54b434e819d10621fec00452ad80b23c2c0e980571d86013479886d503520bf415186371e3608e442a92acaa67103c234846b016602bc02b866f293254bc76194f70d7e1574a1785230d7a27f476c806d03461874a96c0591e1601347a4950d054a185aa72c0591e16015c761868f0d961a34367950d29ca3cc2a93c34d06715476414950f8ede0bc24dfc9ab07e226faa6dc20125c54a0e941869c9cf339e47478e7302d63a3273cd4db1cf205b476354db82e205a473b54cb840618342d6549988124da609084e490b70a9414b8f2b0c6e3c52090d4db29961a94090885b26d2103c2058f1f096e540a9b4c6a529cd216e204805b0036003442d951d1e41216e204801b001a103c205950e909f53b47904121a9961a94427805900ae005c006950301fa0484193811506a613644a5897729e21b7e3b8926c824317dc057884f29961a94a6d805b00b2015c026885b29e2248487990dd1dc6414487c844105fa032c090812521de4da487d82a50dbe52623d4c7d10fee002628d856e8003002400087a8aa470d2c16983a6aa3b103c20885f107c6468aa87d5271e3d40ce02d950f081e1044819550f80b63a7c2058e9caa07015ca81484faa3a015ca6586a500b2543c1938353298a536c33580b3015e13642b09523133a26644d286c7109e1fec94588852a530d349e55523a9ea103c794550fa9961a94a6d951d2a1e548c207841100b6015c83f91a3026e12dc8135523a996547426c86a50cd602cc05780571242266409290850aba148c91e899d00ae22140e09050aa1f532c35280591e06532ca8e84d92a1e2484a918998aa1f532c352805b2a1e548c2f5894107e23c82a91c12529961a9402b8eb6aa3b21dca655509aa3a233a08ec121023a4ad2a76c40f0822468aa72c2fd1281017602e92b4a9bf041c25454cba9be53b4a94800d0032547c11d94cb2a45537ea768f472a12537c77685f729e1537e02b8ec324e2)))) (q (q (ReplayFast.packedGroup 6 0xbee00d800d0a4e0f7a071c05b0136015c75e81351dcd026e20480b30142026c23f89e910a6016c0718f211e3e102c792411d80b63b94775840b1dcd038e0718843013727a442980e30136016c50582fb07fa3b9c7728705023a18ec770411d80ae3ab42648e8f089a39fc70b82970d7a3dc474e8e7b292a0472382c40b1dd50ff617d89e91dc50bee50589e910a6038c04d805b03421c146ed8f211e3e113420583ab1e4a15ec1fe885b05f63a0242dc04d00d6030442d871287fb016c79080571d6e132422687b307fa16f431a8f2a8e0b282c4f4885301c6026c058805b009a006470b8e7f11fa3ccc74f86a51da23a1401c86bd29f63dc488090971df2059ca938f1704be0be411c87051e253b4629782fb0b013a76a7d92c491fb038c42989e911fa39fe00b800d0af6149c29481111cfd3a0e02b8ebb08163b0247ec85313d2038c70b809b141623f435e4e7fa0663a8a70bc017001a19bc08a8dc691fb015c47e8e8b22021a94a9c48fd91fa1aec35c800d00321a94106921f067d23f6264852f0d76160422680a1001a527435d85810d4a385c31d80b100323a5c7798e7f29f623f412f8f0c9c2f1aec06682971cf6047474e8e831dee3c4401b8ed0823b02bc0268017075623f41a7910102ba3a447398e8d03a600fc035811d28f9282e4f4885301c6026c02d805900ae37547838f031d623a4c78284c908163c242bd8a0b29f63dc4962909711fa39ec7804a0b80b2375435e49e980b6016402b89e9141641ac09c90de9417282c01989e901c63f1c834857b1c2e439c8755101802e003408750eb80ae016c09c907ea1cf15ec02d80572202425609c8fc89c2f02c402d804d002e003400c8ff721e6385c3528f710d7a435ca7d823b021e4b1484b81672a4e3e54875825f05f21c14873506981663f1c05093629f8f282c20889e91f8d40e629484e69f8f015c02d90389ee31a9400b800d0032045419f881b096a487a79ac2690109282e4298a0b13d3102404d80e310a6103420789e91e6a1a9427184b52126113402c805700ca018c7e3908f20d218d43de82fb212a41547b882a50b7a068419c806b05f208a27e3c06527ae026a79ac40d10a6015ca9a49e980ae3f1c09c8ff490a7102400d800d07c2214c4f485e500ca544446949e981c63cd4352840909ca003400d83df096e12cc429809b0a5e015c74584c913d21602a86c057034206ac7564285816202849dc828505b152663e68470a6d3074c1124dc98dda1a72429c0e31b92214a79ac4090036003479a83de9f871ddc17b4f3581c612dc7f880571f8604e474c47959d32409c20790288b7f006c00684b307bd038e9b484090036005c00680e30a52149c1ef81170b7d038ea5880e28b7f016c752903b081a40da071d3690136016c00c94992a1a1e540718f3523ba4424208856b0b7e47423cad50d00b2015c00c8795081a103c8ea9167213a5514264913b0476234aa86c017001a14a42938110a6d3026c297950d26d2038c2be8794a6d34da4207951aaa1b5434a58c4092961543604d8ea98a5e15fa4f4c0591d26016c74f801b001a18d41f08ea90bca27a2a4cc05b1d4a40ec207903ca7af132446949e98b7a27c24a8cf272366103c8dd48db9cc6104472e479580ae3bb47a18ec30ad613244f440e380b63cf204dc40901c6026c46d879527ae103c20689512932529e31d858492a325448ec857723a9526604d88db0b0a236c3ca93d7081a015ca4c910302724242a4cc0e311b61e549eb949900b2015c00c94a720ee41b4aa2823d20ca53ec9628f7304d222eaa7dc017001a0d3c08754a791b61e54a53813921d9529e46d951f11b61e549eb823d294d5396306820305ee16b67f685aca94f102400d800d07c218d42f288e30b7a04e488854998812103435e90351cc14f5e3ca88db26d3015c02d952a9417016c02b8a0a8f2b236c04d80e300b61e5479e84091e86102c9b48f36908f211c976536992a216123cac09b11b61e547a3533b84d24a923cac57700b6016402b804d1e7a379c7618f0b1dda067417d8e8900d6030431d86351e3654347a48297089e1c4c3ca861485f7028400682fa87df0a5c0e9826907dd4b16050800d26d10fbe41a808507de1c0494fd2dd044d43fe11c943c9cf702c400c826104be43fc73d82631cf9441e962893aa1ff09941348ef09e1b099c786503580360034337866d07c5254600d800d09720f7a46dc09b01c6236c4a885790af63ca46f490fe92a3236c071903512a23d142058dc91e712546071809b11b640d42ba8951081644046e48f1ea203424c87fc017001a1af4352953ea127005c00690929e2302c400b800d003253fc08784b7069e097c7884ed183ae0a740378057002e003408a810f0cde12dc35e8ebb0306549c76882f928f9425e05880a1002e003416c87bd212719bc08a495191b63c9435289c31356248e33b86971052248c4a8508da94e1702457c517115d40d646d805b01c63c8404d8f3f0d4a15d419f805b1bc21ef246dc09b00b6015c46d8411081a40d481cd0970272441a81ac05b00ae15e480ad09b0272442a46dc0e311b6026a804d2c524d93cee87a840f21e5372625b94fe91b7005c006929f00b6015c46d840f141743fc84648db91b6423c09c910091b715e484981392209026ea4c8f3b0136038c505840f11b6) (ReplayFast.packedGroup 6 0x1ea629c87a91e0150d6a1a84a8aacf12142418d9aa437486c2d3551d85ba5472ab2c2bb0c794fee9fd9416aac71dbc93682f305ba2ffaab0c2770c79557e44f869aaabb01e48f884bb097a0edc08580289d7f01e4014810f1d7d556e0e08a74aab314e46cd555786964df2aaac0eb021d0fbe06183eeaaa70d5497b5551812e2692aa7c0971345553604b8976aa9705249f8554983620e1a768ced10729551e0128015022955160118164aa8703f41795541820e0bca978c10725e154fe19f8e20aa7b4d2431e553982124c12a9bd25d271d52fe35694beaa670d6c976924b271d54ae34685e2a4bf497c36255278d3620a487fc76f0fa243faa8dc65109455446a8e869caa1b1ff440e8829248a5032a58c1c702fd52bea1a84a6a93b1a947715485a90a3a62a4cd24505ed52563b682f0913f533c41446eb890a227c33986eaa8fb1a1c9d7543d8a6a211aa16d455072950561ca92fd0d314a3e241928ea7c7521c79353d7802a084a9e9c6550d794f2622f863ca71b0b441485235a46a1a729bbd3f124ba4b8a84bc109038e425c780528f82124a3a9b1c3f120754d8697e9264a51f19dc9474f419e8247ca9a8c7d90eee24ea97bd40323e54b1610585b4a56f20ac976528786b62082900d41d069147ee25491f5a9a60bda120c21f0481460e34386d6a28b0784109512181a24a92880cffb207a15ac81f50ffa836128a875c6a90ce64be2859d2f70d3942be29c8854a11f19dc97c49618a3225824edc52913b541a602593d2a0c3030c9c6505b834a4ada3a9c1a50ea5415614f93e2859303241644f35806e3cd2827c51b288520e63078838a09b121ca16504b8a2a5052128c29f04a11ba606686e89ceb149c83041e983d239d2421c43f10853cce0d98f3287fb00d41fe5049836a460a81ac0f126c140ce06494949edf0d7440b4f018a36512a388c0d5293902fe05f87108a0706cc281436b8b960daa774c2b324593b960d991f49d8f0ac49004ebf876e1302000c5bd00013aee2328eb1856a02ea757c46108353ab692382f29d3b080c1394e8783be08ba742c4d70d4d3a0e1bb90cc9cff07f4306944c9cf70aac11a4e77804600441094e75861208ca70bc1df0465000e06a8092800300040014e0d83ae41324f4c5170a3e2a424dfcee5295e42ca4d7c527097924261e68b1e8a0703e4281422583a60a8c11248fd8a42234e245850a914306cc08c4835818a111441a485b8a324a1a42ac67320d1210e1d68432907703e428381648e7b451411e885a8e0b0e1c9e483808b7f16fc0fd8201148116fe5118203146511a6294920486d7197432b866325260aac11842858d521ab41b5411d80da03840d192b481bf19d42c489af0d31026e2de9350812f015c04b811d0136037c071c13b20b9037e02b8ec2812f015c08e80e3012e037c1428ead081202cc050801b001a103441d847f2066210a142c09b0276047402b8dcb01be025c07184092962210c2df86bc81bf025c08e80e3081202cc05080df0792103423f8e8281bf025c02b811d01c6026c20480b30142037c7568ebb050a11fc7604285823a015c742809b08d242bc75782851d6a1c1473a88fd1c2e3aac1a7816911411c16234809b02e209a448489e8850b1aec35c8057050a1c1473a834f02e2228206fc05701fa103ca5889be812f047474280e30136037c04b873c9077015c81a8e0c812f103401785790812215409d809700ae02bc02c801720aa412c82f8e7f0d4a18ec85781a71ede413c8249041047a05740b3883a90ab1034017857900ae102402c804d02764154825905f1cfe18ec2268f6f209e01ac05f8297263e4b3c8579049020639ea39ec0df00ae04746e58f111e0239dc73a8057023a037c07185791d8a54342268ead013600d406081710e79214e2768ebe8e7b015c02c8eb1009a18ec75a8297263e4b3c73d80811d5e098442942fb8e021cf410340df823a3a7402b80e31086037c8578eae81bf015c08e8e9d1d82102474280e3108640d417d86a501363a1c75a80d108820164758804d0076074c11c88e510aa234c14b83f107d219dca1e82270d2e1d0c41388310dc21f6c38d80df028206842674e9d81c6047402b809b01fa103c4dfd4ef20b5210e02b8e83081a103c847411d813604dc4df8e9d01363a1407180fd026a047442143b188163d1208ec6a50812138c29384c109160474059801b0af23bbc26489e507623b1c276843b1dd1439e28b84850941425e3e887f70ae541a68fd86c2a0af074c87f503387be3f1e25986bc937f038c204801b001a0f842f289be8dff1bfc79a4f87a4fe1a727b8d4990e753cce282815e9e270c4418386689e2315ec35e4f0d841a16d273ec66f0cd6137273bc06d00d601bc05880af002e00647808e771cfa097c1a7815c9e030284006949c9cff40d473f48cf919e04244334eeb892a19a2772c17102d23e1a74ec09b026e3a72768c7fb0f393a7604d81351dd93a3e32f866706613a1604d80fd2a0539fe05980a1001a11fca4e82fb0d7920ee0e98297107639ec1c6870125ba089417c83389cf709a40404e178142003404840e38136038c70b80fd20ad385e04d813b01c511a62b2846894170d6c42349e988d2228247ec0af002e06140ae485b84764482429c00d26ed1c1605880a127720b62234c56b08d10ff60b880c10105)) (q (ReplayFast.packedGroup 6 0x25de02296c1069e19b42c794190c0a2294b43943904b614ac4bb80b309ca55724cec23f04723c0a4bbd43901120d3c022807322e65b0caa880972a9e26644ce8977129614e450556c38a5602ecaae8157096e0642b60c34f0cda53ac81cc5f32071283e5078a030a6227da81cc5f120715ace23f80a302ca51bc0c650398cda0d3c9e59038ad3b14ac8f88029021612f2b42d6b3163940e6b448249069e19b431b86bd0a5240e4b4e829103e65afc307968519265a846705685a5da20a43b792e310aa5a1429a8c8cad3b062cb4e50398cda0d3c81c86bcad7f3254b4c8d7cad7b4b8c65056bb8cce0ca2b5cc35b068543a680f90e902763c52b5bc5390a6a2d12b5ad14329c63c52b59cafb23de2c3ab58c0490229302e63383631815300e1ae835b18054c261ad834326121b22658d0e719615abe1ad894aad5b1a2cb5356ab8a524df2076c0ed01de19a2b54c1070f515a9e1768328ad4b05940c656a38a4a1422b50d2e306b654dab4fc75d18d95a26b44834f0cda17c42f986370d7a0a34295818b09ba5a7619f968aad371a4c334475383ae1d4ab4cc2df2a215a5e02b80af070e0c9ab4ac08903255a4e33b8d5e93b702ec04489daad23124c285568f867e582aae1c69925da570ab46c35b10314e261aa9388ad173c9c87b813b20555a263368468ad0f14a435e56859ac235a48578d54ad0714a490f5681801a006c02d83e5085516b62d682f0acff33240928c06abd3080caf4567d812e23cab3dcef520c604e486a523f8a8248fab3cd60d0d2d59de28b8c2aaceb04948415301890a120c675523f890e48fa238d30108e159ce23b8584ace34d343e4566f879a3452b36c5530db1501e29494070da556ce24295b2acd714ac25e56698a363532b33c777106647cab32c0dd264d598e92183a6acc30d4c7c851d7a3ae169a3f1c7e3099d57ee30695faacbf033c93d565d8a72211a3bfc77f104d57ee101881d100a491417b82f101fa193cafd84c0acb7072c0929050acb3019477a56578eb61e62b2ac20327f11e863d086fc9df719e477d565390525802b28c1cb1dda04dc82e564fa4860e8ab26c4570ab957ae17995eb099d4db616e936cac97460cb1c855caa830b74aa055cf8402573ab24c2dd0d0a2052b23c1450321528628a94a123d55916083951b903a48643e9951aabf70f242d55453a8a615ba954c53525511d7629a95fa84e7080c3ae8272ac870ad492a5641a4d258fea2a82f2ac7b0bdcb1dc76f0e2d58e692a8465230558de22e855cac6b560c5db53fd8a5e4ff48c15633972e560c60456318d0e51dab17cb9b03fa2c5aa6ac10729a958b60c881932c57010408a53ed8cee4fb2b14c0b708fd538605c82b529c1589e07a812eac4b1a3436a56238026008c08a56218a5e0d4c8c1561f820e5354457529780964a5c1ef5605ac0a143ab0ec023004e1252ac4c1072b11586e0538560a51b19dc9469232ac3320bc40885c2ac2f041c45756158a5e1b5ab09c2dd060556c60e58394ab3f567cad855ff8026009c1ef4643a5f2190ca5c545d8cda1634a2e53f9a7f21ddcaff82f0987b19e433a8c3cac230b041c8560fa1063c9c09c90f6ac1b19cc33c867518bd582e09683269e1b009c00a85911e19582622e845f2b0d581e27284baac0b11742b05603864e1a4a0cac07500e60652b00c69b181b19e433b8c0ca7f320cc9fc55ff8c96191497c55fd81721572a0dd41b09e1550e24086512a8557ee29c8ceaabf307ec17855f78a8253daafac0fd2821550eaa184c0a93307cc969475da9321d72af9c1fb2b0157c63cc8394abc7071caf1817eabdf14e494555ed84d20bdaaf5c76f0fb957a697691dfa3fe20a4327950ea3af1914a8b4f45a3ae477c2068f44abcf227c34e55e5838205e2af1c72b0e5e491435a864b05e557867f6944ca86f1834a1b4bd984062f62aacc5352ab1577e28a8d62abbb080c5e255db8406080456d55d98be61392a1bc203286d165e34885970cd1575e069863cabab080c1008ae09b4b150429a8da4aba720ac94455d180ca050a6d0c6731b41573e1018ad89b4319dc6d055cd838e5052756c2dd02063ab40be55cb8a46122c25d942f2b930edcae3c04907c1571633995c38cea35eaae0c1fb16b156fe54c851d1add415e0669056ab7b35ac28e8a94ab7703f4a1755b98a46122cadbc04b008e1302ad8d5b11a9149fe93f8698ab6b0af49e455b3890e3602ad8c5151a9556be4038e7eab5b120c6cf55ab8406080456855a98a2e358aad3c22f0bc556961e684a0ab4720143cd4efb85ba3beaad0c5411b45567e28b851b1ac15676083890ca01f3ffc80785bd2009566e08194ceab33535425455978a721b0aac9c3f12b261a6aacac80d104d564e41788110b81564616e86830dc5563e10080651d215636348832ca9bb120ca6e893aab17080ca8ed51d23e55626a6a9442ab0f1a1c369558588ce183c31e55838406560616e82f0a0b30f0c82c557f84061aa47e1cfc30d6955f610182f6878b009c00a83c4a4ef0af493b5437a86e1ad21e2c3c5076e3c32abdc5b50be60f7aabcc109121955de04b8920aaeb55d4546851d1a9555d628d851f152555ce7f682f4aa4f0af4144490d921a549aab8c109121a557a9e4c453279155be100944caadb1dd43bb87d70d6a1924253556b8d1e1b5aab4d41b094d) (q (ReplayFast.packedGroup 6 0xdd433496e10c3e18d406c9469002e006c24a56e1a7ee50642299384adbf4f8c68a56c5814a02e4b6256dda9025b6e2c786370c095b5e0d88164accb59949f3946f2cca4f9c292875b031a05940d796cf89ce59629f3c02327cd59961a6866d2cca1af2b66c3b700515b0e1db969fa79210eab4bc3b70b6959e6b4b9418accb1d6c1a68f130a4a5994b3c96978b1e2ed4b42c013004e55eab3cc75b069a3c4c29294192ccb0f142c793cd2af610ec00980b904bd59660718ffb1d4a04e47e653cd8b1e1814304861f238b0f1421d4f1385a60a42071cf1301c63b0a789c135026e3bb2630c33b2a451d6e3ad834d0cda4f2c6304cb18c6a1612630c75b069a19b478985e52b6614948b783c9008a50e41ef9231004e006c2c883b912ce0224169828907460924a0c83530c1e187ca34837505de19a43388cb118c21e0c9c78c9499632064362884b0f061f449c78cb1193d3c4e3ad834d0cda4f34ad98525238a0b4ca9183a30b623c4c19d4c618ef620a434b8cc316d63714630925985be49628e2c043041a164c8e255b3869a54b29e6c75b069a19b435e85252646198c30293950c3e4e161e1843aa38b4c8c021820d004e47143044977865a4f34194475bab6625dc295875b0cda596426093850cc616d2b2cc1892d0d4e16021866d2b6625dc295875b0982122c9c292d90b024d6404856078a56581aad9c66d12ee56cc9e556038916581aad9c9770a561d6c0c484e5098536c66d28d9f0a7236c2ad6d67d2d965844aa647718ee20bc2a7ecf27230208f48a95457808645baa10c5290afd45e6307860492ef1d6c4bb916f8b1e16d278cc29f1e3143f61c882632a6525de4bb916f00864b6429484e30b0940be15b82309e330d04b324f0d88c210024bbcf0d22de1d6c2f2866d0b1e16d48ca804301220294a4f917101a6028c96c8437287e07cc29293230c0a183c35e81890ac21374b45833705f25afc78c897722f240bc9768ce0a05f20a43b7896892ef1374797835b171625da78cd0fd205e04ec7984b8ba5da2064419835b0f3e2e2ca1085391e3231e2a10c81906b6323278ccf190a724984b674b8b971614e45c3415582aa06429e7c67f28414cde661835518c13c36786916f0eb6163c2da8043238a46528e4c35b072543968729610a38b0244053843aa32b163ca0c860903c22ed2786d16f0eb63c328c7cf3121fa04e4845518b887250628bccf4722f2465416491689e5f443c8e7838f23293c662b58f19071e4714797840d23913c6678c918b081a463a79dcf3b1dc545be2c7916e9b0f56ccad68d86a2df1d6c2da827d2d1143a60ab850aa1cb27b43cc50b5a5da20a43b792e318c9340e04b875d119532de2de8b668eb717943ad4c158d224c243344c0398063052573c35b17e525de65b8539195125a697194fd18d91d6e4bb8261008a515c2d9897704c22f8c0b3866d0eb618f4573943f279e02f48b885ff2d0e06140c48968994b07ecb2c4969867e25a465290e904c644b477a912b216a400c027844101ba416a652cf0f21ca04ec80e4ae78eb62b9c9ca4bed95f62c3c1aa8b1c95cf14a44bb826117c601142c285810b5e259c01383df004652ac33684ab279e0cfc99694a322e2580a3adc97704c219b43ad9439279e029c8b9848b04c24f3c05380a32d2d20f60fd93768eb716cc4bb82610eb60e0c19b93cf014a08d43ae8b39107a25a44ced6cd266e2b9a41ec977107a1d6c19b82610a5616bc33689670d7a062434994a309565a2a41ec75b066e0e0c2d9897709ba2f548c0912f1e4e4674124823f107a5b345738ae52a662be24b4d16f224e098c8bd4967976a506241ed68516d61e1441596788ebb267477a94e322251d6e5f6897704c24f3c05180a70ac220f403d875d272a0924a0c860f19c235f43ad8cb716ba07ecb50475b9afa5b0c6818b3710961d6cb6b475d97da25dc130875d1d8e4e5241ec48b2d451d76039804507aa25dc13093cf01424c242d780a3014e14ac2b080bd05f216ccb6c875d03e21394b4e475dab8620a43b7866d0492506430786bd103221540c2850d107a1d74b4f96d5163120f6b61835b06be259c6528cad12d220f2b6ccb3903f65afab6bc1fb058209c2b6ac1fb25c55b4e19696b581ea19a28b8c0a501460e1a5f6c97704c201149e783df014a009c12f939497ab4604897826322e12e760fd8b1092ef01144bb945717392ed6304862104bd2e764bb866d173a50fca1c93cf014e45cc9e780a501460e1c053852b17c65ad42c0863d0a5e183c19f8bb510aa2f4c5d18bb317d62e441f8835b23312ed65da8ae317da493c5ea56b589165a5e29585610a16061435e549b90521e0ca148b82a6130bacb6952a980b202c4b4b4be3808a4b625cec5af12ee19b4a0c86090c1e18d430f862117392f869c7924b0d392e7612f8027049201149e783df014614ac35e949b0a562e742c085850ac612ac2874b9d8ac214349848bdb25522e2c5f0953317392f6e5f18bdb0a622f52984cbc510aa2e8c5c882df261126764ce96b4ad135a2430256d385da00a2b68c45708fd5b3e5a68b052d1a2c52b66c35d06c62bf2b65c09711955b2615c82309a071b0c364867b197e0d6c68154fd8a723222639cf2929fa421260acc7306c63052b63c1b5070d5b1623f863cad8714d429c8d9f2a66328ab60c51b1aa5) (ReplayFast.packedGroup 6 0x153c2c0538dac7e472299bc1c70a3a15ba980d02b1e4e04dc84152cb81124e3294bc0450092063292fc6051d8e178a235c4ed08d5493e1888668936b145c4da5189827604d475a516d869a4f6a87ec1b9070d4186684851b1a1d40e6229847e8eb7122c247816482af055c1a7875b174314aca96475b82ae0d3c336875b0d792e660cb819301d651ba3add66502ae1d6c292852920c2163cb448ba1173240e421a9481004a5acc31e5061a2de48c4b58906122e62e62830c0b72d493bce17681649a0f4cdc6834cbfa29208ec78e4beb8b265a125ead30119a92e86292968917325204b4f4b99a07250625c3c35b24be4b8a570c6212df618f24b4c6210c09055e2f281568f6b540477195051d311b2616f91c482af055cb5f42bf87e236b20abcbd512d219b4b43858f28d659943ad929711ae122c0ab83c90b6a13048ca95b9264208340c184370c0a006447e86210c6e18d406c85510175055e5ea875b2cca51ac4b492970b1e059c0ab87b5232a0f1415f95b90b1e4c843029195287e07cc245858f19c21b2465f8c83161a0b0465483f10b6618dc8c447b58b1e16d41ea8167057e100c2458ce115c20b7c364835b03f62ca45b3867b170e0e443cc87970f0647e43da91c4970f09a492783f116992b862018cbf19062c340fd8ba119511ed693181450a5e23f215fc40309162fac5c88ba315c22ecc33d835b0d9207d45e983f1249e0afc1c887990f361e5c3c187b923f24e3c20a86c505424b2a15fc1f503fe0afc11f9061082a4e3c96b87b482af2f543ad966528d625a494b858f02ae16d45ce95b92df9055eb3289690ce61a6c419879f22da2f543ad946b252e235c2c783db170e465499084370c0a183c3108ef310aa11f429780bb02ae23f25c3cbd507aa59942c78b99170d2e7631a8ef2973319cc34d88330f3e2e64414876f21fa5b34339955f067e3bd409d90d49733100c339869b10521dbc5ce8c7118c62bf40fd8ba118d12e1e5cc96c10ce61a6c41787bb171e2b3c5c08b87253b0fc40328414a49f0cfc7d84ba187e20cfc8954b99972a2e84568840317320cfc92752978b1e4f342da96e92a8a5b8ca0c86350b02161425b8563036606325eac58f17aa16d40f9858f2cca4a5cb778bc2a52f5b64b4b92ed10661e7c417875110521dbc339955f25c62c0416092610276091a779c60f253a21525eac58f2cca5b7494b8bd51de65bb4b77cce119260d6c59b90e583f64392b76cbcb15c22ecc19f8065020e3a62779d2ed105220cc3b7879f2db25a5c87e8b01058249840fd900102763bca87ec35b21fa4b8ab6fc26307215b665cb8b832d8354cc1ad824922f22062424c6ad109125a64b496bfadb22f12b57c3d5091a13024b4c5e512d1580e30d8604ab5b07cc971549b8a6a2ef24b4c58f12d251acb01949b12d25994a358ce12b5a4e5412496af178556b6670858f2b5a122c5e18c930d9207ec59b46c986b65a8494392e3049205143b686050a1647e4307852f0d915abe649835b2d5e1e643c1938ead5f584459b55ad87b65afaa4dd49b0b1e16d44b4946b2b59526eb32946b12d2526cb5796df272a5064124860f10320d6cb6696c0adbf599497688330f3e51ac4b4916d29365abc1ed96bf086e122c03c858f0eb65b7c302860f0c6e18d431088550a5e5bbc28556df84925b04a9996cd83f62c02b60d533191a4bb441387db192231d464495110a720fc4a9756bfadda5512b57d66528d625a4a4d9697a5da20a4632876f173b2e74971549b8b1e526cb01c5b52b5b580c9e6d3cd29025b92a4dcb970b6656b4aa2848b293556b6a0c860f2b5a2062a4dcb970b1e5514ad6949aacf309249c7549ba5da209c8fc8819250a183c29786050a1609240a2949aab5b0d6c5c15545add25b0a8b5c35b21c9446e6a8851b1add01fe8b5807f22353e9eaa2825e97ab163cad6967892d35b742c789692cca2f5494b96e32e0618d426e833f2dbd2f56b6e85e50b1e25a4b3296791f4e004cb7196f70bfe5b2426e833f17aa1d7457055ad8b6a01247d3516daa9a025cb5795aca23b5b046b84fab80f25b327d3d6972af53e7e7cf916d1f56099c8924f9f9f3e098c1348fa69f3f3e7c132911cad230d741ad8b6ca38b0d6c1a24b8b8a3615ca4b4c969004e00541e2820d2cf125a6a35866d12d21af4455967892d35b74b488969171607ccb5f4b8bacca17942c7957b00265bdcb648b39067e1d724b4d6910bca50fcb32869d104e47e4414876f0b1e5b743ad8673238a07cc94b97030c1e18d442a86c506a62e2c4b45703adee078430251c5a38a01e42c785b52af6004c00680492dee18d4310818d2ddf055cb775701808e065ab7fc51b19a95a46b6e93c8a3b3476436091da82b30564b4856e781725b9ab7ed3210c095bee15482af0c095b762c796dd2cf20f1431b957b0c0a5be600996f38552097aa35c52b0a4a5994a3596e52de55bde31e860508fe029412f56f5867a4672b14c0a32c515bceb7191c52cf15bc68978fb304d24602b77c0d901754ace05a92b2a8d75b74b745171a2e251aab76d32127995bae31b9418add3163c2da8637283218141db82a908765b9e05382d8accb19b41a69687069a19b49e5834d0cda599435e56e5a32a4714b71c61f2dc34f24a0c56658a4a0d343ad866d2cca0b4ca91828d0746163c19d8311060e))))) (q (q (q (ReplayFast.packedGroup 6 0x211c42a82a70d2a0e3433886550d260be44449529113522268fb88310ff64a2c41387db10521dbc28a848727da15bc267811f026a49b4993487380b601648b491e10efe27c4348892f108e016402b916905fa427a433c33b11f5088e26680af0a46088c32a97088f5f1e0c11344cd816602bc0468561005e017434a8057002e003408a84e1213e3d1c09b903e8447017434a802f016602bc04685610cbe142c291852504450fd62b6846727ed0a16454820110cd088e00b800d022e223c270903e811b00bc02e89b7016602bc046855d0d96088c338868f0d3620c43fd82850ada119c492951d27ee025c1fa88f3117617cc48743f583f6237c2f996ca850b147444442238caa04761a694ea811b01744db802f0caa197c046811d0a4a0fd208ec08d0cbe02bc0508017001a057428586bb0a464ae4338868f023a41ac43994231251047616e951d282207cc46781fb1e2623dc084886c811b19c4347869b10521f9c050800d023a0d2c1a6808d044624bc49a891910e6052498842238ce21a6c41887fb050a15bc057801702ca209c3ed82dd2822088c1a984cd113622542439240899b016402b816902e23db2142c5150a3a226a111c2dd0ce21a6c413877925ce0c0a08ec6710d1a1a3c34d88310ff6209c3bc882904460d4c36682850ada15bc06787af023a1f9c3c1865d125e24648f5938f085a0924305411d8d561f6c3bc87e70f061dbc02682dd06020c0c46c89f112da121c8f5931124da4b8c9c784cd01ca0ebc223803b053a047246cc1390f63016c79f85bd1e951ebe49a89ff05ba236418042858a2a26c2111c6d90c6e0e8a017c9b700ba00bc14282228e8b505c42c42858d1e19c41428745024a21cc83595048e8b24bc44a853b85ba5412142c68f069a0a1429d892f0a6224d229dc12513550ece32a926d020e4f2c4e842858caa53aa113c2df0689088e4d58223136d00be4db802f1356088e29c89ca805f0174338868d0d1e00bc49782dd2a165304182402f8d1e1a3435f852f136e0174338853b0a6214dc017894113fe0b748fb8f911052209c3b78779060a088c24189a313bd088e1c6822305461f6c04b805709a2039437183b307f21ebc3d8879125560db411392e32daa08ec11c891105a63ad2111c2a300ae1ab46e682f106da08ec0e9929f0f1d00be4db853b00ba1afc1c6867100ae278434d882710621de43ed87fb09a20fc414282dd060a3e442dd821f04463bec35686b11b9a50441b6802f0f1e1bdc033813b019615ca142c6710d1e1a6c41387db09a20fc4414876f071a248483587450ce2015c2de85bb050a1b8c3668e108e8b016402b8e050dc616242f9893c850b015c2dd86e31c163734178828504761d14112506b8d1e0b7c48c49e1936e14c4347868d0a5e016c02c80570906131483589e1134654224f0c05b00ae0164835868f126a236610f88d89347195432f89a28eff16f442a46c38efe47da10ec05705fa421202ec05d043a1b0c347894313e6278402b8017001a045427081251f77041c7e646c3936e017410e8a212e1a02cc057856113c2146c4f9805b00b2015c7dd9169213e4784361884b0fa2510a361c67124c61b0c17e85bd12861a4450e4fbb80ba138410ec9b7002e0034090821d1dff1a8c08a9502941f26dc50785390a6a279250bc09704350876343868b2e0e1a2402c8017001a08744e8950b022a041c80b421d80b2015c10e405d936e016402b809700ba0484343868b0d12541cb83821b09b2285c10ec539043a287c94888e8942f195432f89f70a6a27944d1c52307eb5c2c285421d80b6016429c84c9143e23a410f91628437266429c89a480bb02cc057805900ae27cc1fa805d20ce5bf42b0868f024a250a02ec3f511ca025c4d18057001a006402e8eb71f7608ec4a19063043e084c2f48a1c80bb27cc43189b7016602bc02d804d024a047c09189430d22531450e85612e1a086c10e8f2900ba46d21fac8e5012e268c4f98863136e02cc057805b009a003400c90790bda17cc50e8a17042608041fa821f043608744a1868f0ac25c3408f81232272017477f43f5816602bc02d8059222a132488c85610d1e0cea02ec3f307ea018402e507986763eee4db80b3015e016c02c80570d221a3c50e85612e1a41bc762909b0b7a08f4850863720f122c64db8057002e0034458810f0382040c7dd570d944214e44f9570b815e5c2600b86bd069a0572b83c92f0a722512b82c33b2a055c0e28f84a8adfb016c02c914d09924552b7bc6ad05be1b8ab77c76f0d5a0b7c37187fd0a26550a379cf030b7a3c8236ec0310dba1bcab76c42909815196a328066add30b941aa8300adc71874a0c56dd8fa248caaf8c5df2d911b960e986e5044941560d290549e6b030c79a41598a4a0562a22c52328890fbe02a83eea9131094a4448418b7a210404d55ed84da57b2a16d42d24d909b6357826d294a57c2af6c7fd103a1e6492295ed072951262b6944924c50b2e16882cb01754f3629093cca9ab510c16f94d4adb301249188110ad9b1a1c36982bb23055b062718e56ad7f13542bf46338d1a18cc36a56b388fa4f6ab52c10924d95a5e921863cad1301241ef56658aaa1602b1fc85b2acb491c9365403a8061a62aa2c2df2a0b040ca0854058c4a5012a80c2ad2ac951ae2a993aea7b70dec1bc80baa79b) (ReplayFast.packedGroup 6 0xb6c142896f23ee19dca82882910f21f44292904f03b6255a142c9c300ae132a072c0af016601342ae852f02421384291808d005e039448c81db8cde016402b837712de0cc433b82db2a0a48f443c40e5815e02cc026855d0a5e048427084e513860b7c291866f23ee19dca8280e510520f5c3b792e3247a0a12026c097011a00bc4db80170032013429881db084a1b4c4768921126a0bbc48c856909b21a8c494456989c219bc291848b13ba1422212c08d009a076c4db8531012e015c2dc856b0ad207040e594f110fe2614292894729aa25f426c89910cee159c072813b026a109476046a38a3653522dcc04d011a076c2dc84c92606539a2dcc04d011a076c02b930320a1076e0ed85b911da24622dcc9b7099a072c4a344cd80b6015c2dc41db936e016c02b81db099a038c2b38991039616e682e84c92211159e33b9008899b015c4768943099719dc071900883b7025c8c1835303b6131c93885f71241131e2fb954c83b70b7c4db80572ca25902072c6952012138407e942a809b015ca898121012e02344db805b00b2015c02684e103b6250c43188ed13221a8c4b781cb01fa12dc356942d20be3bbc871910b220a49b411e80c9098e047c265803307561db4072946483b747dc33b892510521dbc4db809700b6016447681db01fa12dc804894710b2072c1f982f305ee505477790e322164414171821b847e0eac36e408d8b72159c017808d099a26ac10d89b723ee20c43fd882723f220a43b786770d2a016c02c805709c2139419d877f0a721b1c42a83530c1e0cc443086650bc625b4471928b20124b8c45680fd040214ac50a83d709811dfe4748973143e4b8c10085e9143516e601784cd1356086c4db8695016602bc2b0833b139647dc41391f910521dbc33b805b00b2015c35485390d8e21541a9860f06620b6c2dc85bd0f62426c09b82f28acf13344d58567043516e602d805900ae459483785b9098e1b8a2b3c4cd05f24c5210dc9b723ee209c8fc80b3015e15842b3821b1395159e4db80b3015e15844e591f7104e47e404b805b00b2015c29c86c7236a45541a9877f064e25042f689208437016429c821b0d8d133604689b7099a27cc0908567142e1c6600b800d09b20452266c4cd0acf023405980af0ac226dc2b3970d03b7015ca7c871903b51d1609c8fce8e3304dc09d905e8d4726dc02b899129f2072c7fe813720bd159e3529502899b02344db8017001a0454266970d09b2285a266c017001a0454087852b212603f44db8121144225bc936876d23f21b1c1ad87bd1321122617c833a87f719f43be86c6811b023410ec0572cb1023607e808d012e269410e85f7144108764fb8677201225ca10dc21d22a9023605980af0ac254544db85391355017642891c8805f00bc02e808d043604841fd84cd0d1e250c4db805709111336017805d043602cc0578561024202344db81cb067e43e21fdc05d043604844f9421b805e017404689b7016202bc1fd89f30d0e1a2c1c4970713ee0d7404b821b099a1a848ce44cd802e003426c8efe89130ce4b2d43fb87f601744db970d0d1e00bc3468a1d066e250c05880af00b6016402b84cd20fe453417e83810911133602c805709921c6483343fb805e0174046868b136e14e4343894500ae072c09290510d464172046c9b71322048434389930a72260202ec02f011a2604017808d00ba26dc34a86710a72264c347891f06720b74afa9502811b017404683fb0ce226dc34d88330f3e1a54017805900ae072c934839506723b8c86e9051047a23021fdc68f141d023634a8057002e003404685230a4a045c2709658811b26dc0e5808c86d30d54113408d80ba26dc338869b10661e7c1c984cd0a3a0da41fd892f011a0d6c4ae43fb936e017429c86710d3620a43b789250d1e22d41fd88e886d301744db84cd0ace146c338869b10661e7c1c980970cbe0be416e8355282203f41b4942f0982252c34a802f0672109487a44cd8ce226dc34d88330f3e0e5441887fb0ae603440268393053206b422188290f061d1404b927a8913016c02b907b099246621fdc6550a4a25ccb6a920512290fce419879f10621fec0e68571076703441ca436986aa255a02ec02f00ba1afc05786950166015c2b08369067231ca1b4c05d015e00bc34a8059002e211c111c3532d1d017634a802f00ba023419c950300ba023433880fd220e24ba046c68f13ed017601780af136e19c4059805b00b2015c02e86910d1e287c4c9856110ca072c04b905f21c6442c7779415023e0fcc09b823d01921b74af3405d805e02bc34a89b701660ce402e89930ac2072c87c405d805e19c434a869b104e1f6c3bc88290ede025c19c805729ce540c07e805d24da1b2c48c82dd024a490417a9087060a3adc244823b089e074c420405d80ae31ca017c671136e0174017808d04460da44fb8a030a2a121c8fb8829104e20c43b787db0ff6133c2b7813524da25ca1b4c4cd044602cc057808d0ac200bc4db805d0d2a0e34338804d10ce21744f288730a2a139434d884710aa20a441882a70ede1fec945856f0ada22540de81c9088a0d3404e87130f221ecc1fd82f907660da21fdc4090d2616dc1fd833b29e9219e34a838d0ce247dc4238855104e0a9c3ed889b0d22219c91f888890cf015c4338934913747dc41887fb2516)) (q (ReplayFast.packedGroup 6 0x149c2bc81b7097a123c096431f83364f040e742fd85320a8c14f82fd27724044763901a858f10241ff80c100d60e342b28e8d1fc2013c0168fe50af23f9c0d0844d039e1ccc39892cf0f7e020413088e9063e3f74151829f1faa3b1c7eb417582ce05ac0b8887302ea0dbc7f24175922a05d41ce840910e60b1c0b581710a4e19bc255857911a60c7c09c8fb8863f06d49ab812d061e0c7c18d832300220094b6985af07c1234e0b8903511a625060d0819d1f9d234e81a840907fe059c0b8883702723f3c2268fc8906f40d406081390362013c1c681610a120edc3a290691f823ef411f883711a625022a3c1b1206a013c060806b02723f3c0b084e90a12151c3f88745013a3f0414a894185363efc2ff8fd0922b05d443982c702ce05ac0b8866f1d1a0dbc4a08914928713a40af4941872e3c421b7c52706dd0b0e1328295058521ce29382c7096e15fc426839710e508562d98214927b528c91d484d8a4e19bc35e474587321af21b7c57f1dca12f2163c175058e0bf631d83a4858f149c33793b90a4e0dbc2bf866f02ea0e7425b840907fe21340b38171071a40d420483ff096e12ac26b85650cde0b1c3a282fd12691d1619d85f906120c542e5866885fb23ec2128745053201540cf80c100d61efc17e87611d16019437442fd80aa067c04e87f102723a9c74984c905fa151c96084e926390b1e81a807508120ffc04b85270cde5abc1ed85b30b5e18d419d93090cd20c5449a819f11f601543a28425018201ac80c82c704d23ef409c8e90926b3a6c09c8fc48e8b11343a28ea691f7425474f484d82d605c4060807b00d63f9c746884d1fc20684226804f00ca23ec3df876127721ba47ec48fb85324ee47ec436f82ea05c40b581670a4e15e447d836f097923ee0b388a102ce05ac0ba857911f524a60cf904491f7012447d492587c20094087439d873a12dc02481672aaa249220cc41907fd24960b5816711f7043c07488e290e7059c43948e39db204e4823439d873a26bc26a84d702e2342c68a856718e9122697c842f8cf219dc60d439d82e205ac0b38527095615fc1b7cee51fc905d633785270b0a135426b84b702ea05c42c285811d5e05ac0b380c100d61af490f836f124606cc81a816109d214140dd891509120e741cb8e9f1d463a8474b8e9b00aa11042174791881e3f221b7c17102d6320c5d9891524da0e743b692d727e2099447d41758a4e161425b84ab09ae13542c08eaf0cde05d435e836f02e2059c0d9903502c205749e68011004a03dc1f08d170f223a7c74588e328ba357c1f88d7a8f2305c4244d4ef081e42521b7c17102d6030403d806b071a3f847f18fdb00aa11041ce83971fb2213414c819f013a1e44244836e91bf004446f49239fc23f8c2078e8c92430b941a2417582ea05c42938585096e1604757852f0cde2154307863d27721e5248ac7b5206a3f6a0bac1710a4e161426a81750cde487c97688290d524c14a528b809223097c74a48fb9fb240d421248f7836e04c2212c42523123a5a474cfb902723a32471cc35024a357a46fc02507c1236609a8f5a91a701bc14a8263254d233eab994ca8f4f453417e91988e0f1e9c38348c1869e5aaa45fcabd039629da158ca4f1462087c55e41e783ce0ac411748bb8ad208d407a80b5026522d611a80b5026122c622d83bd080d22b60e581c114e522a61b594a90b69226e22884450ad922562288618911314842a7850a90ff0ae411a4879820e53ca439c17102d640ac45090ca90cf219c32091d690cf477c34c48658212147c486476581921d9403348638a6250c2376c6ed23ed21869718b8290bb10fc23742158096085242cc5272d7d215ea5d92629083117421d47b78a8602723d8d3c90c3e180a3c7c61f0c091dfe35d84bc8efb0dd41d2476b88721422386c77725c51b761a593328d47012c7d5467f8cfe1df440b45b9809e1c322b4d2930465133603b8073051622fa265c0d1058a11bc3e6876a81bb03740cd814e83df097c0f78602884b04ec09c8fc086db163c30243038c3a1812142c52311a5086e3e887b6805f00bc4d5412186ee0cea071c52526f9013609c9064805f0234017804d01c6086c090852f0da604844db84cd0ad6049402b86352139086e02681250435088e8a982fd2339086e071804d05f2015c19d908281c7013404680e3024a00bc090852f0dae0d4c4db85310d0a025c16e83030ef61dbc3c187d1209e086c4cb899b0a46122c2858145044e252a10dc2f909b2275c49d802f024214bc36b888f0a4a02c4057838103b70d349be41c9a4da534c78040e586a65852071c08d0d7e013427080e301ca049445881bd8a5619bc91e40e5809a0b7404684e1024a0be401780b3015e47dc7c88829104e0d4c3b787db0dae14bc2ae92410a46550c25b970481c7049417c8097136e016402b83392a06414475b906701fa12dc16e81cb037a072483e8991006647dc7c8856710520a8c3b7836d05ea1e3c11d9370809b025c4db805900ae0134297812101ca038c27081db10ae0ce448f89432a06539c0e591f70cee03f425b90511dc643741f994152abe43c408f821a83b701342978121136e03944bc80af00b2005c4e191f710661e7c111926881c7015c071892313850396026852f015e02cc2ae808d01ca249409089b7005e016402b83770662) (q (ReplayFast.packedGroup 6 0xbd244fc201113e4bb24efc61d2ac20c0a4ebc027004a0bba4e8c52b2b65272e3598872936f26dc656851d14c126de28c851514c526c603b8079272926ae1ed92c4934b034c95c410185c60404179436ba9560dac30242838cda0a0a4d1c40f1cc9266e4018997aa1e193c2d44985819603247254981abb657045ee42838506083a4bec64f05e125e6335833f1bb5219e306886692e74abc2d249698cae25a24b7c1b90afd25b655f81091b1525760838aa2832b03f435b86b90cde06547f9467f86ba19fa4abc3dd1bbd251e3488330928b1654302494184024c92491c35523de0e441249526922b022414849118cde0d3c9e548fd86fe04b247dc329065a06d4b69812c90cf080c43348d38cd2178c94988d291d3004c9bf48d3856e0c64117488382922082439c20110cd21c631495868ddf0d8c33c92590dde4bb2436c46508ba4f72429c2e105e520de339860d2bd11fbe33785230d791f8e29a94f68f4b19dc29892388f2319f43f1926282bf1484294815e8ed31aec14643d1875a10c43d283d08ecf2e341008ace8e63012425d424b8b2a580a10ac731042a092a3a4c2690186489239dc04125b11ce607580ef0a151cde29584c08e6b186c9ee47338d721adc0c8473182e2092a381c17102d23dda361c65f2d75152e6828c7106c6304a000c44f0001151e341821f2dd111c622a8404882f4f6c36b43fd8a3e1ff21cec39d02da05a47c9439d9efe05c485642fb85f63d821b7c2c31ea90bfe7b38fe502d63fea17dcff702d63f82161cfd502d63faa125cf8f02d23dea10ac16d2151073e10081fb16f105d601b826905f63cd201ac5270cde48f401a40d7847a41b201ac5270cde487c01a404d839e1cdc3b34035806a12dc12580d7042a01320a6c36f1e4d035e0a6824b0a4e00d425b857f0b0a05d42b2866f071a00dc06b826700924ee408780232de60dbc78740d7818221b4438808101ae1c0c39b81cf033e0674845414d829a092c2938035096e16140ba83ff042a013413484271475085617f8034829b00d425b824b0a4e15fc0ba85650cde0b0c10a804901820e349dc8745021e228401180db11c6066c0e787330e3e05341b796f31e1e0d0478e42c3818200d425b824b0a4e15fc2c2804902ea0e342b2855f09d21414471819b039e043c39980db0e3e053a10ac3ff0afe159410a404d809a3bf210ac409009203041c688a1021e238c01180250336073c3998739259e1da43a4839d07fa0b0c10a43ffa0ee04e478d43fd84be0ad4a0c83e0842b085409c9070873b01949f38efc842b0854778436f8272420a17fc04927790bf611a8231062a4a4a163c0ed021d093690b93e081c303840a7424b8a4e00d425b932f0afd07661a6819281bb528c12f40358a4e00d42c2857f073a596201ac1d9018205d401a8565071a04d4126806b01ba15e475782c7206a23dc1258ed31d9a3b5c02a8441061e0c4c7678ec9033e0a8c95142c7818215947608ebd088211c41fe40ff88ba0bfa06ec4ab09aa0764060817500f645b401a8565071a04d412682c700d6149c337858107fe03fc7628ebd0f6a068402a844d039e1ccc398871f259e1fbc3df808101ba3aac17e836f1d720a649dc842486df06c49e842fd84c206842af93b909d246242a4829904ca1afc75c8eb325c20c4449e40dd9d8a051406e948910a503fe26a85270b020ffc25581d9018205d401a8565071a04d412682c7206a522407f824b83360dba07fc0c1206a0764126803502ea01ac1c685651db63b4c76a81a100aa0ebc0e787350e661cc4967949701020a4c13080ff00160744125825f1d950b1e29384d724e215fc47b8ec2849b04ec0ecc0c102ea0e342938565058e16042c284d509ae3abc17e81d9005a0dbc0cd819d124640d43c88fca83b3149c0608175058e161426a84d705fa1604757838d0aca3a8c74f844103b2105c74541d99d463abc74f844100aa0304035838d206a4cb449180230022009406d819b039e1ccc398871f259e1efc0a6824d010200dc0ec83e0849b0a4c130824d1221105e0ce8f71039d0bf62c085851d5e14bc03d916d01820e342b28a8115120bf47518e9f0882151c745819d082d151e7578e9f0882030481a8e8d0336105e0e793b50e750c7e22e917285fb19dc44180c100d6159409c831f039e1cc417e8677108e215497682a7104e1efc3ed844f09a50c7e33b819f108e0bf654593cd1506121c36142c780f645b40ba82c705fa0c7c20b819b0342250481a8fe6882f03040ba807b22da0b1c17e802d071a15941b7d39d039d0c7e09c8579073a3f3217ec8e90a4e15fc75384d509ae12ac1ff8a811d3e132474590351d1a23f4a44887315050b1e23380c100f645b40ba838d0792149c2b2866f058e40d41b784d7095615e418f8941039e0bf43988e8b1d4e1fbc22684c90a962ab433984170d350bf618f802d00aa40d4060806b071a073c3998731259e020413082fd02723f3c226854711a61efa17ec055206a030403583ed106e1efc46984c905fa40c2469c2fd1f890c7e81a840907fe23ea163c40907fe03040ba838d0aca19bc163819b039e1ccc967831f28ea3a7a18fc38d018205d42b2866f058e066c0e78733269a0c7c46988e98af23a92469c8fd1d4e157c226846b1d410c7e1c680c102ea1594337831f058d21ce2768ea0873b) (ReplayFast.packedGroup 6 0xebc1d68f611ebe10741f041c5887a118c232845f1ec23da42358f62813317847aa805301e23d3c0368293034a02640e285c7087a118c232845f0e263d847b48f630f8a11aa2e3c09901ea03cc6f585c7003a005c20d80bb013207140788f4f0bc23d54012822b0ea61fc47b14753804a02644078e0b1ec207140788f4f00da0a4c0d285e11eaa014c07980f5003a005c20d80bb04561c4c3e283af00a6106c6f5843309d2204c33485fd0ea5204e3658562901f02640e280f11e9e01b414981a50bc23d540298025003a005c20d80bb04561c4c3e28f69101e3d8c276854988660ebc2a4480f9e9e1fc602985ff0ea71d4c7ab422b84563da422685499c163d82115c41b1c163d842208f6508fa18742b041c5802e007420d80bd019602ec22c8f64813303c47a781a50bc23d5414980db002e007420d8f6b045602f406580bb1eca115422b8f611ed216f436080991026225204cc0cb1eca115c7b484531ec613b404c92bb0fe2053c2a481c51ea108ae7b5880f01e23d3c0368293034a17847aa805308961c4c3e292eb0fe600941158f691c1a16f47b088b108063ad47b1841d1eca13b44218f5e9c1b1b0414988948457112c01293991ec223dc2f08f550b7a014c0788f4f00da0a4c0d292eb25560be4706822b04523d5c0e98ea31ea652047ac444b889e112c764480f8836203c3488130901f03d40798deb0b2a19a22f0ceab101d176e2ed85e10cd1236620d8130901f008c117429391b20a4c011822f11b2203c7b582a71d4d203e46c82930046203a46ccf55052e3d6420d801d0526236473982a31eba005c7a880bb053a3d5c1528f6b004637ac91d82d10702504c1768ed101ea3bc246ccf55053a3d5c14b8f5905463d741528f6b0526106c6f58ed307160e1c1768f51073617f4b69832311b23d32769c2a50c5a3daa768c6cd0bfa19a2765c6d30cba180a762c1a11d893ad6210938a908b04b420dce73108a3d2c7b28ecb1ec202dc208841b1ecd21167a58f65108a3b2c75a48459ce63d44422806d1e9e06bc77848459daa3d544228f6b1da621147b58f4b1eca032c76c8ed51eaa0664384823d1da1032e0658e729db339cc2db8ecb1ec23d2c7b28ed51eaa014c0cc8ed91ee250fc7b1807124f53b6676a8f5505463b627b8cf671d96108c7b04ecb9e963d9476a8f5500a606647658f4d036a06bc0db8f5d1e9e3da47a882a300da033c739840f1d893db620593a29e973d2c7394ed99db23d727a5c8450c6a3daa777c0c91ddd3b660da8ed88837106c7af4f35883e11c2787c0c91ce53b5677f80b51daa3d6a753cea71eb93bfe7a88e731de304e47a64eef8c763d62422cf671ea202d409c8f4d1eb6211476a8f54908b02dc77781391e9a031c0cc804f036a3d7415381af1e9e01b497587f3036e3da436088950b6e16f44228f609ddf3bbc7b34ed586263b52777c44f088a112c7b08f651ec6107c90a4edb8c763d9276ccf4d02723d4276bc50128f13b561178023025d3b4e14b8ed18c6e3d62767c0f32d693b2e7a881391ce53b267b188b11ec13b16221920a9d83067c14c87be9d7b01bc14f92cc9d6b10fc2228f611ec63dac2e788b09d670eeca2f4eaf8196019a755c3131eb53a9e1868f5a9d4708f47394ea1833204c274fd41d044d0136911838f033e013274dc34f2475171e2e685c69d1b0d3c04481969ca75844a2a95f88e1f02eca02870f275d341e6838f37081e4752683c40b081a3d0a660c60d17892e9694495951ca5085610a94d08a97152c660835518bd2e4e62e8d0106aa32f25bfcb7f18220d8c6374b7f86ba0d6c5ff4b7d8a960d741ad8c0096df2df45b78b7f06c62e925bed69116fa0d545c94c039806341a636d1f318b9303e607836318d9394e2c485c4947f040c0838a3e9c2314948744e05aa6a3c7a3e5c0cb0f9621726f6c0cd258d35ee01381eb2d0a0f9237bc2d30dee25e22efc4630bbd32b6336935a8bbf57c42ef8027080d1bde33582d3067e1bda4d1c9a31cd51bde37b8cad0cde0b4cb158e1502763a2a37bce8d0196394c35c8e11006219ac33782d304c20cfc6f68d7b01021c0437b8067047638cc70285ed2d8135ee33581671af53a3633582d3067e3a326e6c40d1b99394e33584090cde0b4c19f96c09bdb19ac19f8dec88df19ac19f8e52886310c423747c9808a19b43378e9a88631f249a684309d370edc1f24e1185a6384465682d30cd654fc337813b28de3a2a708c66b067e3852656c66b05a60cfc7088cad01d2381c74ac1391c293a3631d8e54995b3844169866b19593a2e335833f1bf5384616989789c17118c2034e05a95652a41474dcd87ba397a6c5c66d0cde0f726bdc66f022632b619f8e15027637ea550c107154113f60d984fd02c12ff61ad835d17f9328665081cb03822892650cb19037e28c2638c0f702b92b9e1ae8ae698273104650835519d12de6ad58b1a9503115cb14856094ef072c768856e94c713ec18f4a218026009c1f14a1f8cf24db24dfd1f3249647ba17fc9bf05fd287626a92e892cb1aac3568964943701cc03b93a4936b13544d749a9936a26a250bd0ef027241ea50ac685024a52f2507c2df2719280e7be8fd293ff3e24851816d1fd127de24384f093e705b47c542fb9f020bea4f8c0ab015201f41c049e180f201dc30440218042003c1f042438486)))) (q (q (ReplayFast.packedGroup 6 0x1302690cd211a6a14e46964eb18c0618242318eb08ed3083c10981e10ed112a628284a89087011c937446d821e044c0249444889311242b588432ce211b21e0c025025e0c7419283c09f7f01440d492ea9f730d3cb794f93808a0edc1f040c381864cea683c1b128d10cbe061832e8c2f06b436086168837341c20d91d0909f213c8d84f8f8a4e135c2be4f898cba19944ef4f81856e08d27bfd23525153df675582909eef14e4a244f718d0649627b5c6231d053da697791f69ecf0b4c7558f129ecb39fcad192609ec7055c2fc4009839600227b0c2e524b5214633e835b261621449314f5f89ae12f27aec4d7025a03a407a89ae9eb7410c95884bc888b14a41a6945108893d6607e9646823f048c08f92b49eaf1b6431c83a29eab1a94a914f538a3e4a3a20dc41b23b93d46adc937288670d2c2194f4f83ca16c49f04f4d82125c0a7a5c1090a3e05e224fc49f01bd285e50b8f1c9e1f43ec84381391e551d2611c8748833f06840cf88469dff02ec2ab862d1d953bc69e8850c9ddf3b8405d8559082d3b862ab93ae91fb1a3c19488fd06593b7e270847909c53b7625b922e9db701bc96f4ed993ae0f024f2c12513c93b5602484b724620452769c2df05e90cae195832d056e03e2768d0dd20ce04e47814a778a5e29da40fd26706011c1e1008822879f1ab4172881e807300e41e787070105208e41186b5100e1ddc2d3497d8c1a080c401876f0b4f25f42d349018b0e190448086048283014402781409d93146cb224eb586b61b1a757d24304ad3aae107932b04253a9e9b286089d1304e474446538b121a0432945ad85be16b2751c5d110fd18c634685530c621b4a750c67525a539ce34087db101a4232484c15d02c606cc284426592122cca03dc07b04ca01fa706c3c12439382e15b93a6921324245954aa182062a826f5c61d1d0536869b586d699a70d541b18cd29b3b114c21d4ceb889251ca323c81d0c8e16925e7c34b0fdd279e020935293cb040c09e963b1275277e1e0840293b714d4a2948d98c12225622f9172908b36c46e048138aa2384237cc2010df20bda407c68d0d0e17e23f8c7f1101e3b8411d90da901f08fc11c8ede8fe3434c76e823d21a11f2e2ad81b9028d1f16100875385be4b4a3a1c355037e4bda384c6212741191632391fe8bc319dc6cc85db8e12149c3378da10bc219dc33c8c430ce21b541bb8ceb0bb60df41a986d30aaa279c33a8d9d13ca19147298bcf0d7a16549f589de8e1319dc3848d7e8e7f06fc50347099b42178433b8679188619c436a837719d6176c1be83530da615542a989e713ca1914729873f179e0424384473f9b42178433b8679188619c436a837719d60df41a986d30aaa279c4f2864505e61dbc3cc8391057a5022384c9db154d1be67f685a88bc3368433b86750c4636722edc677168917660128015021d171e08381031539152629894a0895306ccb1b446b8cbe199c195444bad921812222c34d074110ce169839e8837341c2088f3c880f147c08494e909510c8e048818c855f06e42b042a98cca1974194429382261ed212bc34d074508ae2769354845301147d5406180c23bfa103c5cf2905071601984110f95052e11d81d300623abc103873f0df103e6949823080c3018442240f188ba141421d40cb88ae15e42ae409981ee03e42ed40619dfe02640308f6b05723d5406582b51eae0abc7ac8ea3269e0be446c40cb813201847b582b91eaa03c47a782bb1eba0ad47ab834103ae0a4c114874280c3052c04c80f11e9e01b407a80f3052637ac0e28f59055608ac03080cb0ba63d82065cf5500a6113c98f80cb1db501861158743013207147ac82ab1eaa014c0788f4f05523d5c0eb814b00da0a4c225931f04ae3d8404d80611ce5095e04c80b9004a101a115c0f11e9e02640e28f59055a3d741548f5706820aac7aa81d7052608a63a08256838b07147aa8f5b062623620e2cea3004a0714222844f1eca3ad47b041c59e1e39cc0a580f11e9e01b414980990172009420d81c51ec216f49db8228838b101c90e85b708121c220a5c0f10ea63d3a04cc0f501e600946f581c501323d842e984068133052c7b58433003a005c20d81c5017602f404c8f5d0bc23d540788f4f052616f422785c6829710cc00e80170836071405d80bd01323d742f08f5500a603c47a7806d01ea03cc14980251bd615243f88f630bb20c8c11586690bfa0e2c7ab82f903ae4d3c3a192dd0e824d349668257029611aa191c41b01320c8c7ae45d99bd6106c07980f501323d743f88f630b6e17643e28f608fe317ec19186688f8b10cc00e80170836071405d80bd01323d742f08f5501e23d3c14984470b8f171c3a9c19b1ea1171e036822905f24d5a2a4c01d002e106c0e280bb017a02647ae85e11eaa014c0788f4f00da03d40798293004a37ac36686d10cd23da40d385fb1ec6112427687130f8a11ae2ca854886471b34191838a886717847aa80991eba39cc11e8f5b275a3d620e2c1c501963d947778e72838b02647ae81c51eb60c3c75041c5887a17847aa805301e23d3c036829325d61c4c3f987c5038a3dac219845b08d510ce0788f4f00da0a4c21e85e11eaa014c38987c5038a3d8c7b5843d00da0a4c02987130f8a4bac3f99419086613b47b4846108d73d842de8614886710f401280110866) (q (ReplayFast.packedGroup 6 0x8ec8b440598472375200dcee31e5215ac7924019805e023402c801905a6006c74b87bd243e10943f8401b811a17cc1a580a1001a14a495c8f66803317cc00b820d08f2149c37685750a521484057815f001a006c00c8211002e0444059843b00b6015c447890f1f7a40148038fd304564032106ce03125e003400b810f0032083404685f3121e28744478df32772400a497c00d002e380c0878019041a17cc487892f143a223a701c08d0142005c0068a1d022a02448b6442580b2015c21290011c0608f46e55001827204d46e34e97811a0d2c006801927be1af2497c0591ffe3a4411e9000923f404474b823b2001239602b960e910b136c93840b1824a0b74af5408d811a4c0c05844c78a421af206bc523285502c605888e5098e3bf448f80d71e35131ea8f88e5047a035c94840b1803202c40068213011a17d419f40d7805e02c431d85f3143a5a02058c02f012e02bc0508017001a02c406b86f70c7611a444285850a4e057c95c811105fd035e06b8979016211a449740d781622394046801701ae04dc263929120424cd4460833e898f02c44728059002e247c11e91171c7e405ca7d96872669035e02c805701ae41da058c8e5098e02c4050805705b259f416083ff87fe43b2948c8e500b2449411d9146934313a421d4571839615c2472c9a111ca17dcb65492f80ae005c006892e9a070b74ac449c386aa5b7c8f749a1a6260232497c10f2cb1247e02c823f04723c2a48cc34f05111c662c486f88ddb17ccb40414d8dda147c919408d80ae005c0068d030e3202344d084c700ae247c98080fd1e82015c98080fd029a016400b892f24da0bcc48c82db11f924be02c80570eee1dbc419879923ee0e4c4978353064d247e26a802e8e331c644e1408d9342015c48f960f09aa0232111c2232105340e08a87b493431c64aa7950301fa025c4cc85671295264627191a8919712dcb58471980b2025c38c88cb00b6003400c85eb0be22684109899f1a06080431b8992931f26448954719931e4aa490687192a05263e26380b1015e17dc4c78389252217ac94f835d2aa14a7e04b80591342513c46552918bee55da82ac6890d4d340e02c8d02931f00bc906898d89ae247ea7f9502918f0d74a2744c7aa9a131c2f6898e898f131c02d8059123e26344638993a256444c4c8c5bd2265231eaa685f32a4a231a4c6c00d00324154aa6491f9322015c263805913260d4c193891f0c1e19d4aa685f3118e263410f92890b1258624c9c60f0c3a264440c8992932355342fb8990a51f1654945c6292a5549ee11f8f0a898f131c19f4a1d8a4e2872937c6750cf22bda933c6030c120ad406e51fb91ee4d5c8c14ff9aada0bcc3258651295d3e5e35991fa9eeb14ac2614a03a5920c124ffc9ff140505b67ba816d02d63fe27bac06102d23e5a560cab11552150456049ff93fe05c40b48f74892b14842938494a4b31ae41d3426384c63e72927c6d307153e0e03580711f054906334923f8a0211749c250558be6084a7f3c6771fcd1e368f884c0834b069482a83410f1a1c7c0a8522b8cd2489624984910051488e36a8562a41f12c4907520b8086084a855c47d0c79414e38286d899871aa43568cc2a0830fc417d425389ca572a0ebc1d7053a094a494c59b04b618120cdc19b034606740d490aa833724a40cd81a520a524a649490409d7701dc75d4a6b836231c252acd131a9e0f346b94a45948a295453551ff8b1208042d451dfab4236f2695c5350a6234aa8ebd32d066147566a8851f1531182e2cc84390c154746232863ca3135b4431e5165a612493a89cc1b507424aca88cc18d032e1494b6b510b80de0a54966510584063a82874d2f5048d438e28188a109fa12f286dcd750c1a2f0a869c2012bc2536a868c34f153142b6436855c843748cc10d8412a153092c39a82772d3d428e347854f0dad428630e86d2a13719ec29a9262903f207c1c950978ede039284ac1c1020649b4b1d95d0a1272b9c642508d8dae1fec2979336a0f318a49ee4fe186b641e2072c7f70f32072c07292689b9337247f04a0b8a6a282a072c0e50add421e0818a58a10b4e541b6907f88be10ea83ec23d04c941eea808386870b1aec22a8384a0f30e4c97e92eca0e308c4a5582ab051541be0838103154941ae00e810e822f009400a8116a0d309241254f4b829204247a54a7b859a18f2522ca4514ab295453d8363148d419e28c81790e561c9c922924d28351e6e1c987990f361dbc415940ca0bf53a4457495d82062572828c10320612e9633a8ba4a08f323428e8a5a94ab0d6c1aa8a54a08b071c8e45043a3f2522a195c665065540c60df8a0ea037219452d5019953621946a94ffb99aa21945374f4baaca3d2a7f9d02321de04d483d429f85460a7c89f4feb94da072c542432f82d60cba11bd1ed046e0ae41b64b9382d2472217ad4d305e92dfe5bf8b929fd324242874fe78cf219cc6254db99b6236e27f0c51b2b493f7633e95969fb70d349654fc1816a3f027ecc51f27fd3d7e2938f5e9f13195c7c44f6d88823db20c7c2d3031d3f5e291940a9fab03549f243ef84720fba7e8c04724553f3e33b95929f97147cab84fc98a3e425a7e2c67d247d3a763068e9c84e718341394fc186f25382789c52b2ab91ef684987bc9a6b0d2c789459785d6165a696c3b5077e) (ReplayFast.packedGroup 6 0x43da39dd3f51425122600c891109121cec5d8860d172a2ecc5d78a7717012ec66678d3f1a6e31fc53bc1cb2aa51cee24480191222023439d86b50ffa1ddc41491f32b062eca39dc08d28f634fa244c0191222122439d860d172a2dc45d98baf0c3a43341a98a128e77333c69f8c1f1a6e2ec463f868f039603943b792e3200e09ac53b44898032423c488808d0ffa20a4244868f0e7633449548d3a8e7747dc39d508f811a333c60f8d370d1e4a9a499ca7d003219bc2348d112022344400c866f08d24b24499873b1a5124ce0468933011a423c5d952dd8c3a3f4c969d3f30da624be497822a891302342448c22a5930234641908f18f127960e089e49ec34b247b052cf9396289a965d0790d1a3472962c019150e147428c8d3702be34ba60dcc2323ee306a39cc73908d905ce9418173140d13ae24384eb099d296652c851d18f94b0e53e851d1a1d4b060dc95fd07014ae66418cd106aa308a83ad07520c608fc75b49f186ee27c483052b58aaa1b5a090c25702420e9a957c16503b14aa604692a78ffa0392569c20315a502c634280b0a5470d540e593b11ec14a7e5f9958b17011e9628a87a4a52306c40c8525f8aaa0e8c912c2d72449490e31c86d8a457051c2fc5225902a4014b36521181a6024a8facfed23fd1e362ae80a72dce1c3a006c00d0f193aee0068ebaa3e300349155169801a4892421c00d1085459600691649d6300347584d07801a341a222c00d08893bbe0068eee9d4f00347534eaf801a3aba384c00d0e11457600692c2845300341144eb3801a3aca351c00d0d451c3e006870e982b003460a4417801a105a165c00d0595418600693daa0430034b4b5005801a50127d5c00d1f553f26006969c9f7b0034a034f13801a4c2275fc00d2cc53a5e0068f129a4b003475f4d19801a4d2a5d4c00d28d12c9e0069348933300349f54973801a484240ac00d248502ee00680ba805300340144805801a47c23fcc1c710c51c368fa94428ca714c47b440198032342210ec70d1015006600c8c750a263ef200cc21d0ca61fe43438deb2aae4fcc00c90111a26342c241808d100a3bfc60c480598ea0234132897315d11fe64028a870a3e2c9a329cd09133231d410e88051a221fe42f5800d0a421a1c770866b0c3a52cc9f995870ab213e427d8653275624f49a4863d08ce342c6628fc914f91fe66888c75100a266410e8fd3201a17ac29786531a1602342418cc514fa344c99b85890d021fe416f8814900b266410e8c75100a346429283e7175217ac74b8d1a900b266463a8805200241847de4b279a4a31d2402c99918ea08747e98525164e401428d83e7011a17ac8088ba7103a20146898e7f04ca54ea802c5eb0ca7348c2418652964f333c343866b0d7a4fcc1a78353164e0b7c7298bb09ecf1f5ca25473bacaa2eaa2bad1f71a45127615993f2843b342439d9005093a2664a598deb0aea3d9c688821d20223d2c68a480f8006575c049421d801a52cc30e834b27ee58a423f80d5043a598c69a9317101e17e483c8595202f48542f14f67801a52cc2a785210eae5acc7b3473b93321274399c00d069a149430e94b30d7a195432b8ee127e61b4c30193db0a0a0b5c399969503b21cec31e5001869a149480086bc893b127468a886514f915d600680b9014e02dc2ba50118c1a2e9a806c61d0eae1b4c32f865d0d1e142ca2c8302a00f18743ab86d306a61a3c97b8c1ea00b147c53e5001801a53342a786590caa204ca03449d933214941ee8c751fa6418426e8d112002398435e834f174e1834046881d297250d4402820309394006830808d119a342c16f8e03211d3f4e30e854f0dda17ec3ab865f0d1e0c0ca2c88888dbf06fc08186de9f7b53546854d25a9aa34927b3c54f09c615f27a5c08d09113bfe1008ecf8b120b74ac894949d2f3a5c590465385be023469c8b251a46536c3bb86529d2f536c7f68e7e9c07168ca884dd58b2a497a68ed21524bd32b60df8f4a9333267c6848d111a1a145c242886d1a261624343861d2b0e4fcc297835310da344c63a8d0d011a342c34082df13312876006946b27d654f2497c2b303de24bc49e422ba75608ac181499f8bf221b60068937028e06e4311868d0b2a1cd4125886d241224bc21d94692a56497c469801505aa32b435c933f0c79266640a93c30f0a10b41a18249275526362ca873510da48244c6843a92e71624172868312e5263601395a6929700341d0837b05960e9a497c65f270a48fc9d7490f86960e9a479c3db1f6a1302472c095110e515a466cd1d2cde34fa3b5c00d244a1dac01445fb8a42153c331865d0a1217ec376488fa4ca4cdc1a9852f0ead21c62c7830282bf148c26b815e8f7b00349b246ed8a9e1b4a2bac4371dfd1096254860284571664420421d801a593a108cd09021229f20afc54f0afd02363568c74805f00dc13381d501024bfc12840198b2a1a2433588710da24f7491f921511a5005e767812c801b00bc046800d002e00640af810f041b0d34b55415f843a057c352801882bf2394017898d00310446206915c8167149c2714097a366454c2de91c2803300644664057869a0e9a00cc0192a9e025c00c808d00ae26648fb88290ede00bc4a5852725c65b5410088f3133e02be1a5952c8143041c804405789c6015c00b800d022a596202dd13d1e8e))) (q (ReplayFast.packedGroup 6 0x215e354885687df14544ed4037806e0fba322c6af0c893b0633c853a80f70af403d4d7b819a3b022c5c0131af50f0e1e18ed6809b03340264001854a00021e5c3cb0b161692965ca7503962aea527c1cb149d4b261e68c27024a351a8b6d5df1ad529ae3338a6b1111030e03580c283b314a48b680eb03b122be4578d9a98fb31f459552c58a322cba961c45708b2493a960c6770cf2311a95cc2970ec94ad61ec80470985333eaac8ccea14b19e433a8c5a96fb4b8cac08bfe93e70a94762454b96fa152a381c5591fad0dbe1b7870313e64292954d5a91a99477e8ef8d4ca4bf1b4492f50ad8cea42b294fd6691ad530b6616851b184d4a0619d839ea47b2a6c28f8d52a457335428f8a6ea4172cc428e8a28a3bf147c54a461788a2185a8ebcc270a3e29228c4cb2b0a3e28a2882c1c724c142b633b8679189134de69b8288a12f147c084959894d7153c53586d68c87190c32484a0a1272674362508f8a423fa27b3d6a502123d9c3ba508383f65472840c67905ba041ca085067816a57f2779d0351de60cc280bc34f2a59401e1b693950c5a10ea7c7c68f23ae23b27a8c0432e013d2e05a80169b7f0df431390cc8b1b0f542c64da18a5248f2603c0ef2d610e5e1cb86bc8b1b16341ed8c069b1314842a885809a7f11f423b93be889752ac2254a83a06a2a0a69cc2312d92229269bd375051934be2988dbe9a4f14e499b42ab85560bf2691c68f06fe4ad268ec0110121334e6d48dbb1e02363a592cb251b1111ae23580f8999f477c6d74cc98876009c12f4cb183de181a45cc8b903b131fe7f480eb0a1d31f628d8b3098f3028cb0d4c2586fe0df423a4c1f8cde19a260dc66f091619a2603c66f100a305223ac47508f602ea5d9c37d01752ec62b081b30a1d2ebe84081391e492eae144920b05192e9e008808b22311cc639884bc972b19cc28a853524712a162458a8488ab11547064b25814232d257fc1b901752ba647684651d05194e28a865295cf147c28b8ab288db19bc26a942f08da16540764a87a5c65154985454d8a9a10dc2844a858cde3d42541c0e905fd29b61ba80ba85eb120c08482f50945296616e94989477267c68a4a1f86a61b7250ac8f72105267e4908c751a22250458f492f8872180a496cd210a6a15046914921801a345a40bc36323f24b5c490881687f704941fd49218a5e24840a282848f1b09244804445923a1114a10442f885e301c2178cd318c510be849835515ce309200cd01727b90036217800d0032122619983771d06057e31b83a480331e34217800d041e12240af80188fcb149c26b920d26fa0e5c3e5ccb124a9057e343866f0c3a4fcc50f958706f208d43f2852302be1fbc3a283970eba2c943e58a268f1b10bc00c878d00191f2e57489e516451e361a5884d179e1a1c30e93f32b0e4fdc1bd964c891300640de800d803210bc496878d09121a1c245866f0a46235c9f98a1f0d7a0df449e835106064eac332859b2b9608c435288fd0022042c46f800c8f1b10bc49687cb09121a1c30e94b327e6561c1bf837d0f1924b63e58019085e1a1c496899f125d24b621787cb125924be6d0861d27e60e0405282ad231124b6343861d27e64b04ac347cb89120064217815f0f9610bc34380190cde1f9630e892f27e5122600c842f0d0e244424487e5125a1a1c53e8cc51a1e071c16f8b1f04024fd43b8499f8ab2460c0d88284925b318c52c8c7d15fe421c100909705ed1f960af85748f97561c31a8f8e8aeb1a1c30e93f32b0e06e430e94b327e608ac1598a1c89130064488842f0d0e333c9628c7f150e122469b81030ae9122600c8911150e31fc217852709ae057c2bf8d2f0a5e052408181bf20cd10be68a84890032344421787cb20222f3c68647cb89d2267a217c92d142a10bc6888489003228ec0b38a6d15061f2c28e87e5011a30745b8848b0a4657ea3e5c2df143e1f2a541c08d17e62964a3d4a6d803219bc0468bcf243e3074289947a9477122450a842f1a2200640468a6d183206f451d92c3286d29b65e789111505285650a892d925a122250ac42f1e96145468747e58cf2023497c47cb975e441469c442f9a2212243e587e5125a00642178a14943f187434685951a3a1cd2217c42f04061d4a50ac42f0cde149c90f954514751f9600c866f0912149c90f8d111702080c3f28c7b0a9e24dc4768c8117e60b7475047e5803231e433784890a4e487c68884870fc924b61bb922a8fcb2e04101808d0c3a37ac5f982dd143e3a842c392cb19011f2e00c866f0912149c90f8d110f962e9cac58c188f970d3448e837724be23b239dc9370f9642b22bad09724d9122668a848918ea159e081928289d71f9427a4489891213ac96184eb091200646888d15122213942b3873b125a1e6441491f7251215d4693814706a649a4664492d8ede24b239dcc7d18f2080c28a86772abe56ec63d4567975e2eac5c085150ace56ec5d644eb891213ac54492cf150d13ae39d82f91a220064337846909d62ecc95c8d292b060b7450a44eb8e7619e417c8d11003219bc23491f3253e20a441387830fb60b9417c80190cde18747e992dd0cba181412491ef06923324b3f84eb19951cee68880190cde11a439d868f25b924ce1a9938e8e772dc45f98c1b04064a02244c93309122a245368feb150a1cec347833909ca) (q (ReplayFast.packedGroup 6 0x8c05a825f0f1d51ce27196f4a8e318345b954698c1a2b527bfc5351efd519eb7996da997f32fc8934b1d804a008c5da86051b3a2b8412f4afb94722c7457d8743161d519651c851916ad50361b6941904be02e48b953e18b1e50329dac6350835133603991251f3e1332819cca120652ece1bf8bb2a69f0254049801127c14afe30e93b527553d4e31e84790bf12c8e2cc861d25a64eaa590d34f257e075a513cb21144e2c8c7a98b28a653198c2da84ab26513c1e22c84570db108e639e8f0704723c5aa2fc61d0d1a17b400cc5950031515e30e863d219711d42fc48bfa2a643dc7d991c32366432c0b585bd117d24be30e892e8bd3163c34686290bd20062138d65704e11fe656d8ad715a22b643fc8a22a8ab1b3c3688a1ca8a7146c5db54519cf6095a319c3790c65513e33c82e52985512e05282cd056634daa24ca990a32359aa1bca230a3a2b6aa1ad3570db950c6332866127a20964181542d8dba1874a15c37906f6508e23a93f6a62b4c5428c851f167907ae11981e703d60c0aa10c61d2756180c32e849ca83b18742c7836d2832507421b80a515c217cc23f541da8fe2fac12f541b8d561ab45c44a479f66454c81590f7194205c4523821f117d4fb61bd815c8123065c0488190a48318a44a289372c4a09649f650798d1a165449b924120f1495e92b8104857f0afc6a2540d9dd616d224ec49d27a1502e15d90fca207197432f910321f950262938584919b302c466478f8f1e2ed2a03c0b702c14f4630e93d127e50f1e1e38028a80b198c2cc83e109814e5680383b727291d2635586ad191508963a482249faf1b2c7eb53ff93ce16129f6c55507014fae06b942f0852139236dc25f247602d405c862f24461b6a9f0c0a302b94f7600a80130c5e18b412f843b0c11181e30286070b3210ea9edc5591c214f6621a862d0c054f469d386d2a7970c7c3014eeb87763baa9e1c6cb1082180a9e0c7090c090f1e8b483c6a77f06dc9ea8284a77b33046bb50fdaa9243f4285492fa2c201dc3de892f00514ed627d86d291eb187447a8c590c7a1974b79830291eb31646ce88f4915f512c45752d3908210ec36c80b70e09440e15d82b30c093e4646b91028e3b1c740a94e0b8c521a3449b8e0b0da90246022809098b318749694c0f85ca0d547c84bfd98b22ff460753998c1a2ef255fd399276a072c55f53b78c1a2e5a881c7bd183540ce77690ed2222438488491032066103400053b5a73229e29d8c58f03e249ea409c813017505365228bf726fe05346015373a47a4dcc915536fa87e4dbc3014c5386aa314a9cece892a4209a41ff536ba87e4dac013939ca75b109c2c24385870a10129d2cf3312114e860979300a6e315e41424363a6e20d8c1ae8c64a6e32fd41ad8c0899fb21f48b4850a812302440cb4cb99dc64dc487840918122028c0b24c59997233f41aa8c58a73b16645da50119a9a18345db4c13a02234421e3c439078d302e9ce93a11b212fde6098c0b06b60d745fb48f58cba2ed2461c8c311e94e861e68d74a73b0f346a85399838206fc67d538d8cc62784402537f9abe30a41ae8cd6a6e70d748eb5371881a43ca9b6c68909c94dae2009203287e02e46584bb5976a180a9b2c0250a4610e47f4530f8d561ab46574db7a61e36da6dcc439211d36c6b02850a908b36c44228db90a6236b29adc3cd176d4d561e68d4aa13b16cc2fc4ff5804e5bca7efc4b72db10dbe1b78e78873b0bec73c840d073a01847fa816b1fbd3fdea1f920328313fd67fa840d1fed3a4e74882391d250f8e01283e29f3344641d14f73a13a51c47614e899ee63a247cc4f578a560f726eac61b1ba927fe8308f5686df27fc11d836ea6a74854a4194188f1f1e3c21d534d83ce3a8c1b6517fa2fe3c0a99dc527243d45f62ad917ca4f745bc7d59394a34f092c1b685f8a2ff453420791509e7348542e7941887633ce41d88f3ea2fb24b48e051618c0a181c03c87bca2bf4beca3383a2a24b457ca8c8efd047a44928afd14724f6445a89dcefd2276103c89b4f099e123c2a8add12b081e44b2784d15f0822459a69ecd3d1e1534868bf917d081a3c52088c1111a413c169ec823d1a7b457c20691629a5743ac5a14d219e0a3c22496c92d1a4234ac69e4f059e0a102c783411182221044207915a822304448b0484f909e4cec8d38f24a6974e5ca419586a6674ccc8d4534980ca04fa99fcaed024a2cea99dd4ed08163c7a96ac0b925a94cce793840d23651d363a68246a64f5274776531d8a4a54b298bcc8b0a32296a98aca2f0a2e28aa984c68f0dd933be33a867719dd2e4e3648b9324d94c0eb3b8c268c8f1a64414882b1006191a97ec6ad28f5129e32684a6943703f497e428f80ee01cc147491594362c9c48a80baa5ff121cac852f786aa0da40b492f6a5fb0f2406b4a6b94d619a297ac76f25df0804ac052e982060bdc11f8142a5cf39ec43f863ca5bf03f43da52dd9cf608d443f96c4a57308f495c52cf847a45ea965c2011621483e1e684a4864704c4a2d92f301460c8a527d67525e65a2a0aac12f02aa04c2523ca4f148d3e0e96581bf2ab633e21dfc3bf09753b5e1a596948c8b18fc322458b83be162a1e1c45d078529ae3308a6a980f12c460343b98772483a4edc06d1f05047e028811e8e930a5c3a448d991b21812372c0530dc9) (ReplayFast.packedGroup 6 0x4cec47282f90916306c18a831713fe008c5da80351fbe03ec282815b0b0211f49e08249135d00d68928e89231e00d487090d9044a43b24d7c9af01f527fe04d858f0a7645bc1ed89b107aa3c4c60d83150916179433685272772368499d88e5021e3fa49d8942f0bfe092431e8579050a26be0a295c50d2e20a43c189af006a1fc49f88b00935f01849f888bf8206296a29dc09b0a7620d62c7916f0cda34d402295230dba55ec183831107751e961bb83a08bd310a49d6453b813637ac3368da122de0f2434a853b05df462434e82ef10521f447a6453ba2de17cc2f2947886c719b42c784c728ce5b0c5da409b8a7617a48b7809b06c61a540a58ba1220a0d3c317869517ea4a0c07e93ea8bd345bc3d28695013617a42c788348f4b026c29290170bd10d8e34a809b06c61e942c7916f106b236412c916f029609fc88247a581360d8c3a5c34f26390d8e1b1874b0cf21a6441488330ede1e0c3cf958115aa2c044e18b108eab041c64c453b81361a5429d834d069e45bc8828fd30c5d1d2e04d86950bca1d2c29585f302ae2744488833722de4d34438942107b618bc7e9900d09521d74a47818d096e4a723a5c09b0d2a17a41a785e517d608cc8b7858f0296441419b875d263a5bec13f45e997d6026c34a85e90c8745bc0a59105283a18ba2f4c09b0d2a14ec1a6916f0b1e2ed4a3391051fa65b0a29dc66d2d0d0d8e04d8695029706f41a6916f0cda44142f994eb0c3a1e3c9fb83628137052c2f48c27029617a45f5874b0a76179404d8643145514ee2f2814b0bd230f429d464385a608cc34a86428e97052c2f48b2b21062eda2f4c14b0bd2475c486810914911c0e23b89fe8bd319e416e869910521dbca0881090bca052c5f5823301361a5451495f3147a0b4c321414b8bd2026c34a814b031e0b4c0f3864386761d7230cc66d1f8e45ba0a5c5e524de17a404d8bcf02962cbc30c93f708ce1e9459646198d32209c8fc860f0fc6187459c414b82962cc22f4c5e916e617a433c869710521dbc4ad8a3c8bd31864841869d10521dbc2f4461995d63b0451445e9adaa2fd20a5c5f30a4e026c05785e50296026c34a866d0a4e01f419d87450c7616042c285cd11ee4e5cb06869710521dbc3da80fd1daa24ec804884f17e5173691296650aaa490a227d12f1e4e08fc8c0414b8136239434a833b0bca45bc293866d089e17342c286350f1e0db42458693029517368b7844f0cda0f542c789b128f64ca43498fb30b9a18d40a5836c8b9b2b846c480dd01b24f02227c58f0f6226c430e94b521561e3c83083398a9e1d5a177d0eb216605be3568b0e829b537c552414ba94624f4b7983a481371a540b7814b013645bc1c183c91fce053434b88290fa251cc9b98bf724664dfa137d2312bfe0f7c8b48db8829b026c7f3814d0d2a05bc0a5916f0b1e0cdc2f2936f0d26306c17784b704de4faa177c383233a46cc14ed37f085e0fc42a5426f909a1a5434b882723f24d3419b916f07aa163c0b789ab029a026c4d8826f12520db4014827701ee4dc431e426f8c1e18dc3ae8642829b026c8b7816f0d2a052c1c182610792163c336826f2bfe48c4177816327c236342ea85cd066e50640a683b70abe2104a1c8fab233e3eb48a4919b2186468401581a700a60a9441a426fa2de0f54842858f02de26ac34a809b0706096c137829d0ab60cdc8ce91c126fe2ff4298853919ee314c659429d9362201434a89af25e60ce4b07426f82de1a540a584e502de45bc04d8fe70d2a0ce434b882723f21e3c426934d04ee1d7431e860f0c8508de35d8290813705bc34a809b029709848b7859d081210a42138337269a052a04dc58f01363ce4705928a83a70a743aa409b84de45bcaff82370b1e4dbc2f486bf0d2a18747e9833709ba44bc8a991b323864a740e9844f01360a942de874b0c31052e89791532376052c79345e982de45bc9ca825904ff187457d83b7283109be1378e0b0bd109be0b7858f179a09bc291916f07ae19b434a936f066e4d34181861d1fa61af4806827f095222fa137c5230916163c381826f0a1e31c460d4bcd82de45bc1ea900704b22bee30e92d3283105be2f2816e8c87424c57d462f8c3a51d230fc351109905be34a83370be645bc1e4816f2db218bcb068697105220cc3e8879f0c3e4f74695927b2aea190c8758bcc9a5746243218d2aa7bb1a548b7833702de17ccb6c862f2c1a1a5c41487d107924f747a684dd25393d363598f4ca7bb187c93dc66d06a2131a7a6cb2b24663d345164a478c6e51d230fc58f02de2fac8b794750c3e45cc5da462f910e4d3430e94751fa618bc523416f9cb205ba87bc69318353f5e87b929d194105be8b783d50b1e26c4336816f1f67199c3309267087602e405380b701ba4f020b7c6951f66583434b88290f061dbc8b783370b1e19b4a3d816e9f6745bc30e94751cb30d443f748bf89ca22fa317c42909b90d8e8b7858f2bfe48c4a06862f27ba097c93d426f9fae50620b7c38322de221c72c912f1f6646745b78a4506c6099c13790b3186a325449d816f27e151ee255969aa20b17cc0ab4d8d8d263baa5e6cce9179a2a948828d8ca8f3163caff844b28ce138c8925475a8321e3c31e96e722e54a76793912f047608fc8a991810c6e0daa564caaf253a2b223c7c6350abe50620b0c16302c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c40a389370c460dec4cc90208b9b173445f81fb0ea522feaa28a408b9b2e348418bfe8733028401a86951bd652cc30e8a27117e149c4268f530732173245fc03523be297c45f8a3316923d9c59f4a27a8be3b1c12548bf806a477c45f8a5118763d9c62348bf806a420c5df40a1814222fc59c8c9504025a6250fc873167127fe91e8a9b192a354c7b38d5e917f028401a8d768a9b2474294854d1025028645f89ff122227fc45f8a27143e0b4c976882723f21a540508a5d0fc6322c4a08b2e94bb063c12c8fdb1f1a0b4c08e865709c21ec472b80bb06760dd436e40a193fe22fc5138a1f0ce629cc0508c8c943f27fc45f8a5d13fe22fc51382d325da209c8fc80350d2a287c3f18a6315f619cc65780a11b092bee08e84e114e3379c726823f1c59298e3398b0901422cfa50fc673164922fe53892ed10521e0c4ff8035031e092450f8afb179e2c0c4a088bf113d287e97688290f06298c5e78b1314ca287c9c74b13a5da20a43b7893f196a3dfc6574b03960228a4aa58b2e95f74bb4414876f14e62bec58096a514512bee4a082011f96296a538c9ff14e2291c564c67314e6041c050955f04022c02539cc8712822caa538c9ff006a291c531d1df138e4c1452fca652af2326a52ec52b0cde487a523c66f2675015e19d80568fc71f8cac28b94944f063c169834b144e095c1a982b306ea211c48a852f08ee241a513c69518c127fe01a89ff144e4ef4433887315c5289e4ff883715aa25045c149ff806a27fc6bb4a23a42a37524ffc035177e4bb4414876f006a2cccb6a8c8e937b1a542fc49af9dea103489548d99446256c56648b9869a4a0244ac9cb253d20d697794708ff34d546b547bb8eba3a8c7a9473d938e080c51f4643a8d22cca30cc07500f2143220ac20106c7080c56f42ef9ac618345dd409ba73235aa01ac5e50be6026c177803522de163c347866d1b7e21c430e86030da6298c91f901701b90bbe1778034864b4cb42bf414d8b5e19a201ac09b006a1a3c0a6866d136245bc2c783db07aa3c4c3348c1b100a4e5412d8c5884ff1394a224035829a45bc1eb80350d2a0c9419f827e864b026c0a695c50d2e209c8fc8363006a1a54426833f0c32190c8b783db0b1e26c41ea8f130cda4a7420a84b709560db433486370eba0c943da4643947255145874619829a0d8c293861922de0f6c34a8035067e2134293809b0b1e26c41ea824904b2096ca558277082a201401487b10c861cf43c7863d0c1e57dc5839533162d1cf687e8327206a04a44de850f0bfe42aa321cb152a662c1230ccb9d06d91056a5582770eb90d8e472814d22de00d41a8931306c61fbc52386192de10d8e01a814d22de4c4c1a8884d2b8a1a5c41887fb1cb2291c13787f91d8e1d72137c58f04dd09fe2728fd684df182444a836c829b026c0a680350d2a45bc6df827f1fa6190a0a6d5c5006a053434c88310ff609bc7fd8d471aa6352c6938a8c84df57140a68699104e20a43e8957504de120c91983c90b6a161cb7b901a84df2194547423989065bda0a6c0350d2a45bc2f99353067e138c8d9929d1e4e05345138239081e1e3c8dd4239ab8a1a5c41487d10f0617cc8b783c906c62fac2c7844b26a626c401a826f008a26bc1248277047220d4915923d0a3e54cc52d4239ab8a1a5c41787bb10521dbc45c84150e7a54ccb5e8d95168608e468f473daa66360a20acc9718ee327458183f10e7a105245ccce919ca2c4c6338ce7198e4c9411cc3f1047120d625092330ca220d446c88b8935f0db431b828a91b30924b5c8d5e917355e452f4835aaf229ca0a6cbeb006a19b434a916f0b1e190c1e4833f08961af426385130f1e2364570824904fe1a7441487d129be20d445c814d2a66297245cc1130206579c94190131d3208ec581483599c619cc538954518cd0d8e01a869506c6190e2f9833f09ce3f5a2b0d23f0c050d8e2f983628a7702e494a4363806a45bcaff835106c513c639e82391df10cae331832a85df1a540ab42258a5604340cb40fb9a3a03ea0ecc529069a22e20b0c5610bba47420a5d6a7265a0c9a07dc52903b24aba01ac5e5006a1a548b780fb07ae163c1ed81610296089416986370c0645cc05b8b1d09ca043c0969658844b026c8b78deb0b1e57140b0878f0c7a183cb618609295603ec8b783d7006a1a5434b84e5104e44948fc8b3116723f745964161a2de03ec1ea89b101360f6c789848b28ba148c2c7866d0d2a052ca96816107324ee431b860306d610dc19393bf1029058634a916f01f60f544d8809b07b63c4c245945d07ae148c0a58bcf11ca163c60d868f0ce200d427293eb01fa043c07580231b62112c05a912504be3e7c8048ace81f717cc04d88350bca45bc04d8695006a139caff858f089637ac34a864322de0f24a33912505dd00d629d916f013600d43368da126762394293858f136205843c780fb0c6e4f2c2c041618a4e03ec31b863b0b02180c6c4845d204103ee3d8877d074a0dcc05d847d01b100d604d8deb22de14ec1eb866d0a4e4ee42c783d51b424cec47283c90bca571434b8829105e1f9c3dd80350f1e0584b6185850b0218f43048fdf0a5e183c763885501f62d5c51c8b0f169e121c0a4946509e103ee1b78ac9151500d604d858f0a7645bc1ed89b107aa3c4c2f283d70cda149c1cb93b91b42) (ReplayFast.packedGroup 6 0x1f40f9951d00fa07cc4338a4918122dcc4328c270cde127c618824b0492289c5fa95330e8514de33c8a5900f9127e75082df17e90d6603e869518c2083a1abc04726ce043a03ec03500fa2a542b38c8e82e720a4419876f0f061e7c5c9407d8bf605cc03e887306ae1ab490590b286af411c37f863f143623d203ec49f00a617ec0b9807d0b9a18a41ab852306b21a3c29b85730d1e36fc43693f30c820d4c124938f0f0a1e0c4158799251249946b64573991a21b49f98c9106a64d84944453798ca336443693f30292337c1a9822724964a221accce31ae235a40e3835886af1acc0b9866f00fa014c37183570a6e1a3c6df94b30c3a1af49f986410da60dfc13b92210e1d14de03e868f00a605cc29b88d70d1e36fc30e93f31dc20d4c1bf8b27017618f406a828b04922f8229bcc8d0c3a4fcc80683530a5e187c644435780a601f435986e30c1a0d5c6b843598ca6357a1abcc952d26071c4e689c90d325734414883110661dbc3fd879f29b60e4c6af835906ae3da42b9853722411b8e66d8ce318ca1a3c16f861d27e61b4c1a9852f19ae19dc8fb8f69282220a40b487ae8c53014c5378a9315361a3c30e93f30da60d4c2978a8f0c3f1acc33b927f24ee48e22e6c35119821a3c2e645fb82e618a430f807d10e628a4371868f0bf61bfc35692c521651bfe98b90b30d56322a371c1730c52287c30fc07d0c1a2234029861f0dfe1a64414876f0dc51bfe33b894b1abd1b8e4a5893f19291ac64338b968c53014c24f86b121d618a497688330f3e20a43c1876f13962e4c58046b180a6219c50e449f893e183435980530c524bb4418871b10521dbc3948673037e1cfca0a835f02064ba417b814302fe081406486fe8c5331940819304893f18340298a1c82e705ccaba89ff093e05ccaba807d00a618a480c868f0c3a1b4c297957919aa352c0e38f691a8d18a6306957514de2a4c54d8a5b0d1e0b7c30e93f30d3a54443698353105220c410081f90a5e3e1c3c187fb0ada4dec9c7449f82e655d402990eb0c1a4bb4419879f10521e0c3b78a1d14822e4c4328c8682e701f402989f324561ac491e849f0a32147c6a48c8721460d4c0b9449f8d66296c54689e9261218a454b849f25051ac697688330f3e20a43c1876f0d62147c5c98c868d634bb441391f90ce61ac452d8a8d05be4c143c6849b0dc527ce03e8035159227cc4ffc9ff11ea042464386ad25f219dc6a349ff94b61ab485949f38c1a22344f989ff12971a3c691861d2966252a4f9cb8320221c0c5dc488d911a2a6c51e868f1a4627ca2d1c10905ee168cab44a4199aa54e46324a1da5da20cc3cf88290ede29bc52d930b239254cc4a092e3019a49aa2fdc66f091617ec535478daa660d6c3c649f38c3a252e6df8a1d0da5173633787ef18b101f64a589f300fa014c34a8337040221cc71085cd144f50c45fa907905be3a8461849f3929627cc03e8c3493e7252c97688290ede4bbc4a5894117e9263612496b892972bac33c805316221a6441487831452441c97b8b008c8f248c580464196460c0a31fc6470c8218fc8534743986a338c54d8743192908861109226924b02d415993c0923b0f3494648f5aa1a18fc325941091b30b7c17a48bf897a1cc449284ba8e1b041c38648af8a4a33f2407c48b26c91eee77293a48ed716649ec43c38cc60f0a3a4c61b13191ce61a5894a832314a40c844eb8a3213aa30bc2a70c2d09b6359826c8e670ddc7c747038a3e3d9a318c34f174d0bd628f82f48c3318643b546258cfa3dda21ac1670b8d0e662918739285d0a969ad80de8317103473040a18cbe5a8a029c0a100a6062c0f7ce8306ee18dc12b418b806a0284029869503160b4c7c68fdb11720dec1bc90050e1e50ac34685f88317028430e82a5006a0284029869529661ccc0de959f07320d4c1bd837910da3e04a2b85f9073618ec40a8409215a07bc36984350caa03f495887450e92062c31886250c864be2312c2010c4918c689990d51f3a418c889912d2262033c035805113e5189685686971052209c3e887790c4907be115845d03dd10d61bd94b3102a1ccc1a68ecb0da610d432a865d11ea0c0c58e8013291e4462312c8af19a630ec7b88c9a87331ccc45c86d50eae19749e18ff504550a960508053123a0a941bb8ae91a463aba152c0350142014c34a82a5123a0d3492f8398854b2474152837b069a0e642a9833b1d7d0e6648e834d120e11f438142a5828e203a03ec2012a39014e02980a100fa03061bb86dc80fb1a546308053814237ac0298399006a0304321920b00f903062e6887280fb219c56792fd1599014e03e80a10c62014c1cc8695014200d415283530c4a080c0604625959e2b3456b8f6111b10a9603e88be80a701f405086310732080403e88bf01421a5401a837b00fa17e40298625102a0cec3dd405388f210247c0837b00fa3d4c908839b102a444c86a8f9d226644b42a98053054a01ac0628ec5226122fe34a80a1006a203c31b833b0749203e36c85530aaa20547a940c180fa187445f880f06f60de4513823528ae0e6c40a911321aa3e74899855308ee014c15285f9018201ac898912d08123b1245fca270eae155491285f9106b11e4a5a45cd906a599ca384399814237ac01a83992b7a17343218b0925fa2bd22e6c035258200d42e646318c66)) (q (ReplayFast.packedGroup 6 0x7cc26985f10be6179497187771066090468a442fa5c63212120c69925da090216cccd11a6635145448c8302924a1a120c6751a85044619f884e818b01e41e2843b0b1e02e405380b7278251fc1e2843b014e45bc01a80011b3a03142c78079016e4f0422f80b909a617c42f9815711ca19b47d3825f17d618f416c93b9097222e2062c0a70b1e01e405b93c10172097c011960a8003134c2f885f30bca00040f985b3018a044494c8d9d08760ceca1f884f2b6a2c7c60c8d130482345a088c5f10676098400085b309a6204c2f885f302ae1794a1f84330d264dd43518111085e29144ce885f1a422c8c11e8ee302d63b32351c63704ea0db2349c5f109a6179433680a70876275c3499058818b00042d984d30bca17cca1f85f1018a029c21d83c504c20b5419d8433180604468cb914923323c748bd8033052e103411e8764818b00042d885b309a6204c2f885f302ae1794a1f807926ea031494c8d9d087602dc9e09321008e34540b6811114a62b1c10f8a36818b00042f985b309a61794a1f85f10dba0cdc062884f184635145948cd1118e3502062c5f309a617c4336863508a611fc1b688a5245a300c788919c8003134c2f885f302ae1794a1f803522de45cc2af80a708be4f944e78d35066e300c35191a12292466478e8fad197e03142078000939f45bc26985f10be6055c8b9826f016e287c009802302660cec08787b491732cdc1b78a98902717c42f98157102600940b14813a80e10ea3f0c3350d160cfa3d3ca69155a2b2c4288a7889a721c426985b30be64fcc343875708ba1a3c3369481296a1e9c19b87e116ae1b74a3f47e18aee153c90f929910811e9ea5a93f30d0e1a3c3ab87e10af215543d347e1ac52157413f84dd0f4d134e2c785f327e61a1c43881470d1e1d5c22e88b100f216d401a91730a0a15642a784d3102a0cdc27287a78262583a351d12d1e4a45448d891bf047632da269c3c927e61a1c0a3868f23da1d5c2978671296a119c5ab847f01aa134c351833689a71d745b38b2915f22d341f891e90f4e1f8426946a3a3da22e436e825f2bfe1a8c25b82b88d471a8c5b38b29146e41045a646a386de294c5218aad15122b1c0fd83f1043e445215cd125166d097615c85d105f9094ead58b7903f62e7a048c52b285e59ac7ba848f012108961008ad283cf079c2f689110d2222320f3c0570b2a278430d8735049619bc2ce86950bda079c64c8337193a089425b8253004e0974a51921514764db4427847d08ee204c6ce4253821a042c30d824b03ce327419b859513c21cd42ce802904260ef494792f32c0e21347dc8e9b1965089630d85ed0496079c64e80570b3a1cd429584c111be23a47c983b71f56094c8b980b904960894854825e84a71cd430d866f0b2a092c0f38c9d0a56130446f88e9139e1a3435191030d2a0cdc0f38253025e21347dc8cb38eba285e4ce8a16993b197c00c4c998a56572c90485e30cbe1cc425d88e91d2d287e50f940c98ef3c8c79484ed1d992f865f08ccf1b55259e10785f303c248ec4b34a498c3617e24b3d38312ce187430d8f6292cf259c9c181e11492149410781572a5a1b647dc94b518ee5b42524d383041e055ca0c8a490db1259e294938303c2083c0ab952d0b623ba41a6929912ce287c36c8fd3108131de052947e931b193c4c6890098e347d4a6d4c6784763c82629c8e928c530f62ca860517fb09d41074bf7814a028c1c04bed8be200325f0cccf1b6d26764ce8bec979b04bcb138011004a27325dad2212da12e9e9cb84710b052e76892903287c700441f14b85a0b210ea5abc0a527512d3e20d86a113bd21fe7c0887f24a92c967f581c1037e33320b6ce7902da103c17d4b239f623a042068fae91f723ec2014b1da04e3a64206902496274e5ca4186d2935f26bc8944b03973e072c5ee43778d1e0ddc0a588ec8f7b197c3de4afbadda12f2564d14d089a4552539d413261a0a32537c353086529ae5658a6906b629e2531c4d924e105b60b690b102da3e147f14a5fa05e5b2492a43b187623d1252ec95d103241ba2b9c5350ae50ec61d8840f0822474a52cc66313562012454c5d90f85162e454858b046129261e2884094831a2c7424a3d83f60bd2513c66d0d1e18749f988710da650641bf893d08ba1406280855c944751fc9e04a1f8bfa17fc4b3445b88b63ac250ec1df089523ce0df8aa8901f122c291858f1836203c4798f12943708c4b0e80f8912b1a4444a49ffa48e05fa4f9cbcb0212290a4f4c60d2afd1e961a587a482df1aa40b7446b8d1619ac235832691f7176469647bd8cc6199c47d43c781ae043408587bd078d27361f084be93971834101921a9393514c5de42bf857e37124a2c68f18b124fe6ae83f11af123d60b493108e670bac011868f25261cca44ad58d01d225da446ca230e6921ce12d81589057022c11247af8e12508a3c6c89518f918ae4a286090c564e12164cdf91b8e37d41648df68e870f3466a473f88fa249469f449d8cbe198c24e41598a4a056430c46ff8846178a371c2271085062e0c58e64844f009c9eb41d9a4da3d6411340fb83b203ec0b24653a85617e202bc6950c7e0b4c02b849e8c7f167430f462990ce2e1230fc20f00a5127624e83028bf7080ca0d45cd867610ca24fc59d093d15ce29c8aa68acf0f34873449f86b2) (q (ReplayFast.packedGroup 6 0xdb413b84c70a7e02dc539968f000114fe2c7843b22e60f1435185b488931d7459b441fadce1ec21fcd2cf1e390fdead6803487af35e45a683f116510ef611d898e8767073c566820315e90c86aee8b6503f62fa218bc5bf1302071c1294315864203e20aad2f302a903ee92780fb0cbe15320e6c1cd07662e2a15fc1c7140e1a741a9908d1061060602080eb0302043a0f8c21f000d0536272929b029a07c453c8acb1512290c53482c100ca0d6c78b91711e5907c60a6929b03e206fc67041f18cda435c77385af047619a418a90de829b19b40f88315029907c61e98163057e1fc415e863b0b0214bc49f8d2919a2214464140ff87ae4a6c1ed96af0cda008c2c983bd095657643349165062a0c5c0f880ff0c762cdc3f884f102c60f4e55683f11511058e0b183f1037e33420b1c1bf19e103fe4438163211e16042ff852f01fe18f415e87a706de05b4594416382c616049ac83f707a61fc459b43f7adce4acc68c43d387a624d459b836f14d50f4e09d81351cf229ac75c43bda85e1e3ca0488450ab6443c81f83a982763d1a1a0c54119e90ca6795823d23090c6e3798f2a81eb47f409680f5097d0a7e20e929a84f314a403e42518a9e1bb415d86d6836b08d43469072834b400c80f823f1d3103c60d980f10e1250620c4c6e91af61d820b5cbb10ab505462828f33004a2102077c47f01cf149c1ee40c789d2157a041c4e902c5001e00390dc8103044c08780ef097500e6a6486e2805f03a4465402d8e2e050a003cf0302763b44809915301d22a1c8aa802d000e04bc0969035112a02dc85c9379116210148a5914f083e13b42249150800f00b48a98a870276404c76880e9018e453401790b91392001c0898497096e452c42f83ab021e01047d0816b0071001e0da8167016e42e48aa80e9018e232c8a5885f006604bc47e82f90d860ca47088671000e551cb158fa1010610ec8a74007a29a00cc0b381b5229202dc05a90b9159245540d080c7009e12d40038fa103260944041834f02a233248a74007892e059c0da9149016a45340d080c7009e062400384c502a22c541d58033036a452405b806d0342031c02781e101020fe407386f500ce1d7413c913881cf078488981d1004e0eac8a4806d1c6a1e8c37083d301ce168421d94930e16453c8a183a5266102063d692cd0532524c8a14007892e45341d5803322920684063804f2746001c3d587b3162a1e8c37d81e107a6019c1009112805f40d4768402da2a62a1c8aa813b20263b4407480c71c66199c3308665034a3e8401683a905f20c6c17591491196452c1fb802f229a2b247a58c23005a45540d080c702d6020c8a78145229200b48aa804f068202040a8d13f053e0542040c06b04be17fc130915701020a9c373402f81d238cc0969035015242e40b58083229e0ef4458921510861bfc88985ff005e44fa1fbc0e91196452c016840910be104490a9151271640d48a785d92172059c04143a98276404c9798ed0868331f4128d0b9229200b40359155009e020c9d1914f0f5a3af4966913f054e17fc8ab41a5a2a62a1c09d90131da2031c0278c9d034a4bca003d14d00da44fc14f905b1d7a4bac00380050f5a1d6412883f704c245fc5f1885e834b06bc85c806d036a452405a804100e645540d080e905f20bac789810f022a0ea40b388af096e2c5489f829f0682054465184ed229e0ef48a68ac910be52b20a8c34100da14fc1a0806d02a2069495d87b6962b452412f826104f209f48a183a50eba0e3c0268b170a622c5264eced101e604b2543d0dd150e3c0a64cc429268d31f6465914a985b13a48b94c23a06a42e2543ced102764cbc80949c99da204ec8fe90128f1b07ec8b5421d84060874a26451b8a36326488d451b8f1a31f40fd878d1392308c63e82c1193a30b4345851b150e43949fa911c993b1e344e48c2318fa0b049c4851a99331e3434a886719324a7c41480350ede07cc971851a939327243c695750a2656cc433929e9393144caba834d26fa446a3c6c51b139232643c6882899331a7488d478d8ede446c97181f3006a1e323c0c2bd0f020d0a640c6a52321308eb7f8cda8a37323428d8c8690e70d3c1488289011621ca60cc1b70bb927264e4957517cf144c1f34b9f804a237c06b843a9727040c51544079b02101c6544b7997523aec9114b67816e154c82949ff8a3a040c4ad81c113fd129e3eb84a696c719b46d04927820e3e5c4934affa2ce464c11e8f4295f316cc1ee47a1966e07ec5e14083875a33ac3d0808295a7115c57f4ac788124a6c2018471004a04bc7b94a538d4a4262522c0132775287e8848eed081e44324f6c4e90ab5275e273902a939f57545b181fb17cd231ea9b926c91730b741ae96409027072cb5445a38a36041c87f80e480bb017475a43fd8fa21dbc1fe851f0b451ee608181c12c7d1d9641481f313d9104e2f3800c82e323948b785f10be617941b6863d04923b1c233817108260d245f592312db2097c03080b5021205741b78b4086930f6c1a444139f2a3e2c7cd87f1196d0d261e482df0eca05a41a487850f7224fc209476582e2018425b9229273a2f0a0b8c2df166e1fc40b8816b240110ce2f885f308661a4e01a8d1488bf1e7c3bb878b172510ce0f985f309a617c40ab85e508663204641928910521dbc84382f68867) (ReplayFast.packedGroup 6 0x8044cb4711820e2e4a385c10315191c0e02485d9021e571c2d780ec833f19dc34b88310ff650948578539033e184c308965f0ad91bfe2fb8b1e8deb535464646f38bea2c7a378c1cb00b91bb633c96128dd30d3c415432b8cba0caa055c0ab12491b9e4f093c08aeb0d3cb4a426b816e09aa07fc0fb0ae903ce07980fe81c3068c07044cd80ee1332371c55528a91b862c794048d4719749e14693869a3e62195c657065519861a7891484d702e496142698a3a09a413595e28c33040c28e95e48b272b1c8d945918c6a2ed4369458b8be22cfa2afc67d09060d6c75a86f110ae212c2cf96dc8a9f040c7fe454d86b6263229fc753191913c670b91ed031d117e25983dc88b30ccc3d2444982923232203c37f164d0f7e8ad8ef487af163c8ca83c5087602e405380b714450f4e30e88712832092449984d286933a3476b80fd028a3a7a19cc1fb21d257e216cc1f300f90b4681486a520790ae63528f1484df0804160897d0e9909461a985cc8483352c28d870c81f714842a780fb201908a64ae849f138d03ee9e6847d01f608a44f8833881f708a42a788ed0a4202e405380b7279a114c783845901f63bc2114c5210a9e08a480082410a1253341a586bd0caa09443768eef0bfe0b449e680d50519090632f849327da1b5a114c5211112196490f421b9b6a08045aa4091869a02420b8d357074505b622f86b482c717c4882415ba5c6321a0a6c1091ff1045e98c833a81ff0c2c09740f1a6824d0c31e40c58aaa36fc4cc40b38b2216d2000c0b301e20004adc85210be2011c00885f309c615fc9969658800303c400080c52dc903c605985f1002600042f985e50b1e00d42da844b07b6138c15c40c5818a0004059820b0b1e16d402280350be20a4486883c90cda11a44d591d50bca35e400a85f32d12004c69c80110f62101407884670c6a506420380ff291a10cc1f884f104362d0207fc36f07ae0bea078c0b30b1e26ac2f885f302b5031600080b30416163c2da80450516096401a85f10522434435d80150be626acb44866d08d200442f287b1080a26c43dd80f10aa21e3c0b680c481e302ec4cc80d8816703c405985f10be6163c07f84330c124c8434940ff81e217c400080ff296a4414472863d0be626c40a6811702b7138c2c1414d8be20004a5a910511ca18f44d88111022f03644b941118a4e160207fc0f10166163c00087b10be626c423e863506da50649908433078a0acc569957b07be2132078c0b30002163c3d885f3136219b423480f108fa18d41b69419114a10cc39f8ad307be131c4268f110876045cb2c40f18cda11a400085f31a1617c431e94b50c1e03140f980f101fe1b7499d8353022220645458c850e06347a088ca891906220c69940ff81e203140f980010c7a183ca5a866d08d217cc68585f10bca03de16c82411052209c3b791f9085e57dc665968d18f503c60628209000252d42c78ae1136219b429084c722d2487c45590fd086503162f985f10d2502ce2f885f3045202cc11485f1000217cc2f2858f0f62101433686bd01ee15e407880c5069603fa062c0010bca163c50e85f1296a441431e89b111ca03644b987090aa203148ca40f18be2000411480f70af252d4882863d0bca163c4d880350b6a03c408888e501b21c242a8826f29561122088c0f10be200042f280351af2163c2da822901ee15e433686bd0be61ec4202834b21a23cec08884b702c61e5409d8f20822317c42f984e281e317c400085e5006a35e42c785b5045203dc2bc94b5220a2b842f987b1080a26c433684e31fbe0f5425582fd276602bc47280d901e205b451b83d309e103de07b86350b0103fe2d9811081ef19b435e80010b1e1ec41b694190c7a14fc33686bd06da03dc13d932081ef462c2c780010be61ec433686bd06da506485583df0eae08a431e871108ce17c42f28405006a55ec6bc80f7015e163c2da80350be244141b694ab049203fc27887f107a60fc41a48ca881ff00d42f89105161a05c451b40f78b1e462cabd8285206a0db433686bd0b6a122c2f880010bca00d46bc85f30f62506485583df0eae4414a5589b101fe186407b815b28f602ec19388a5029a2cda07fc58f0b6a12dc01a8d7906da52ac4d8866d03da24a4a3d80ff064d0f7e6838ee90b6a5b0c1db828507bd08a600085e50452161431a836d295611f42bf85f10b1e1ec44d8854d0aa202ec452855f0b6600d415c455f8b1e4c842da454d8c6a50641b6866d0d7a163c29fc78f087616d413d83c48453000429082290a7e5064b61858f0be200042f985e50f62101419f93328a7f14842f880010be617942c787b1080a4ed42d9826f006a52ac15c42298a421aec2f880010b1e1ec4a5b83a3045214fc30e86350ac6160a29fc58f0f620db48558ba884530dd419d40018be60004169863704525be41b64229add60b4c1e2858f136219b42f2863b0c6e0dac114957b0a4e1d142c080c508ba154440a4001add648542c780010be2179431d863706d60db4a478229006a16d46bc83b707be149c42682772dce529c2c0853f096e0cfc282818d042a001c59b83d318ce263a114c63706da1a8c990400180265bac2c796fb0cda08a431b946706da09dc00084c716ce14fa114c58f0b6a1a8ca3340018bca17c400880132dd6163cb7d866d04520f6c2c5863728ce)))) (q (q (ReplayFast.packedGroup 6 0x496c7e2852f06a6460c5af40af811e06ec0488527015e22fa0fbc1bb06961bfc04886f32cb106ee37f808f0122076c93881bb03ee085c08183b30bce17d457b8b1f04864d8a10bd27103b6024404786ff037607dc09281031f9907deb13812f1506221c25f41bb8dfe023c04881db24e203f49798a450bb2206c1cf88cf0d0a049483285f7163e0d8c76185b700c607dc45e8add05ba279449d898103f21db4293877903760c120fbd27103b6023c37f92f3012229142ec881b073e233c092906501fa17dc58f83631d86018c2db868520ba0704101898111c2149c16e893b03ee280c0ddc1a5163e1bfc0ed905d2ce606ec90e8a5307da085c82b82a320ee0e6c845439f81fa179c2fa8b1f15d60e7c59a4899811e19ac291921e8dff0244514408f83b649c4048808f2312510c3ec87770e2224ec57546f3a4e204bc4528a82811f1c440898a2b267e3f3409781311506004404740918122274404885e703b649c45758b351656041c1cf86f281230d340ed92710122589c97981552cd6144c58094d51655024646588e51132024448886fe91cb2ccc1078ad50406419237fc1151f762caa048c5eb166a233c0ed927101222cac083839f0dfd0246488810d01210d8e1cf836316c12266938832311960d349e28023002200947e48899212217dc1324323825e50d419148cfa4e22baa191c0110645232e0ed9271024a2baa1d9c20f1f9a402c09283b283b7076c59648af9fda54ea0edc5eb0bee076a452c12f02e200444d247c3a4da24ec5b642c38ed20a42030c061041e402c2df81cf043e0b0a121c40325361f0a0edcd0b1ab6076c93880650486229410f80fd24e23c2c1198023025e5962452c1031495090e68580651ab6076c0d29271048621042ec8403148a08cc452821f149631140e08eec914b342c3358d3d0d421c0a420c0651d49090e685806503b6090c0898ea48487356c938824310822ddc0fd82f700021dccad78c469083149caab42438a4e356caab82dd1a16019410f82430002169237cc1c12ba1076e0ed85eb1ab516961008840888b3e04a2841db8bee16dc0ed844503b649c42db80270466342c94d84711e12087c61444459a160d3433586bd24e2009c119852b088a164e2f883dc888b106c2f8863b044e44920edc1db0a4a17c40d285b71a16100c0ed852b0a520d34938866b1eae106c350863b16ae05c450d8d3d1e0a087c79b8ec32592311a1cfc12507e22b1c84c92f3207506960d286f9040217c42fb85a5073e1a9c32f9055241a164c22294472a46044c107900a8b2708042c9917d205644bca22880d9cee51ba37cc5f70b4a415458f8593a66611c49f141a58be217dc0d2905524e2344437c8af516920fc409285928df317c42fb8d110b4a06941cf86a70cbe41544068445288e548c08986f908e25212406c5f10bee34440d29055241a49c44068c4718ba31541f8853923664e5c8e0480d91960692400c60d2bc116962f885a50bee344482a929b034a548c37cc20f0df22d246528bd08df30fc48d945a5aa4641542fb929b24e216940d285890b3a0f241cf86a70ce2083c1d985a91002202c40687771da61be244ac9e916e11be65f98ae517f244ec1f8863b0b8a538c77c45a585ba06942c483c9073e0bcc37c8773100e16942ce95230c85222695083a4910747748f385bd22cd218e8f191db081a3d220d2c5f10d4e197c0d2886311120e7c82a920d24e2220c130820f112a317c6e1832105ba18347119218912b27a46b948898a2612ec28d4883a0aa220ca918ade910706941cf9055241a49c44418c4918be316c62b8b7b04023004769876d23f229bc3634883910608048978e77073e40ac02388630d4e197c9a2488390c606941cf86a720aa48346dd8da91b8614e48e09213288a4d446694863a0aa548c2f8820f10c62f9456f8201225d218e2f883c9073e415493888632a4617c410781fb225d218e57b8b6105ba080c46747ab8bee0f720d2c6a70cbe069429384450bee17c445f41a5aa46111408985f1041e17dc1cf9271034a18ec2c188f7260106961d281a526ae1eaa1cfc883073e41540838d4e873f218c82a9271020e0e7c44188af1675220e2f885f70d4e03f432f927111110e7e35380fd0cbe49c41cf84bf0bee17c4441439f873e059c083886320aa49c44528007043e2e4a1cfd05524e22294472839f10c6001c10f8a28873f041c43186a701fa197c82a9271069a1114b358d4b0a720e7c003821f267e2252472c10710c61a9c07e865f241a2394b3588cb1685239608388630d4e03f432f9055241a49c45528a39097a087c35d8007073f3e0473d839e91974154938821f000e385c73d844e915f087c00388a59f0239ec1d24895942a4702431c5f10bee03f4353865f24e2218c444c4bf1107237c9d04863a4e2041c61344f1a4e217ac16984f12249217e6d58ca706b633b2428c63b0515210e000820e908307ec5e8482ba4da32323f8c53115711eee48f8e93047e08f47ff47b78b9e4e44ac347ab87ba099470247a780ca2d423d2c6a50eb91e8e1e689268f2b041c7fc478fa5c632323a7c2c100ca072c123874f24c11d862c489ca8eb323d443147538b124bbc1008fee81030204261474d8cd644ec6298b4e894f080417b86f9094e1dd239fd20710921ad415e81f30f1659e414447179006) (q (ReplayFast.packedGroup 6 0x1e2c30c941702fa2704154895f090e14c493c894c8553016c26c895882fb17bc02d84df037a21ea0afc07100da4fa43f4815d8fa6585a04ac06d00e24fa48f589d2811f000c50689fb13d601b4038806f011e3234a0b93770f120ecc3f5890b209a1164508408f93f602541a6808f0a32228a04ac9fb26fa27ac243806d00e2144c27a87ed0f16505c646400382fa000c4e2409393fe24c2047c06d00d624e475688a2800717dc1e7866b00b61a9434f811d00da01ac0018093012a023c7bd866325c2141c0af8602811f03741678b57011d0256035806f1f45024e90888890125000e08e806d00d601bc0018fa3269e42ea001c11d1d8e000c05a83750d860372001cec700da01ac04a96a705521b0c0ae80dd1ef6000c570409580da01ac49e923b0926004c0ae80951ef50f3e7aa805a86ef1474445417d937227140be8261079e0f64209844508ea044c037891b02060ccc1bb8ec7203911d6335848b12363a0c19983770e664d72222c17d079e0f6403683bc88270f6403589fe87b321eca0b82df0f0a4914afc8868879f19ac08e417d8cd604740be886f069611643f78875112221ecaa0925d282d05f6036817d0a46555c47783bda7f618620bec51d00da01ac081817d0e561f4c922893b05e61944251892b08b223e21d9c1fb11b90e7e29283e68733261c4ca80fb13150dce0e5943286d3219c02b836916e62ef45cb8a7717050da624f891103ad0886247848b091a076c374802883af038428d81d71a96343c48e8d5683af03842ce899f04420f346e4864d0d3a20a440185a903e6075c419879f0a361e0c48e849f10ce2ee41a78c2912463222110cc2723e620a461392f51655075e28d80e100ae335402b8cc5123a335a070c05701c2088428d81d7181a5804414805719aa3024241928d18ca0f3c2d0859f1091088602b80e1093e219c4888b9683af015c0708cd682ab049460740e1893e0884295805710ce1a541b98589251220a43b7839901c22fd45c1834f067a0554b3a81251c123bec214954281c34a2441387791052162433a849f02ce219c070891116e503863c1835523de0da4b7483cf289e075c243872301c10dce1b983999aae30a453b8c8886e7088424f81e7192230c49518d6c8443088434e88290fa2146c6138c2917ea48cca6382df1c05088634e8829104e1de441887fb10661e7c110849f069e1e0c3b7958125de07cc32342218ede219c5de8b73176e2e0c33c89bf04425ba4977882484431e0c1aa96e90a8e47bc0e68221072105661a7852510e63d440ac436f86e60e921b1c00f20d50c8e1b98a6c8427076c10941f7801e07da15ac33b0e710a8e9958290842f35e459b81f11865076e01381da83ef007c4d881ba83b7166c0ed41e5842607940edc25b0369073eadb82128377084c14741b58c0a41fc30441a5834a1a7442a88290ede10ba0d2cd33190634ec3dc8a8882e325747f841318022008c98340b1877a0c6a057c6b524321ddc16f82f7161a07ec5c8409f8146029404f82d708ea52d2047c2b50c7901866fd86bc80b717ac2f8805b0f56016c0dd927100c202bc0589271037601842fb8b57046a023c31d9124815f04c42fb962880c306ec02d851b011e076c0d292710cd617dc057945b25e603cc0978323286a2d3c0118011042e0254108823300c102be2fb805b015e02c673b946f2cb102be0d286a103b606ec02d808f24e219ac27880af08363b6420140af8a36344410090651dfa049449081371129016e02d834d107d016e2f8927100b617dc4168bcd2cb1016e02d9271015e12fcb139658815f17c40ed927125e6023ca9080af224a06ec16980b0815f29140dd808f03b649c48af81cf0696179c058405b834a19ac057805b09724ee202dd271015e05c404782a307b226940ed81b5073207dc0dd965928b64bcc1b7805b158214e43f842a3a4e206941b196590d420a8a1b1c5d90be2571a0b8ce7b25f6179c2f788e8815f06940b880af0d4217ac938866b0ad2301cb2c4171a4e2589c979877f02e10a8eb1392f301e62f342d78c1e845f26040e085be83ef06d404781a524e2460cac3839b1d4644920dac1bb24e219ac0fb85230ab6419c151822f10fe175c0da85ef082612b45da841a854706ec0fb8523034a156ca9881a50cd61aec93888f707463f44b2c422f815e06ec0fb8523034a54c42ad41f7834a19ac9dc81bb03ee122c833855b24e20a8c743822f06c6291426142a383ee123c057955705450d8e938808f224a21fc2f385ef0c6623a411742a3841e4cd42d984c283ef0694938808f0e6212f40878a452aae4f9c0fb82a3117e4d3489242a38bde08cc89241f78cd64ee20ddc1bb0a4e15fc0dd85270b0a07dc10681bb0a4e17dc00087e5117e122c9a141f7834a06ec2939271011e19ac05a81b90dba17ac00093b9041e08d489241bb841a069493881f725b623dc0dd85830d7618ec1d1421782262a844208d1b1a0630820fbc1132cb1073e2228a45046506ee47b857e816316fc0e789e5130102be892808e81231aac97f408f811e076c93881f701fa024424084af042e2bac75480b0812302440fb808f015e17d441681bb042e149c9ff8d34842f1bfc0fb81bb113203f40ed9271042d02be0fb81bb113203f437f81db24e202bc10bcaeb05ba279449d8b510eda121c3bc87db0162) (ReplayFast.packedGroup 6 0xc98f44eb80061efa246c00325d5002e001800a88eb000c3a3444580064a92217c9d71e4e2574108807d15f2521a212c42f264a2e02209d0c7218a103476643fb800217e21a0c3411a010f661a7852529d64f4c32b84250da50ef60a48fe487671834411439fa4aa18dc1cf40cb8d0e032c3358c58873f016c35283a4870b3cec3528a1e870307040df8cf286931a9442740cb81fe0f3c1c0964b0692032c19a83070bd61afc12884090b3a4d2c59782010d4a1d321c0c687079e0e021a4c0cb0d7e09442ce8349066a10241c283998c6a561a1c2cbb5018a01dc03994c910a10dd623f96d128f9032e90683750c6a4954ac381b901950e0605a93f306fe4f421bad20d0d7e17ac12884090cd61874a5a9587272e08ac13b83750d7a0dde259884e86eb1afc12884090b3a0f742f5934b1aaa3524a6c8d6486931a9402d430180b651da167c6a51e790b1e26b805a8573016cb18427185ee1acc3b988072add09466b4825104e20034154c5f71acd09c62f985f11a65094634a827105520ae42f28d310cea0b1c58f9289104e1de40608c1d05ba087c1288300858f0aa42f28d310cea2eb434c8b1f105207ec3b792e318f50ae613885f30553358c6f5805684e7014c060820e84e33434133c26704e217cc657427184ce09c40f980351ac509c6971877710661db496b826723ee0f4c6cd426799b2322c16f826706d21a3c6df94b327e619041a98c2504921e04a5a42678bb61a64414876f25c607cc03e8479296a573c37b8468841b1a64414876f25c6322a0bdcd551856340c6a4417185723c6a0afc10721fd01ee03f807b04ce447a04ad62d0225024e57b8b6916962d6c09283fb0a7219443c8408fa83213ec35e40718aae156440a406f8d1e30ca036c33f02262afc0b8406b8a7a184442a400380d6000c03888290d3219dc036806f12be235404989ee80d701ac0478002812708049bb408f8bca4a244e040718f06024a035c95304e620a2034c1130cde0b1a001c0691116023c106800300d627ec4c393ef0e4e4b5c1a4406b8006023c036806b00e2262c4c18531090e07044b04071812a023c4e2806d00e201ac0af82a913d5057e28c806d00e24fbc0e387270e5a49343ce93fd09e5023e1068069011e057c0bd889d0a2e22420bdc5190a3e27620afc9c5011e144c26b857f0a5e0834034815f10f614644b1415f938a01a40368071282e507c3c480fd0fd63d7c24084f702062272047c9c5041a01a4036807102be149c26b857f0a5e023c3f684f3113a09c44b1408f80d2000c397878b011e505c036806b02f621ea0afc06d00e2057c393924d25ae0b3c1068349a82e258a0afc20d00d201b4035834902be22747ec89d8869301a4001806d00d622047ec897e82bf01a4036806b02be05ee0df817a82bf057c44842cfa7d213d424389d2812b025403488b7000626541068a0500da01c403589f90553121c0df84ea841b0254154820d12e90aa610680fb191a271434382a9041a000c28e894927de1ca407242a9841a01a443d420d80d202541068271116e505c3c180fb11462714343837701c909c6081941e841b13a4034800300da0e641de8880812b000c4bd895306b601a436f888a80d3271400180690129061608388b88157041c6a54095841a02ac04a806d00de09c40c2942906b61e0c3cc839123920aa416081cb12150aa693488dc830b01b40378185122d09c604a8c8d11de01ac03788c503960b040fd827124c1083604a88f1129201b4037820c84e71e0ca0b420da6ee07ec4644185907a23aa0bec45301aa17dc23f40ab81561874ac340ab8d0e4fcc055809502fa0614368806f00da4304302806d00de16542cd89c1116242f42de902f216d0616b0486870cd617fc92a81b90a0224f20bec0ab0d0e0254335817d0bfe561c92a8503127905f6055818509521a1c335806b00de460cac396cd03620e0441d8fa3060e2772055c0950cd602ac0be8187012a01b4038806f217e0acc30e8cb0830f1a1c9f941858cd605f60c281870d7902ae343866b00e201ac0378fa513b602ac8c192550a0617f493340ab8d0e01ac038806f1f4a276c335893d056606c4281861d0e0902561cf8911134e057c4d94093a82e254a047d417129101a646085f701265aac0348529011e0254036807111fe23bca0b941f0f1203f43f59441120a3aa4a004095812a17ac4a6895f00da01ac4e0838507e23edc0c290ce812b01b40379377040607ec00088e08127135c0478069820e507c477800100d1023e036806f11f225649bb81fb11a101a6035806f020e09cca0f896a8007000c034820d011e01b4035888b135a495c7ec408f800601a402d84d71122040ca0f895880d301a4489800300d601bc4b894170f0e1d7c74e809480d3000c52389e300d21e240be406980d222cc036806b0e5a3f62034c09300065a0c32b808f06a614a41a6806905a61ec44b8941f069203f40559291017502560008a188127239c489800316c628640fe806d00de4ddc4b8408f92e2505c3c292450dba244cb6a88e68007023c00180931402057c4f18095038206f4459417da82e25c204ac003011e024c50080710a9227d2049c9b302be016c0be809309b20252049c51500e201b40be84f30a5e47ac825805b00d6137c4fc81bd11da024c44b417d80da1fa43f687df0e5e))) (q (ReplayFast.packedGroup 6 0x65c34786710caa0484234849f00fa07cc0ac4121833e01bc34781210376547461741bb8d1e065c07d806f02425474a3881ba8243067c0378121032e03ecace92a90a2e573a0ddd3f92a3a4c0a048c7db0ef20b740488125060a16ec268419f8002065a090c1970002065c07d86870d1e1a340cf8d791b0e30fc6c881211681067e6a6868f0ce21a6c41481970d1a195424f819f0a524814006901112fa0a945e4419f832e1a3c24f85290caa481480880fb0ce21afc20482510d321aac41492f90ede58d4981419780de01c40cb868f19aa075c0c98c3b0cba0c0c12489bf1935065e347806f03ae065c0c9807109061a3cab38c4719da067ca8e41978a3601bc34781d7032e19c40dd869b10521dbc0c98d6316fa067e0f9807d0d1e197418182490d0e1954a75834f03b62e340fd819e83b726fc61741bb8d1e01c4b29868f00e219543b787d1094604240c98cf514ea1494902825316f9065e33892f080df01bc0c9c06d025501be03786871ae901be03781930d0e2cda0c9c6870d1a35e40908193090635420c9c6871ab9048677f86af0ea501be343806e80ff16f4003407b80fe01ec1318fa880e301c40d2812b00e301c41bd86dd0c3d01c6038861e8143064c4ea819680e302841a680710242093c1bc81bb0cba4f4c366860303ee36748ae84530596005404487691fb506ee13980a10242093c135834d00e21a540ed81bb05690a8e91b869c84af48d42b7424f814201c41278257059618b43b586d50d461b62090c0a1049e0484053900527ed09fe73b8052849f0d347bc41bb801e06ea090c2cb01421a5409040a18a3201f405094c9285908e64c0878e82b31a5c414876f04fd02864de80a1126e18cc34680710e9102867b589bc80e308e4050824f02b22f3c03886cb150a01f2038c15904723a0c02b92c1179e03ec03889810a7d01c611c8e8300ae093c07d95bd014208e4741805725821a5c41887fb02b2235c038852f050315b423394b482b3093c050852f047203ec28d807d03e605640608057258214fc34b88310dba1fec36883f484ff4b8ca8e8bfe82430d34090424f869a1a54090834d049e01c405041598472187a050c23904fe0284140861f014621f41a682cb01120a8c0ac4281814221f483084170db2197c9ed9004814310dc0508ee084ff428432e823900fa1a544f089370c3a1d5c18183790ca651fa11cc42f0255082e80a8f3e84131a0411c40f7840e18f2047ca930ae62a6a036c0f700da17cc0d280010cda082443896e30c3a134c13a8259279252d4b14847f0e0a023c91042098be2069403681f30be617941048d79192633846be867b170e5a843078249234d08260d281630412179403681f32b8620c43fd88290ede4b8c6328a5b1912349c64a42098be2069403685b103e617940008c8d0f1e1db43bb92d710660f4cae182df1af233ec6e096b90cf62e1c124917881ef17940368209136217c40d285b30b62082c2f980010d7622ac13d935310e2181431a80f704fe45a4a0584dd083610ca07bc06d0b6209ec30286350c1e21c42f285f326a60a043d888ab069e1aec10485f1034a16cc10581f3000210ec9c280f7004a349426e841a842f1564ab54157a19a101c31e406d8be617c42f28001006a085c036834f1742055c3a58beb166e13743478dbf1626164411891250c6e433468a866d083625442d79231060e3baa036c5f1006a00046b785f1006a17cc68a85f1006a085c036831f1aba55ac29790cd0c1e0004adf85e51af206941f88e730fea2afc2b7431f8be200d46be80010be200d46b785f1006a06940008abf19c2357402e8c9280db00040d285f1006a338455f80010be200d41a9806d072635bc6ae879723f21b1c6be406d80da085c8b7868f13625b8c30e880f063e1b4a036c0010be200d40d2806c842f17c40d28337000217942f992dd006a17c42f2821681ef03dc68541a585a615a431e85f3083e058c2f8842f0002081c1ea916f03e6183c27293b5125a06921eac41f0b1e00040b1842f0cda0d2c35e852d13563e340ed8a590aae0f5478986690dba0c44a91456985a618d4b7095230c6a155c217866d0dba0c441838b85283110be2f985690b3e18d43a58bcf0be200042738113085d167e3a586dd179e00042cf8333061e044cb67456980024fdcb14952327ee1d2c336834b0d7a1b74a25841f1f1a163c8c59419071615a427f820b22c9167e2f8833a8ad334d47ea916e883f107c2abc5f118c10afe34782be8a932444095441f818204aa1d9c20307650f161f88ba483db1a1409287790fb6496cb1084ce83c336fc34780bb0e1e2ba4b7340b387aa02ca095c0010b1e21c40f083c5025616d4990947f2b723f02095c3c51bd607840de96e310e219b41ed84d32476008c0f6812b291a107cb6182850d9e3e4220fc39b0e8a12e43da43c583c200041e28a270c5e21c4b7184d328b20acc9d38284878b0784b7183c510e2163c2da841f264256e421d41e1adc621c42c785490b6a078491d84d28a9300042f885f310e2179484e8549296a2faca33454996ae57fc12f4547a036321a29ec3710f26123228ec62919351466107807c833f2c345848867159d000e001819e8313000c0c445078006185a08fc003023d14060018fbe89ef000c37244f5800616e2279c0030e250276001809c89e3) (q (ReplayFast.packedGroup 6 0x2343378de51bc2102c4ab409580c2025490a866d0cd61cd42fc409580c20234336866f0c7602541ee88da812b18ec030808d0cda19bc2078dcc806300cc0188e2680c30184054801d001e19bc0ca812d022a37c46e381391bdd01860308117012a04dc6e981299c2604a4112413780c219ac336824f022e19ac04a8053067d045e35b86b90cde0a0c5cc4095812a0792030c061022e19bc089866d0caa196c335809b1bb60be419f838d07360cc481a8dc71ba237746e781691e32375c0e98dd30dee16fa08bc66f022619ac08b895d1b8d045e10c866f02260af434e882f0ea209143888dc6813719ac19d814c80c3045c33781130d6e1ae4335809b1be2018409c833b062637ba04dc66d0cd619bc11481370276026c70a41178cde044c3358117031e138470c813b1bf9045e32a865b0cd61ed408b833e831f1adc33781130c76161421185810cda19ac0db932d03ca008c00893df067e06bc23282cb00a625740c741af8cde044c33686570caa19ac2f186f700a606ea04acddb1c2a1adc35c866f03ae04ec0d7806101d202520f2ce150d6e1ae46ed81d7027647f403041299c2619ac19d86b70d7219bc09d81e51be606bc0948094849f1bdc4e7422583ca04ec8fe8df2842319ac19f8e1512f204ec0eb91fd1d1507f6336866b03f9076e336866b03b639420fec84506d22f820fbc7b309e50796336866f027604e46f7880d1c01075e0eb8e06829b1adc33686b90cd619bc089814c83b7300c1b48b7e83af3a546ed41d38cda2ff20ddcd79139e2574807418f939e37ca0a6c22900c1026e1898dfe811b05342f58d1303ae24840a6808d079e026c0ed8cc481372c7c04d808d0b6e33140a6805b05a6063ca5587a481372c7c04d814d0be2344404681d30cd608040f2846914fa06fc08181ba83cb07941c68b2521b107960a6866b069e53ac496855b2279026e0a685f11a220234100809b03ca244426f41e5829a026c1c68b250d4a435204dc14d0cd611a426b81130422026a0edcb1f029a17c473b822703b605342f88d11011a16dc35d834f050e09ec685840318ea0d6c0f985890cf62084a6d8c71170e05143b683c90c1e47e4b7b820922c2498c2408047098a130417d8a7e83b705342f88d110b1219ec04681d303b6244446080e31a12343c68684850a6a31d41ad82df10ad076e53e814d0be24df4113838d03b6079402381f71a12149c496855b164a153a0fbcd0d195a31d20edc5210a46343c10881c70377283c63a408d829a17c40dd8d11011a2c7c609870683b34aac24641d78be205320e9cbed029906ee0dd86b3029a17c468881d303ae2c7cab7820110161ddc17b908717ce05320ebc14d0be2344416f8b1f0d6655bc100951683a705342f88d110d662e0416f8b1f044a545cab741bb829a17c46888b1f1cfe202c3bb81fd0a265b5417b81bb18c64df41a69086837709bc09d8f64833f1a94894414d829a28ea0acc35b03b1053668a869d10521dbc0a68b1f2daa31d20a6c1931a2a1a74414876f00da00d40f984248143147c0a6409b8d4a400a037c87700b50036006803d014201c4037819302b2026c6a58cd5153e363c0e3867527ea500a04dc1590326026a0acc69d10521dbc0ac819f29b62caa0cfcc8702b300f434e88290ede00344328159146a536c5334159807a127c34a8193001a01bc9f994b31b7e05641bf90ca82b319d434e88330f3e01c49f994b506a60af41c88a250f8a295a006c5e5014217b4006803d0a361a7441488030fa205640dd83cd033e12820ddc0a10d3a20cc3cf88310ff600f40388d4b19aa223c546419f8c9a0b642d441598d3a20cc3cf88310ff6026c03880a1007a352c66a888f153d026e050851b121a042404d40d394ca031616c92e281372a5401ec03d00e201bc30e93f30da64f44159822b00e2028401e81d7032601bc30e93f327a20acc12590a50d3220c43fd88290ede1b4c0dc946d296a119c4b4852f0a361494902856d047100f603780a10136031430e86d30a5e4fcc1a9869d10661e7c41887fb0a3601c401e8d4b19aa0e4415e8280818b4fcc1bf94b30c3a36fc2928ee107b215d405d403d813601bc30e86d30a5e4fcc1bf8dbf0d3a20c43fd88290ede028428d803d08ce115c2b6866103e61e3a01ec86d00e201bc30e86d30a5e064c9f9835329661a7441487e70fa2028428d8695296a055c15e843d1f0e17e45ea8cef1622102413384a1094613bc01e83d10f8a319204dc06f0c3a1b4c297819327e60dfca598dbf0d3a20c43fd88290fa2028428d8cb108ba02ec04d80c50ffa14143568649191a1474251856d01fa119c0c680d32969026e050819300de4fcc1bf83530c3a1b4c6df869d10621fec28d90110c3a32c422e8071032614bc2ae8505013615b423394b5057a4c6c7c3818d276e03f463781c919d9031634e819f105102860ac806f018a1a7441480a11b7e348c037946b000214a41a7866108d23de437b80bb1ea2022475540c5a8d603ec038861d27e61b4c303855517ee2de2050c0fb014226a44b288c30ff902866df8d2300de51ac0ac852901f63ef405d80c5296a251406986b90141067e3fe93f90bf64c3a0acc07d02b2210a0cbc69d10521dbc971854682b303ec03793f328d652cc30e86d30aaa1b8c11580a517510486b7489c303a626fa037c19f00de) (ReplayFast.packedGroup 6 0x164046809500ce02a403040c98e364d22054cd69019602a42f88c4e815335a406589e5013717c4559409580b202346218d99154e256c0e081030eea1c6cae88b4480cf019c04a81031521025602c808d012a2934092893b0eea1c6c09f8065145d02564f295ef0fee1dbc9368bfa80cf0164046806195623134081895b024a1dd438d87a7027d016602d84d909b6146c0bd4051ad6e2d4201fd2b70f0900ce0368d62806310fc1d684308033195400c8031006618d436a40338cb600c401f801908f200cc05486550bba06dc19880c8806300cc01f801908f6115c32b81b917521b9a00cc0310066006435b86590c7a014428780590da206e49a0405980a2006433586b9074602a42378979067e013c72a8e431ca2001c70a843f047a0622028c019007e018431e803300f2119402c85590c4e02ec07d80510cd619bc06c87c909c210aa030c079003218f43078031015200cc35b866d0d7217fc0308353057606e44b9838b20f60be41c6806705123b5c41682c90cd619bc52e40678032496431e860f006614bc336820f012a04a4070406180c200cc00c80a90caa196c35c866b02c20e8c0db8331066e076a030c0590066154400c86b90746084202cc0790066006431e80310cae1954054865b0d7219bc02c93590ab64d042ff81b712e60cc40da809b2a8e064202cc019296900c601980310a0a06cc01f8019095220d40784031806606cc00c80f7026e18f475d80d9022a046c01f8117006204dc00c863d0c1e02a402c8409130a019c37d87cd00c200cc130852f206a060404a81290f6904de01f80f7006606cc32a8136823700fc07b80330366195408d813788ae11ec23c86351a0e1b542ee411ba64600cc00c863d01b23aea08bc019007e109ca5a8033036603dc31e8ebb08521adc2c28c78822b00cc0d9807500a200fc20486571bc2378c22383af0c061c2405e847b0862379207bc6570c110386019852f00321ae46e982890129032601f84790066115c00c86b90cd619bc15783a301923b7c72d40c98cda19ac60180e116fd02a601f8657015217b4a558604815318d4028803f006614bc00c866d0d7219bc31e85ed26be183cb6492e729560a24009802703a202546e98e2b1c3e38a48918e1d1c42013c220829506260c347008e250352442c3d683e50062389c7b683ab023d0256336866b0cde273c006809480a3014401f84231bcd014601f842100a1025642a832080c300fc204801900c2391495c8e3680c300644c2803f0812045c95c8e3b10ba38f2028c03f0032107421185ed130a18f4204866d029a177c45882270062016403386fb0f9a00fc2048e6b10ba39a201fc0511bce00cc337866b012a37840468d8b1bbe102c01f8de480a300cc0288061012a4e4c73040958066006473e857901ed01860288033003219ac337809500c200fc726406180a2018404ac01901ed0186337866d0cd60234605800d0066014405484610d6e196490a857902d5014604680330a5e19b4335866f07ba062c0288411081a302c73185790a360a8c3fc4051811a19b433783dd031600cc335811b007f15e426e40338cda19bc0308033011a025401f83dd031500fe01f80950066018402880a98cda19bc1ee8e610f8241f471f403f812a0064726403380a219ac3378edf00a218d473781371cca11340548e5b035a0064726829900c20324204804f00a239c42f6850702d216f40198e3f09ea52ac01f81148153195409b805108f210240548061009e00640c786350da639bc7268e651ce21144064829b032a383c26481ab03ee4e8a0cac6b70cb20c3ca2d850b03f9063e0288169884e398209bc42100a102a6028866b0cde3b7c72b409580a219ac3378ede80c30144335866f1dbe379a028c019012a261402780510d6e19b432a866b0cb202a47268e570afa39ac7378e0f25b60cec1898443206a396c36b8e3f0a1606b414c884517c208f403040a98d6e19ac337858109c1025600c80a908120144335866f1bb237946f48dcb1bce025422184231bc2015427090351bb615946e792db08e6069c6ee87c7053213aa054c0190c7a19ac337820701520234335866f09c6268a08dce5d1cbe103c6ef41178032392c6ec81c51c91014600c863d022e07cc9af8051023619ac6ae411b8cda19bc006811b1b564c94653411b8236183c337800d026e20646af41378cde003432a865b06a60cc402b937e80a3006431e866d022e089c0a6820f04c24d7c0288e6d1bd2393c7338e41052e103c220823d0995014602881ab099204da0a6c463270d04de00c8e631c8e378471c809508860a5c11e8444822f006431e860f0cda1ae4335866f022e04dc02c85d12956177c144814d139e003419088550992391c11f8de0829b38bc2648e28826f19ac59b866f001a006431e860f026e2cc48578b38826f1adc2c04117803218f430d8b2d003219ac33685f900a218f435c80592956177c14481150852045c6e98e2b1c5e387c70e8e291c4e26140d5844322161eb47b641178cda169208ac01914e1025600c898501a23762030c8670889016603080591ba608f470d4059847e0162030c0191bb2387c11d8e30807f006433686b903be0182018c0311bbe00fc6e940619756083a00cc63700c219b433585f900c2195404a80188153138c6f340958c76175c336809500c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c414876f2c6500ee019803b19da00cc01d8c1100ce1a5419e84e5149d019e019803b18220b74040806701f600146768125012233fcb3081468123121c33c809124f9019e6088b7f18de33b468091f7108e209c40b8340807730bc01980810a6e00ec03380952aa62444581409580ce020429b8911171900ee00c8679007614dc234869b104e1de407d800505ba019c5e8848724b602441a9814717c9019ea8e86790d3620cc3cf88290f061dbcaf989c3161100ee04a8c2f013a2fa433c80672a3a3d044148827106600ec0fd87830ef21e7c0908cbc813b30bc8f982dd06ba20a441388330ede1de43cf86ed25ca0e4a04ac0950a6e294462e8bff02e64bb204ac9110101023e0668444810300cc047800d00ce20cc3cf88270ef220a43b7808119aa30ec9e78893026a24ea040c00d00ce20a43b78080811f003462e90811b250206aa08c2e80cf4bb463640578eb21122019c61f06b2015c03380810d2a0cec48892ed104e47e434a808d07ba139c8d480330ff1020600c968306b1019e0388d76806700641a682d30fc653ac002400b909e0232002c0050be2322c6b18b2f001600cc033808d04024b8c3b98807289a47fc17783cd12223522033c0050bd6359201ec403053e0efa019c5f7000b00640058d67000a35a401e8549122200cc0338945189d019e0028d67001635a401e891110ce2eea019c0670066002c0028d691ace00f448881e717b25472019c019001600146b48d67007a00cc17c861d1222094420485b726d6019c62c865d067a0c0c12491ed12ce001c4c780810f0a023c8f78c8a811f002c0028d691ace00f448880332c5d0206ae98d6680cf002c0028d691ace00f401986790a9233d465782df06aa513ca08803f826a500a002cd6700161afc0028067220a313c657803f1b661bbc5a9403f9ace019c019800500161afc8828c4f195e0b9467a835d0496092401f834280cf00646b3800500160da4234806710ce359a002cd670d3a20cc3cf882723f220bc40888290f060be433980330016059c04080951736240c5c48fe126165a3495681a105360334228808f09e23b6c38f800503ba053c8e240959ace1a74040800b0d7e441441b88290ede00cc5eb8cf5195e5b5497182df00bd02066458d670d3a20cc3cf882723f220bc40888290f061dbc17c86730016059c0408fe126165a3495680cd03420af414d8451011e0924ad68918811f0d6cb5c83470c9e0ba4173814f0e4a4aec3f98475013a185402a85c4810b4bb4419879f104e47e441487830d9254cc7f092ad26165a340d382a1019a114476d408199b200ce0408d6700661a74414859d00e235a40058053042607cc37494cf264a1d52040cd670c7e00ce6b380710066441400540339ace00cc30f4061879a023202fc8330f3e20a43c191c9261637b4b5c400b9522002c34e88290ede017608182d905ed002e00582a90119002e030800b1acd0146032826e80170204081805d0aca17840428051037e557c3cd94150d363b04aa29505053220a4413883105c20b8c394876f0fb61c6c9748141028604f40ba805f00c606a40bb81530e421c9495d871500161e4c04e812707d20dc42a1952e80a30174028800119e9021602e85650bc2020408180510d3a4024414883110061ca43b7897d299e1c6c0808853040a02140df8c6a810b05040a1813d00c6023c00583cb0d6605fc0bc808503461c7437e408f8e021c8405f81770346054a040ca2f00ba02042b28061156e178434d88290ede179455994db14c10206030840907f60172030c06101022a9c02e84090bd62e9c55a83f1236628bc03282ce810302040df8b2f00ca4c9a040c08f012a2914028898900ba149c0308409162e019479387e10136511c04080471dfa08040fd8cf514b22e6a04dc0190e050256081806100a2210458b408f8226040c03088410be2044c081806108122cf45a9806f879a0f7481b406180ba014426b806100de06fc66a8b17015217c467a406f80ba135c5178a9d0152026a030c05d09ae044c2e386a51fe1017654880510702023c6b4806f0206283c646805d00a20e04037808f1ad2018404a808d165e040c100963d0df102562fb805c80c3040c5078060811f01742f886bf019609445598daf16a64254030405d80ba01be0288cd880bb35846b3805d0d3a20cc3cf88310ff629844db81c71946223ca128d6880bb0b7c02e81f325c61dbc3cc969900dd017603e805d25c61dbc3cc82df00df2adc0e390450ee235a41a9835500de4fca02ec07d04362adc02e81931ad101760e3805d1b3d01be3478c5080cf2e244a08ad880a301446b380711ad219cc16c820c80c317c4657405982be1fda028c05100c201ba028c06100b20ccc02d8a630be217ac24480670ab635a40468103011e2f84028806504023a644168ef4811f023481684b5096e23ec8d58f29081a46d2033c55b011a023c51780651e51018602c8885011a016c26b833300c2044c03285c71d31018698a8b45167a5354583405980c201646b3406180fa07cca8e8c2a80b3016c03084d700b202340338c43154e35fc16e85f1212e0f346cd4067812a016404680670be2313c57880a984021e8a033c5f100cd025602d806109ae01640468a9d187210d4092895b0eea032459e4067820e120caa08d030eea2b9c3eb920e80c3) (ReplayFast.packedGroup 6 0x4fdc6bb88310ff615bc2b680cf104e1f6c8fc80030ce653dc94282a71136185442f87f30a02133a06fc003001a1a7441487830ede1a546de8c8d0f1e0b7cb5c81ab19f102ee2ca8691012a120434e88290fce000c60d800522da1cd439d842d17c213ba035c0031aed017e5d982170175015e0018b330d3a20a43b783f7160100ce0c981628063035c0024003806200cc488807d03e61a7441488310ff61f9c018803300be000c06f8bcf000a01ac52d8c9519124c5ca678541148e015c4fb40df80fa07cc85a8ce280bf000c018803300e224440358c648007017c0018031006624444a5849e80bf000c02f803100660da46468911057e296a001c05f0006325202fc05f00d701f43b2869c80bf00cc48880308007000c976894105be017c9924003a5da20a40198003028601f452d81f32b35000e646803119124bb441887fb0a724cdc52d81e7192201acb2e836106be0da417c894f1052200c1f9848d2556053c1e480df23fe266c3599369078a000a0a7cc8d00621a540198c8925da20c43fd8539266e296c0f38c9100d62554110965d06be20cc3cf82610e6e581c07e84092b6215c444f84ca8063053c0ad80310066050c34e882903e619143b783fd25c6296a0adc14f0a3656720a7c03103e61a74414876f02b500c60e0869d10521f440068031011a053c002856719aa07146a58d531416321a0e2c1c10d3a20a43e88031011a053c002856719aa0034019807d069e1e0c3b782791aa605646434031806601f40a1814f001a102434e88290ede00140188b3929b63252018c69d038220cc3cf88310ff620a40e28c871602323463286eb0e2e073401841c583821a74414876f25c6250416f805f1621053e019807d069e053a0e0c0530d3a20a43b781f302b607cc34e8829020e533a0d6d2e3192100ce31f80328283142400240bd850a0012019c141017a52cc01940bd90ce2e0c43386b10d3a06b40dd403390ce00cc34e88330f3e06ec3c18803001a18743478dbf02f2079c24590cd1dc232c406e8353176622c418180bd0b0e166c1e383c90b522e5c5c1820107224b1c9c741ad8ede0b7c97194db00be2f12019c1bb0ede167434a803306d211e4294833d035a0e0c4be8b6f0f8603f42c088f71fe506ee414869c835b003407d9421093a216422e91731ce9050603e81f30d3a20a43b788030b4e183443040d1a81e284cad881cb06e6034414c8257028206b4299853c83670014a4d8bda806300c45ca41af89b6016a0d5c1f300a635d41008b3683430684af695e28353059c0ca41a18d6609b4a58872b0e5a49143ce82f704d20e520cdc34d01390656868814e83031a9489240ff8d3e1a9405a863b0bd603e43ae40e78b96175404a4037a356469427690c4803f007c26d808d006e039c1a4801f09ae03fc26d93912a8e15542a9939f0d4a1ed207fc01f09b6135c2c9801f2b0e00dc26d808d0d4a081c42740e7803e136c26b8592806f068400f40218b5e025200fc2b9003e008414f83b5083a1eda010c01f1a461a1c0108f5d025a005c00880250b5e0f92010c0ff0042495431b9183003e348c0d48037032a039c2bb888701b2060489241958a52039a0c0d2552c7217440d540e780421f2a01bc02124aa483400f8d23035203fc07d86870aca596402483b903023bcc198819b0cca0bac03486db02ce14a42c285e917c618e40468037032900862fb81af2b0e0df400f8d230be2039c0108998835f1b4431a85828357297c11689ba803f17dc04681a9241a016c34383351a4636fc2f5946b2696068c9da863b08fa495405d801f257a13320d4c0ff2705069e21393468347106c215808c834315e41cc404d81762ea4b214037a31e54841ff8f9f009a438401b8e88832b463c1ff8f9f009a44220c8c0c92b8d039e0738584831f1524882401980323b620c5c0192409062600c83148303006412e417f803211520bdc0190f7903e600c80f882f300644a24039803200e208ec019023905de00c968282eb006462c4173803241620b4c01913bd055600c85d282a70064263414f803253aa0a6c019072d005e00c801682870064234413f803247c209ec019273504de00c9164826b00641e0412980321d12093c0191c19026600c809882430064759411b8032305208bc0190555045600c88d28203006412640f780320bf2078c0191279037600c80dc81db006445d40e1803203b2066c0190b2d032e00c8f10819300641dd40bf8032487a054c019242d027600c86bc812b00643344091a2c21814074833f06550206198803fa3fa04b424784c0806b00cc01f803515f200cc2f28035007e01b494c8ff70d2a000404684dd06764cca01fc0330d2a023401f812b0bca163c01a92991fee02047da881b2642078c87b81b4810316cc94c80d700ce0cec42740678c6a3674a0c403f80da00ce01d808d00661a5404883dd007e0f34040403f803200ec0488369093e00fc2348094807f027497688270ef220a43b7806706ba19cc49d803f279d0276048800d0d3a20a46a9876f2a8230d204ac00d188220dc5ba4091803200ec0338369093e11a4048860d28e22e0c0aa8bb88123006401d8369093e11a434e81e71052209c85680910b12037c1e4897d2dde2e0a048c8671781020619e899080cf00ec0198081181a019a040c0190076127c234836880cf)) (q (ReplayFast.packedGroup 6 0x1bc094839f06f61574369863500b61a9404685f1022904a602d86a50d0e021c2fb934b011a17c49d78457022b213c06ccedd0f6902fe0898711204902a605481ce813f0d240d1404d814a1a1c770861d296642849f98559013e0c0c301804d056613ec91f8bf7017e037204fc0a50d0e42842ac93f329663b84331809f009a03c45fb82d500b61a94487409f814a1a1c850855927e617dc03792bf01b252d404f8375017e2fda06cc12928d9027e05285f1041e1a1c95f93ab0bee4fcc04f806f296a0dd40be8bf7029a1d7403d8ad481834f4483390a0814b021c0f380670366027c0f88337008606b4af98773100e39fc0c981fc813f07ac043c6230d1a051c49b85ed0e6a165491f9215022901be00f800103fa01bc021894b2482079c2c4814301f6001435581ab032e05640d9848701760b74b24814906aa1e141a2406f81f6001400f800103fa06ac0bc81ad090e06cc101817501f60014355801f0d1a3b3c0f340438dba01bc169863d00860694524406f80de3e3423b847d010d01be0448043011a06940fe84e7013e07440898ea500ca01bc029409f8696022402184e7013a02340d28f5703ba3cdc032806681132f3c0218911013e291c060855b03b6001404684e5011201947a3409f86962134021834b05a6069404f863d0bf2173c04e808d06760ddc4a8409f8086173404f92d5254211fa04fcbcf008606945da89370bf102260a780710f72056a043c09f2a45010e043804304b2022405b834b1f1a0b4ca9183a3013f0c8c19d40899f1a1eba021c08706960b4c0d2828d0512010c69b81a90425021e04f808905a60d2c14680872a461b74144809d1f1a06945d58227042639dc950859b026e13fc7534089814a028c04f808907161732044c2d3069602747c685ed295611ec31e85fd04b605dc06c834b0112021c48783a306220c1c04a813f271a14b20bbc2d3069602740bb852703a2044c06c827d0f76019a0d0c1c70341000e001896c83fb000c6ba41a9800606a20cac003032902be00180ae83ef000c55f41f3800627ca0f3c0031af1079600189ce83c7000c3d041df800651220eec0031199076e001884483af000c66141d5800647520e9c00321b50746001895c839b000c86841c5800636920e0c0032b7d06ee0018ca8836b000c6a841b3800630ca0d6c003178506ae0018d5c832f000c6704163800635ba0adc003146d05660018a9882a7000c521414f80062d72098c00316d504760018bca821b000c5d1410580062fba06fc0031af9034e0018dac81a3000c6e040c58006365a05dc003192502460018b908117000c64f4085800629e203ec00314d101c60018b0c80d7000c565406780062cda02ec00317a5015e0018b4c80a7000c5a0403b80062a8a006c48b0009000e02e803b00ae000c169811d00a609fc109808b008e1a4a001c067000a01c4042807d000645b4006943d16fe0be466e800d00d6570c419879f10621fec38d943d06b60342042c057028600ea03ec05704c2000c5048c8d19f254cc99281d5010901c6001800d1aed019e001800d1aee000c647800319ba00ec29281bb0076015c1a7876f0f06056202ec695007600348824057801a00ec0b1800d0006015c30f80359aee323c5df878d19b9003601d806b0d2a01c4006805d006a019c347852b032618746df90a10bf232c491f8afb01ba0242033c0350d1e017401d800d0a5601ac34a8013021a064c30e8dbf214217e457d825f078632c201ac00d006a01c401d852b000600cc24e8afb01fa1a74ab1882880bb00ec488800c807700ec036806680771a74419879f10621fec414876f00ba00ec038800300fa07cc3c792e318de223c532403b80ba0034033800301f6149c05d803b09aa01f495a82128177019c4a5805d80ba019c001869d105220c43b787e70ff602ec52380c500fa07cc97182f70f1e2f3c65387590009031600180d281771a74414876f0006017434a80bb14ca06ac97140bb8d3a20a43e8876f000602ec0628c9a8177000c08296a5194d017634e88290ede000c05d805d018a31ba02ec69d10521dbc02e869d10521dbc033826100ae000c4538a6525c607d404240bb8006031465e40678a32015c03381fb136201ac03e83d7017617ccadc808d26421a741b688290c1e1dbc97182f10c9e06b47e78c888177015c03381fb032d019e000807d03e601ac0c995c310521dbc17b8a3f03e601ac0c995c310521dbc17b80fd25321a542f98ff700ce5764a1740678be602340c992990b1e06d40d9855b26420f6c03383b080d701ac2f280030bda00ea035c691026201ac2f2824b0c361cd40a180bb029e01f2035c06b05d6165406f824b04be17b45ab8ae0829f089c13a8d9d0c79037e2f2806b0496037c39a861b0d2202740a7830902a60b5461e807d0a4a17b4904808d20723d5c427415380d61a74414876f05b6092c06f87350c3618f49e485ed08fe0354a138290829f1cd430d85950bc617b490a406b80d61a44098c5ed111901ae03585950d2202540a7862b01be050c39a809d00fa05cc0988494829f02ec12540df84f60d3c03e40bb8286054c13d807c80d7179405d814f00d641a406f406b8bca000c03585391ab101ae00685e500d5053e2f2869d0b2a1a4404a84810176003428d800310621fec2db824b0c36092406f856d08ce) (q (ReplayFast.packedGroup 6 0x58c05d819701be06a4a6d96a106b61db412491f90496426c0f3407980f2055a0e3c57f2ce605920a3c02b220904f609e814702ad06de0db91b8814f02dc05380ad08b5070604394be835f3cac8d6817d236d067e74c817d204d0476084806a81f7066c0e0811d01f6066c0e0800103a2016c39e820f138e07441ee819f00c21c2a08ec1af03a1014e08e81fb00a5066e294819a8383149c0cd81c0838b44ac77a81792259070608182c702b106de8de84ed219106ce0438fc2828304540a041a9840207f20d3c53905ba049433f41a5801a045425e419588a626820c9c1c501a214c4069418f835a037c35483b2811b0fac046418987d202320c3c3ed01190606205808c82fb10340464179881e02320bbc4110119018e031808c80cb0194046417587e202320b2c4e90ac505862748164800b142c002415d8a1a00120abc50f0009054e288800482a310dc00241478872001209ec491000904ae24980048253149400241158a460012086c1b7002d03ee1e78042814b17c405240d581aa3e02071c5f1031d035e015816081ab0adc0c440cd8d52027e01580de810f056404f80bb010e41440cb408783be0754245808701aa03340ac88d70382144c07180d7136a1634046810300ce07f40e7958e81c7021c06a869103aa077c24581c10a2631fc2369215148e375206ac159013e07540ef81b30176205c3b6895a810f021c0f3409f8382077c07d80de810f07043598001028e07f2028c153038e0432026c5bd222d00e66ad8ad70ec22d22015c02b025217c410785f7011a00e4043806f26d60134095898103960e12026c02b00a218740268dbf0252021c34390a10be2083c31d8643027a03e40c0875c805704a42fb802b122217c41ee808700de027c9a584df0345027e015891102520f9c1a785f70be201bc31a863b06ea035492a82371efa39dca37863080a3013409485f7011a17c401c802b010e01bc071809f1a962444646898104720b7c3b9880700a22f745ac82c100ca0ce2028d44d17be01445ad409f825200e401581150d5a027c1f385130d0e4a9a04fc1290be2054459981290be205442fb808d010e027c94d815d025217c40a885f7013e021c94d820f022a00e40468157025505760fd85a500ca2f941f882cf1e41027e09485f7011a021c9a5809f025217c40a88039022a055e31a90cd06a643945df4151825217c410781150d5a17dc046808700de054410087070b5a146c28a83c9000a51149a586a5135d054656a803902521a1c4be879927ea49a208ac115160104ae89d86a507bd045609485f7011a038c01c81150be20194095826f170504ae5c68b0903f61d3a08ac02b1222321a071c12900de00ac08a834f01c6001435584970a36057440e4115825201bc01c85f1092e146c08a86870b4504a6094812b03fa021c0f381d3017608740d641298056059c0ca806d03fa013434780bb27e64284115835304924e3c3c2924529b6019a060c209035500e601c8197005607bc02640398072030422c804c818300ac01c89110bee023403f874319aa0f9c28980c12466335a060c7d90eee319496592e2807317dc04686870be2021c037820f009a36fc24482530182061c1a9837f0c3a52cc8508cb126d607840a88c6f25c61db43ba92d70fae4e3c12483c301f200e44c983c90d4a4884ae5812882a3013424480c10be2094c0a88afd15a2200497141518d0e17c42fb804d09120304850852f04a602345cb897d1cfe1f7440587772bf24b8c328927918d103060438cde80ff065c2f88cdc80bf023410783df062e3cea01cc9af0d4a218c69e85bd226d00ae026802b1b7e1a3c30e8deb214232c41a8809d09f605d2015c0872966053c9f9804d0072027402f8c2508e218740a790a12966013401c809d00be04f403793f3184a2ed403f80c118fe00ac3008319012904f63318560805701340a790a10182228401c809d00fe09ec02f94b300de4fcc6128bb5011a36fc56980d50c761874494806d04c231fcae4860101c20254497830700561d74209886b19722c8c690829b065d03060a793f3009a428430e80c10c0648fc04a813d060e1ed2060c039013a01fc026805f296601bc0a790a127e630945da8dbf010e198c33286011fd2143c00893d50dc203e4037832d2d9e1a94b2c407f809a00e404e805f296601bc0a790a127e630945da808d1b7e2b4c06a863b0c3a01b4043830305164eac3058663293e069c0a88f4f09820e740bb85f880bf053c85094b30c3a52d40ab827708ba4eaa01cc04d029e428427e86bb1b7e4fcca59861d00da021c03f8ee10fde030402f84f902ae309406a8471011a0f74148949f0bf239dc01c839d02ef2a5c1ee808d02ee1a94187965882ef0c6c65c813b163901fe0268deb1b7e053c85093f303721874a59808700de48842ae870f08c20dac0bb81e703ee0cfc87d807f21e505de0a790a1045601346df94b327e606e403792210e1e52042ae84611bd62b4c03685f7011a027c1c2845f19423e0c100913a829f1a3c026414d83ce051e05d90d300cd04fe87986a5221104de5198b590f722c2202fc68f1dc236fc02f407380e601dca64828a8253146ca6f8d4c822b32344c0884881830b543478ee11766085c59340a58bee23a2026c115009a0294343806f0181045604380a50d0e17dc9a591fb009a) (ReplayFast.packedGroup 6 0x4bcc11980438002016c35280070bd606f416385f10c7618d4a91820f074a1d741a9967b01263c3c11785bd027d000e000805b0d4a13642f581bd0bb2100c00584b5148a0b1c2f8863b2a46083c1b7877d046200fc06b81190eba31cc05e920b02de07bc09b80392cf6000caee4037808600da050c403001500b6083815f0059027e07096b081234a6c238919702ee466a045d1c7239605f479840899442002a042c0651e4101e678e9127047e45ea036cad715c6189456d40458b260002021cc7702fa081a007c0010bee00042f88001008a003c353865f097e1a2c979960e801f011429588a9001e01b490e80b700f1003e000852b008a22a4007852725a20d5c2578a450bd6100c04281a30c7618d4021406d808a12fc293806d00f303d4b2c4045897201e402280f32cb1021e2f58000808b000425c84ad00f21a8406489cd001e14ac02d88e911be149c08a802b0bd627b40429659206a4b6c09692b32c520112042c52701ee045c9ae96c480f3000446f86a70d160842007c00f0002011c257808500f21aec14780470a56015a042c0470a56532402b8001095e01e62f58242801f12b4007852b09720214b2c4047897612fc928800f008e019c4f386bb0c760b0a023c001008212fc92880470d12068c2ec8402808f01040d1804702aa05a2023c4bf001e49443328068808317dc000400f800217dc0008731002a003c25f80410bd6100a007c0010bd61cc4007929b0a5601e425c9658808301240238041034618ec11b40798002015c00f8067010e0044398812f025a0454b14868b03461a9c04d83c901e601e42ca8c1e810f02140d1962901e9021600083e111be04bc34581d506161a9a033c5f10001015e00085f1000217ac02b40458002460c022804b05fe021403391251461015e00f80570026198c32f80692cb2005c03688e90985021600089ed00b6335c03e82ff1e5e14d455740798002016cb2c9035005627b403c8cd700fa22b409f932702f2443203ecc8d155241446d3407980ce323403a8103077901d65188abb18e22af2036c4ad2c52068a02bc0010cbe007c006802b13da0c04402848f0cc6020c02b9659002e028cb1481a327ca0bfc5478a9300cf14c488083a9221d015e000805b0962011c02081a320e22d5cb14838723fa3a3a021c00100b62e7201dc14911c6216a00fc0430002149c00f84d70bd617c445f88e911be197c333800d100a04841808045064a41c401d8e8e8087000426b94471152068c331800d032a18d4301400382ea15041054001800201b402b40018086065c02b80010056037c0d68003008606ac0b181f702b2349c3ff879f24c2019a001c00301c6015a038c07500f101ae90a805c80af01ac02b89110005015e05d809f03fa06b41018043032e000c971876d23f20b7c1ad92871ca6051402b867d24c614bc2a080bc80d7010c0cb8159017600ac82880de808700ac02140539e4e46a40be91b28087000c0de808700060224021818f03f9010e2f2804300a6000c035807127ce011c071810e80e3014c00185f30166100c00081e7035605d40f184e5226d01ae0018053000217cc03584e5034901ae035802b00a600044f681930be6019c0328f4680d7014c00095d880bb00340a0405383ce000c04481e503fa1624001808903a606f4043802b03ae486c0fe4051816a49ca001c003010a010c028851b00ba014c045405d820e00ac02881d70a36000c0218085015d0146028819b0005014600080030086079407d802b03ae02140d9403b92de071a019c2e309ed000e04280030066146c3ca81b4806706d40cb8003010a00cc3b9876d0eee201c8fc92d7017600040fe86ad0d6a021c0a1809f035a080c2a685aa806700cc083926c806700cc0a3818b012200040fe81072af900ce0018085014201f2001c197036a000c042803303fa01842f6814c800700ac0428087007606d4060800300a201740358fc3034207ec0ad406b8d52192c0388131147a01aa02ec02b010a04743548ec880a300ac08281f300a21ea402e40c1807600040f2808703a202140668fc280e31aa40694003805603443548087010a000ca8d403b810e00ac04281d700e20314045816d007501c601581d7010e0214038881d0fa603040d48f01037503060428087297e00ac0eb8087010a0302038c02b03ae021c04280710382030608e810906b6073439f40718056075c04380850352323440e8001248a07f417b820100e1021604281d3006602140e9800102c606d40e881c90175021605d808502ce098401586af025601b40fe81b501be0d6c0e883fd0182283c463879903f208040e19227261503061ad82df05e20ff4b50876d1096092412589010182079a095c043032d0216021813d02560864042412b80561acc03681fd036a037c0ac814302c606ac29c812a843304a40c5413d817606d416f961e82570b7c2af4029827a055c095802880a7014c4244217869a04a404e41c9839206aa0e2c20f01b240d410a85bf0389084e0db803702ee31da108c12f2c1d08360db820998ee05e4103d1b5218e13b48d741ef9ab61504697418183023c7c0bc91a2830306040bb8f2083c3067c812411d823a03120efd19702fa46620eed5c70975076e3cf95b083ab032445441cfa0861db20d4c07d0212022a0a3c1470a5204a40fe802b00ce)))) (q (q (ReplayFast.packedGroup 6 0x24e03780530032051428d809301be04f406b802b021d03960f581f081af0b743428483024a510c43c87cf0ef6070c182821f01f5024e03780530032051428d8093015f072c03780530032051428d80af029e07042d180e525ea3532057c06f00a600640a2851b015e356c6818d94815f0b74341821f03e2207c73d8e1706aa02bc83a409380a6051406b80a10125035e0158c408143072c827870d005a1f6411f81da8127312c61b814f0b45024629c80df1ab602446148079843e0d7403c80068123037c57781851675006600c80930056035c0d68091012d024e033802b00a60f7425b80d7035a3fca00cc06f00ce024c0298019044e326405081170253002c901863c822f00ac0378b572c524f1c31a812902e102860298067193218ec050401980ce014c06c806f00ce024c3ae863b00a6052400580190805024e11a823301722d5c01388e9012501e67c08e7b1c2e01e2077cc5529ba368a048c0911e3901be02980f500de0a4a04bc1df1e3901be04b805301ea055403781170af203bc0a681a100ca1ed46398eb72a8e13249c58f20829b01bc06b805302aa3c748cb817d23324e2c0a4801881df03bc3da4117812e045c043806f01ae014c0aa929b029a3c840e28f1c829b014c0aa8064822f014c0aa80cd0302052400c9391120d03be02981551da9025e04b806f038d025e03780d680a7010404b8053022e23dcb074053829a021c238806708ee11f402980ef0afd053604380cd008205320b8c00707f205bc0cf4117828e045a0b7c00706520c6c2de94d6812f021c0208171012e18d40b74171808218ec0b7c14d0199025e020814d019a11c40298117028e05bc0c792dd16ae0114b148097001e3d6c094822315ed05bea7e8e17089d05360b7814d053e46ca0b7d1a902ee3c9a0a6c1791e4d03a68e68f3102f2472a073d18d02e205f40da4001837a05e4000409fa3ca02567a3817923c101fe29885411ae101a618480e68093021c02080e903a201240e481a2809303a40668041029a019c02486650321012602080cd029a07340e880e9013e00f4033802b001e301c05f80490792025403482db05d607a474b818b03a618dc0b7816b00fe01720e9c1cd15fe0bcc3b9876d100e47e40e994cb1665074e59c8ad715b6066c36341d1823203320e6c0cd023201040748087019a50240a6809f0346044caa385291e1a15f204fd22f0b5e027a080c5b30201072601e9547080504fe5a381cb01bd01fe8f2888303dd000e001807e800304fc00040a5814a000202fc00300bd03fe07f8000806b000c01a41c78006285a0e2c0030539070e0f68000838317d400041bda64e00020b8c171000106ee1678000836f000c29d41b5990200020d9ca53000106b6001899c8357290400041a988d600020d0c00326fd067e001854a8337000c99e41978006094a0cac0031941064e00188ac831f4834000416f80065b9a0b6c0032565059e001917082c7000cad5415d8006504a0adc00324e90566001835082ab136c000414d8d4200020a4c69f0001051e3458000828b1364000414180062c6a09ec00319a904de0018cde8263000c1c3412b800633e2094c003071104860018cfe823b000c58c41198d4a000208bc6a70001043e0018c16820b000c68040fb8006341207ac4d7000103ce0018bf081e3000c57e40e985a20002071c0010be22a7c5e3812907cd038602d8a9e81bf000c66b40d780060e0a06ac00f001a07740d240d38002000c17680230d1608c419696c72d5903460158b38819b43d40208f2502762ebc8dd9029005e03a4005932d242a40d48fe81b7016e02f4aa3921c81930004352813f264e05f4878406ba72601aa062c2f70ee61d4412380c18082019201ec00f007902fe001833480b72cac00085f11a9a000c00085f719aa06fc081805a80db000489e86a52261016e100806524a60bda01fc58b0001000e000805b0d4a000a01ccaf31a062d1a001c0010006016c01c80fb10ed00e6000800300da044c043805b008200e474c9029007e0a7c79a902502ee40a2059d12907923bd405981771e6a44b2021c061094d00e6000802b00da000c2f89523041e18ec1d280390eba41241494039800218ec1d283530086548c2f585f108ce01b40018471007203ec089819f017d00e6015816f00da000c28d8039018218946a58c8d1302236451840c1805601b451c8b0f05be000c19082f5168502ee01b815c816744ac894817d1de902be6558c0481271004005406d8082024c00085f100060f74a91820f225201b477a4093800217c4001804107ba17ac015834d2a460c841d083a7278a0ab416b8217012601ec29a89810a520272049d39715a6002a03dc3dd23563ca4036c06504c9010e00080030b2500fe74c8179204d000e000805b0d4a000c0de803f0086221a01fc03f0087000402d80030966555a01fc0870002000c02d803f08ce12ac0de82c7005617c4107869f0c760e941a980d501e21d7403d943700d900fe00085eb00060a7c02d84d9096e06f42f881c48007000400180310bd6016c35281bd09b20b1c01589ed007e002c90a8405080602dc0128943042500fe000804300b61a94001863b0efa52dc01f87b48087000402d86a50bd63cd4015863b074a4d5c7c08042800700ac000805b09b217ac0de85d908062914352800b0006) (q (ReplayFast.packedGroup 6 0x220c31d9147088a0d9c8ac802520da01748704007803a183c309861100be002c0208261004e16dc35f8053009e018c0149163000e06dc8e5801186b6037a005c04100ce24a41308023004e16dc35f817500f601e4027806500c600a48b180070016198c3328599002100a6013803106d6472c02283670889001e13080270d7e2c848bb807704b2001c31d8045088a06641b381312395004635f80b9016e06dc1188331239647f4096835b2076004408389cd02790076307804112520984011802700be184430985b70d7e011c0ba807b00f2013c03280630096199400e80b9016e08c48b18b2122ee05740788331239647f481a812d06c240ec86780db09e2040ca30401d8c1e16dc309861100be011c0208175004e01ec03c804f00ca018c025892904c2007431e836b22c62c8441c800722ed007601386bf0c76011416284450ec6066409185450e8200e48f08255206a04b460c816522ee007400885770c0200a2025c04100f6019c49482610046009c35f89e10c0a112c8b180f10016001c31d8045088a0664091836102ba005c844400780ce001c31e804b164e44dc0cc81d926d1002e301845308ba05440db80e90032002a03dc4051f12029a023c04700ce329a023c60f0082009c2db80850c062784a1f804700f6325c488805680f7018403d40858cc601040138047810a0f2403080471a8d0216013807b192e003c25e80fd0e322c1203dc1070e322cb203cc1751e7901be0ba80de80d31acc24d8499115e0bca02fc2f9001101760ce808e8097012c8a2400581ce001202cc0690009014e0dd8004808b06d400240398366001201bc0f7000900c61868004804f04640024025861e0012011c14700110066088807f013d00567cf819a80170f740158b3904ca4762004c0bf0009001e002811903450016015800900a600540aa81ab00ce021c00c8007004e078400581132c46551c40685790c6a15ec23b80cb028602cc0d78183064202ec03d89a10d82001404b902f0045001e00a805302aa019c00481ab00320f740034019802a014c0aa8087080a100c7c48019026a0092003c053002a0024003815500ce06ac064826502763c7a003c009002a014c0aa8087028e4b7c81a8027000e52ac18e8169001615e431a857b08ee02ec0b989a10c0a198c0024007800e009c004801500a60554043806703561d74113820f080604a40a1863502de2a82013c0150012014c0aa81ab0089001e96f80150012014c0aa808700ce06ac31d800702da4dac02c812c800f002400a863b25be014c0aa808700ce06ac0a38143059a2a84003831d046205a40444007802a18ec066863700a605540438007030210147c48024800f0024003801500a60554043806703560a7ca1d80b0803300540298155010e006420240258012051c05b81b7004900560438014804b005c193402382f6002200dc0df032623ca00cc009017206dc0d4401580820054b1480190036014c2ce8edd0f6a237c096401b80a6005479a84df0032167400d9035183202f401b8453004604b48fe8b9e8047014c00a8f350036306481a84df017a00dc05190388037002400d805102b606a200dc009028e006c02980151e6a137c00c859d004604540188005015202740c189fd019203fc0ca40238036002400a863b0c6a014c79a814716ae03e40648c7303de01fc0b7813e8037006c0048663089605ea00dc009002a18d40a3801300460bac4bb94ab22c10056004805309be051c00d80150046009c175840312ee002c25580f88037014c26f80190b3a02e4028840500163b74255801b206a01bc3108a7b00bd006e029859d01b2002a00ac0cd001200540d481b7003610140c04015801208c400a805309be034c81a812d265a02dc05e840500163eac106401580a6137c0668009028e004400a897708061994005801b206a04b408680bd041202dc616401b80a600642ce80d88033019c0208019020a35c40e58b3900ca3b8a00cc0190036050406f812b00ca05d429c8f29272e3c8200dc05309be00240a3801b13da014400680f902b6052a00dc05309be006400d80251692368c017c065039606f2012c17500fe14e402e8b59287e021200dd0f903962d640328f288033356c6dd81211b861bc465d40098082002400c808700ce00ac9799357025e22d473b863b0eba00e200cc009010e00640048053019a516c47b9627010e019c0c0802f029203b4003800100de00947c9821508be16040ca82b100ca006a037c0cd03023d5c0c680051f26083202cc3e3001500e60d68f1d204604ec8774025841a054a00cc403080a009405b81328013021c03780530032051428d80910072002406f813d24925354079400980de0064048803900a6051428d8009039615bc3fb87d100b22bbca218aec80b3072c2b787f523f23dbc068400980de006401c800900b201e46ad81a7015d01660298145184d00260378019012200e402981450a360164004407980de006401c8079012500e602981450a36352c07d803901ae02ac120820100ce03ba06bcd5b188a01e4072409180de014c00c81450a3602446a580d701f600e40878d5b00f23112087c51b0dea352a07dc6f501bd035e02981451a96146c01c80d701cb369c6ad80e51889035e02981450156352c28d824104020704077409180a600640a2809101a2) (ReplayFast.packedGroup 5 0x8c400980a525b200140459521032e0c841c791111f3e0d6c0038b8e802f019c107800f001a00942bf8019130201fc89e4011804e003c00680090002009481a8011091e140c3ad80830afe02d40d88c8d1ae2006400e8e8f06b601fc03380871222527c0cb806c8023009c00784bb097a031c011400d8012045400680270052069400881570036438a008c115001a009c39884bb00e2051c1db8f1300420352000c025002235c40048c8d002e003408a8147004e069425d80fd020201ac0248001019e00a40ad932f01d20d6c1b280df023a0194a908ec31e7a07d40ff8189030e047a014c115001a009c398802f0349006e0c1809c803300946ab4017804a004400b801900fe01f406f40198022005c00d89ed004e443a00bc009028e14ac00b80270976068c333803d024e175c05b81b70101005e0088009004a355c4f68147004e006401e85c927020ed42eb80ad016e06dc01480171d1e4a5c08d401b803627b4013800f0032021c47d4025804e0092014d03502c202641768946804b1594007802508ce00a400681a50e622a04017c0bd013a060caaa40298aca27b40148b3900ca3bb47a381cb00fe037a014c5150a6a15b47a3910f0fee04ec03281cb0ede49b407840258012051c01480b7005e00940048029001e00340d284bb01fa01ac02480010ad6027c22e81570047008c04e402f801e159459c802f001a069425d80fd020247f403580492a4200040ca81cb00ce24440b18140805f15944f68535013e3d1c887803d0b9204e400b909e8053159401489ed004a2ce429a809f1e8e47949c08177292100a600781470aca003403881a509761cc407e806b009200042b58095055e01440b5932f076e3c4c1988059006d0096043856513da00f400c802f01bd008e0758183121100764f6807f239d004629380f50b09002e00480078082001c0138067041e002c00880651dfa07ec3b340118016001c033820f004e16dc567936b1612080c89b81751609002e0038067041e009c30886130b6e1afc9b5800b06b6065c0379136801716dc9b5802700220194005401180a63cc42de80311e15002e2db936b00ce083c3078027009e018c0058031004a059c31e8011009a44da008c01124760574009819907fe4b640618e88802300442de8045258e45da008d147258e4502005c0270b6e03a48e591350c7616f48c39159258e52ac8ba40078b6e010403d860f0c26184402f801d00160104013800700ca3cf42de8f0b0062004479840078c1e16dc033801d0c26184402f800b0052001c2de8022805324a4a55836b17560d3c06f90511459008e02a804104c2009c785806302f2))) (q (ReplayFast.packedGroup 4 0xac00280091576038456288131555003600080670056001400780090286271c562800b14ca0d6c0e7926c800b001c000805b01820012003c00f001200340688067020e001c08380670432417c584401180ca0012007c0010012003c068802b00ce2fa46a681050642041c16080c4801f002400780671665003e03380090d7e00d2006c001007e00260008009027a0034005867b001e08045c38c86801f00040048b2a801b0024000802b1aa500260838009001a0104021400d840209c2004c107001a1acc02080612a7620243eb80090ca21292006c02b1672017c0208107001619ec2c4806129be1f543e78807102247e42d485c10b860814046959900661b12004c061094a01a4acc400782822c248188a32800b147c0df802c800300ac020800d00020094013800f0022001425d84bd0e620f2420c80fd000e00241b19229003e323441580670eea021c396803b00e90026007818a800f009c00780050976000425e800d0012051c31d8be32672001c0858067010e005c22b816503724cb405a88e901ba08c48928015231d001e0a3809a800b00240a380010cce05fc013800f000a019c31d809d02b201cc02b40058012051c000866702fe123c013800d1222005c996800508ae0592002c02700ce083c31d8635010e02d40dc8e8f1d8e) (q (ReplayFast.packedGroup 3 0x49b4acc87730eea1acc40387d7094a193420a85aa8017000ca728b8e8013041c00080030a2e417c0218b0a8003001400181070002086482f8cba8003000c0838b6100ca083c5f281fb1d22002477b800114a90026000922e800f00046a74005800200141ee81130012016c030800100b6042400340098006021c54b4005800600140438ac2800b00040708005000600440438b60800b000c0438136800700240028002800f009c81b400580020014003800f001200ac033800d0a36004c0058d4d1b7a02846d5400b8002098433d800b002a352c0e583ef01c50056000851b02be1fdc6b583730431004e000800d00ce) (ReplayFast.packedGroup 0 0x4100ce021c0018007000201840028003020e002410c800b05be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36196 : (runProg 6 (evenMask 217) (s36196,get4 s36196 0) p36196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h44 h64 h68 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36196 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,Z7084,(R u1 Z6 1)⟩,⟨(R u26 Z879 26),Z4643,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1814,(R Z5426 u93 93),Z1814,Z1814⟩,⟨(R u117 Z2764 117),Z6178,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z268,Z4071,(R Z7252 u28 28),Z268⟩,⟨Z1113,(R Z4993 u107 107),Z1113,Z1113⟩,⟨Z2083,(R Z5527 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R (R Z6721 u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4220 u107 107),(R Z7463 u80 80),(R u26 Z446 26)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,Z5642,Z2332,Z2332⟩,⟨Z3375,(R Z6807 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z683,(R Z4434 u107 107),(R (R Z7693 u28 28) u44 44),Z683⟩,⟨(R Z1600 u93 93),(R Z5223 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5759 u107 107),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3589,Z6925,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7124 u44 44),(R u65 Z30 65)⟩,⟨Z932,Z4730,Z932,Z932⟩,⟨(R u116 Z1850 116),Z5449,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6362 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4094,Z7291,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5016,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z5550 u93 93),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u116 Z3106 116),(R Z6742 u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z499 12),Z4322,Z7515,(R u12 Z499 12)⟩,⟨Z1385,(R Z5128 u84 84),Z1385,Z1385⟩,⟨(R u126 Z2377 126),(R Z5672 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,(R (R Z6841 u28 28) u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),Z4494,(R Z7740 u28 28),(R u7 Z714 7)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5242,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2570,(R Z5795 u107 107),Z2570,Z2570⟩,⟨Z3620,(R Z6961 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R Z7173 u80 80),(R u65 Z66 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4931,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z5472,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z6438,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4130 u84 84),Z7342,(R u7 Z336 7)⟩,⟨Z1193,Z5041,Z1193,Z1193⟩,⟨Z2187,(R Z5580 u93 93),Z2187,Z2187⟩,⟨Z3231,(R Z6759 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4350,(R Z7574 u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1461,(R Z5155 u84 84),Z1461,Z1461⟩,⟨Z2413,Z5700,Z2413,Z2413⟩,⟨Z3498,(R Z6869 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4535 u38 38) u102 102),(R (R Z7763 u28 28) u44 44),(R u12 Z771 12)⟩,⟨(R u65 Z1701 65),(R (R Z5263 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),Z5852,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3663,Z7042,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3955,Z7202,(R u12 Z158 12)⟩,⟨Z1076,(R Z4971 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z5508,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z6614 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4167 u84 84),(R (R Z7419 u44 44) u80 80),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5071 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5606 u38 38) u102 102),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3319,(R (R Z6782 u68 68) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4388 u93 93) u107 107),Z7613,(R Z649 u93 93)⟩,⟨Z1563,(R Z5178 u84 84),Z1563,Z1563⟩,⟨(R Z2452 u107 107),(R (R Z5725 u38 38) u102 102),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3545,Z6894,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),Z4582,(R Z7827 u44 44),(R u65 Z843 65)⟩,⟨(R Z1761 u102 102),Z5296,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2659,(R Z6002 u68 68),Z2659,Z2659⟩,⟨Z3721,Z7061,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,Z7090,(R u1 Z17 1)⟩,⟨Z897,Z4649,Z897,Z897⟩,⟨Z1818,(R (R Z5432 u38 38) u102 102),Z1818,Z1818⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6195 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z287,(R (R Z4078 u38 38) u102 102),Z7258,Z287⟩,⟨(R Z1124 u118 118),Z5000,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2097 57),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),(R (R Z6727 u44 44) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4226,(R (R Z7470 u44 44) u80 80),(R u26 Z459 26)⟩,⟨Z1369,(R (R Z5109 u84 84) u93 93),Z1369,Z1369⟩,⟨(R Z2342 u125 125),(R (R Z5653 u38 38) u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,(R Z6813 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z695,Z4440,Z7705,Z695⟩,⟨Z1604,(R Z5227 u93 93),Z1604,Z1604⟩,⟨(R u57 Z2509 57),Z5768,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z6932 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7132 u28 28),(R u65 Z34 65)⟩,⟨Z942,(R (R (R Z4910 u38 38) u84 84) u102 102),Z942,Z942⟩,⟨(R u116 Z1858 116),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u117 Z2862 117),Z6374,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4098,(R (R Z7297 u28 28) u80 80),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5022 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z5557 u93 93) u107 107),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6747 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z531,Z4330,(R Z7523 u28 28),Z531⟩,⟨Z1389,(R Z5136 u84 84),Z1389,Z1389⟩,⟨(R u126 Z2390 126),(R Z5678 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,(R (R Z6845 u28 28) u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4516 u38 38) u102 102),(R (R Z7744 u28 28) u44 44),(R u7 Z722 7)⟩,⟨Z1659,Z5248,Z1659,Z1659⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5802 u107 107),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3642,(R Z6982 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R Z7188 u80 80),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4955 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5476 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),Z6510,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4139 u84 84),(R Z7357 u28 28),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),Z5050,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2207,(R Z5589 u107 107),Z2207,Z2207⟩,⟨(R Z3235 u64 64),(R Z6766 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z609,(R Z4371 u93 93),(R Z7588 u28 28),Z609⟩,⟨(R Z1472 u30 30),(R (R Z5159 u84 84) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2425,(R (R Z5709 u38 38) u102 102),Z2425,Z2425⟩,⟨Z3505,(R (R Z6880 u44 44) u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4549 u38 38) u102 102),Z7777,(R u12 Z776 12)⟩,⟨Z1712,Z5272,Z1712,Z1712⟩,⟨(R u116 Z2642 116),(R Z5959 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3690,Z7046,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,(R Z4051 u84 84),Z7219,Z194⟩,⟨Z1088,(R Z4977 u93 93),Z1088,Z1088⟩,⟨Z2035,(R (R Z5512 u93 93) u107 107),Z2035,Z2035⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6658 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4186 u84 84),(R (R Z7434 u28 28) u80 80),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z5090 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z5616,Z2295,Z2295⟩,⟨Z3328,(R (R Z6787 u68 68) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z653,(R Z4395 u93 93),(R Z7627 u44 44),Z653⟩,⟨Z1574,(R Z5186 u84 84),Z1574,Z1574⟩,⟨Z2458,(R (R Z5731 u38 38) u102 102),Z2458,Z2458⟩,⟨Z3550,Z6898,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),(R Z4594 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,Z5302,Z1767,Z1767⟩,⟨(R u116 Z2695 116),(R Z6018 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3737,(R Z7068 u80 80),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7096,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),Z4671,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,Z5437,Z1831,Z1831⟩,⟨Z2842,Z6231,Z2842,Z2842⟩⟩,⟨⟨(R Z296 u102 102),Z4083,(R Z7268 u44 44),(R Z296 u102 102)⟩,⟨(R Z1128 u118 118),(R (R Z5004 u38 38) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2126 121),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),(R Z6734 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4234,(R (R Z7485 u44 44) u80 80),(R Z488 u76 76)⟩,⟨Z1374,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1374,Z1374⟩,⟨(R Z2347 u125 125),(R (R Z5657 u38 38) u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,(R Z6821 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R Z701 u80 80),Z4462,(R Z7714 u44 44),(R Z701 u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5233 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z5777,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z6937 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,Z7142,(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z4914 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5459 u38 38) u102 102),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2868,Z6406,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z328 71),Z4114,(R Z7302 u80 80),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5029,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z5564 u93 93),Z2171,Z2171⟩,⟨(R u62 Z3182 62),(R Z6751 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4335 u107 107),(R Z7528 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨Z1393,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1393,Z1393⟩,⟨Z2402,Z5682,Z2402,Z2402⟩,⟨Z3469,(R (R Z6852 u44 44) u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4522 u38 38) u102 102),(R Z7749 u28 28),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),Z5252,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2590 116),Z5821,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3649,(R Z6994 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R (R Z7192 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z4960,Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5486,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z6534 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4151 u84 84),(R Z7398 u80 80),(R u7 Z344 7)⟩,⟨Z1222,(R Z5060 u84 84),Z1222,Z1222⟩,⟨(R Z2213 u44 44),Z5596,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3257,(R Z6771 u68 68),Z3257,Z3257⟩⟩,⟨⟨Z623,(R (R (R Z4378 u38 38) u93 93) u102 102),(R Z7592 u28 28),Z623⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5165 u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2431,(R (R Z5715 u38 38) u102 102),Z2431,Z2431⟩,⟨Z3512,(R Z6886 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z811,(R Z4554 u107 107),(R Z7799 u44 44),Z811⟩,⟨(R Z1735 u38 38),(R Z5279 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2646 116),(R (R Z5970 u68 68) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3708,Z7052,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R Z7234 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),Z4981,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5516 u93 93),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3018,(R Z6698 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4203,(R (R Z7445 u28 28) u80 80),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5094 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2318,(R Z5623 u107 107),Z2318,Z2318⟩,⟨Z3341,(R Z6794 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z663,(R Z4415 u93 93),(R (R Z7648 u28 28) u44 44),Z663⟩,⟨Z1579,Z5210,Z1579,Z1579⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5737 u38 38) u102 102),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3566,Z6909,Z3566,Z3566⟩⟩,⟨⟨Z859,(R Z4602 u107 107),Z859,Z859⟩,⟨Z1773,(R Z5418 u93 93),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6110 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3754,(R (R Z7072 u28 28) u80 80),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,Z7106,(R u65 Z26 65)⟩,⟨Z917,Z4687,Z917,Z917⟩,⟨Z1845,(R (R Z5443 u38 38) u102 102),Z1845,Z1845⟩,⟨(R Z2851 u53 53),(R (R Z6334 u44 44) u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4088 u107 107),(R Z7274 u44 44),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5010 u38 38) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2141,(R Z5543 u93 93),Z2141,Z2141⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6738 u28 28) u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4314 u93 93),Z7498,(R (R Z492 u76 76) u90 90)⟩,⟨Z1378,(R Z5120 u84 84),Z1378,Z1378⟩,⟨(R u62 Z2358 62),Z5666,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3434,(R Z6834 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z705,(R Z4478 u107 107),(R Z7734 u28 28),Z705⟩,⟨Z1634,(R Z5238 u107 107),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5789 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,(R (R Z6942 u44 44) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,Z7153,(R u1 Z42 1)⟩,⟨Z971,(R Z4920 u84 84),Z971,Z971⟩,⟨(R u117 Z1914 117),Z5465,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2914 120),Z6422,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4120,(R Z7322 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5035,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R Z5571 u93 93),Z2180,Z2180⟩,⟨(R u126 Z3206 126),(R Z6755 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4343,Z7549,(R u12 Z551 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5147 u38 38) u84 84) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2407,Z5688,Z2407,Z2407⟩,⟨Z3473,(R Z6860 u68 68),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4527 u38 38) u102 102),(R Z7754 u28 28),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,Z5837,Z2625,Z2625⟩,⟨Z3654,Z7037,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3919 u93 93),(R Z7196 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4967 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2013 71),Z5493,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),(R (R Z6555 u28 28) u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4158 u84 84),(R (R Z7407 u44 44) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1229 u84 84),(R Z5065 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2282,(R (R Z5600 u38 38) u102 102),Z2282,Z2282⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z6775 u44 44) u68 68),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z632,(R Z4383 u93 93),(R Z7601 u44 44),Z632⟩,⟨Z1556,(R Z5172 u84 84),Z1556,Z1556⟩,⟨Z2443,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2443,Z2443⟩,⟨Z3524,Z6890,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),Z4559,(R Z7812 u44 44),(R u1 Z825 1)⟩,⟨Z1753,Z5287,Z1753,Z1753⟩,⟨Z2651,(R Z5986 u68 68),Z2651,Z2651⟩,⟨Z3715,Z7057,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4066 u93 93),Z7245,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z4989,Z1105,Z1105⟩,⟨(R u120 Z2073 120),(R (R Z5523 u93 93) u107 107),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3022 57),(R (R Z6716 u68 68) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4215,(R (R Z7450 u28 28) u80 80),(R u65 Z431 65)⟩,⟨Z1341,(R Z5100 u84 84),Z1341,Z1341⟩,⟨Z2322,Z5632,Z2322,Z2322⟩,⟨Z3357,(R Z6799 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4426 u38 38) u102 102),(R Z7682 u44 44),(R Z675 u30 30)⟩,⟨Z1588,Z5216,Z1588,Z1588⟩,⟨Z2485,(R (R Z5745 u38 38) u102 102),Z2485,Z2485⟩,⟨Z3572,Z6920,Z3572,Z3572⟩⟩,⟨⟨(R u26 Z873 26),(R Z4619 u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1788,(R (R Z5422 u93 93) u107 107),Z1788,Z1788⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6126,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3760,(R Z7077 u80 80),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R Z7085 u28 28),(R u1 Z7 1)⟩,⟨(R u26 Z882 26),Z4646,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1815 u107 107),(R Z5429 u93 93),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6182,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),Z4073,(R (R Z7253 u28 28) u44 44),(R Z269 u38 38)⟩,⟨Z1114,Z4994,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z5530 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z6723 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4221,(R (R Z7464 u44 44) u80 80),(R u26 (R u12 Z452 12) 26)⟩,⟨(R Z1364 u28 28),(R (R Z5105 u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z5645,Z2334,Z2334⟩,⟨Z3376,(R (R Z6808 u28 28) u68 68),Z3376,Z3376⟩⟩,⟨⟨Z684,(R Z4435 u107 107),(R Z7694 u28 28),Z684⟩,⟨(R Z1601 u93 93),(R (R (R Z5224 u38 38) u93 93) u102 102),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5760 u107 107),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3591,Z6926,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,(R Z7128 u28 28),(R u65 Z31 65)⟩,⟨Z935,(R Z4904 u84 84),Z935,Z935⟩,⟨(R u116 Z1852 116),Z5452,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 Z2856 120),(R Z6363 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4095,(R Z7293 u80 80),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5019,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z5551 u93 93) u107 107),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3107,(R Z6743 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z500 12),Z4324,Z7517,(R u12 Z500 12)⟩,⟨Z1386,(R (R Z5129 u84 84) u107 107),Z1386,Z1386⟩,⟨(R u126 Z2380 126),(R Z5673 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,(R (R Z6842 u28 28) u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),Z4506,(R Z7741 u28 28),(R u7 Z716 7)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5245,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2579,(R Z5796 u107 107),Z2579,Z2579⟩,⟨Z3633,(R Z6972 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R Z7178 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4935,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z5473 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z6494 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4132 u84 84),(R Z7353 u28 28),(R u7 Z337 7)⟩,⟨Z1203,Z5042,Z1203,Z1203⟩,⟨Z2188,(R Z5586 u93 93),Z2188,Z2188⟩,⟨(R Z3232 u64 64),(R (R Z6760 u44 44) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4362,(R Z7578 u28 28),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R Z1469 u30 30),(R Z5156 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2418,Z5701,Z2418,Z2418⟩,⟨Z3500,(R (R Z6874 u44 44) u68 68),Z3500,Z3500⟩⟩,⟨⟨Z772,(R (R Z4546 u38 38) u102 102),(R (R Z7765 u28 28) u44 44),Z772⟩,⟨(R u65 Z1703 65),(R (R Z5266 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),Z5856,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3665,(R Z7043 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3967,(R Z7205 u28 28),(R u12 Z159 12)⟩,⟨Z1077,(R Z4972 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5509 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6634,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4170 u84 84),(R Z7420 u80 80),(R u1 Z401 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5072 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5607 u38 38) u102 102),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3321,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z650 u93 93),(R Z4391 u93 93),(R Z7614 u44 44),(R Z650 u93 93)⟩,⟨Z1566,(R Z5181 u84 84),Z1566,Z1566⟩,⟨(R Z2453 u107 107),(R (R Z5726 u38 38) u102 102),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3546,Z6895,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),Z4583,(R Z7829 u44 44),(R u65 Z845 65)⟩,⟨Z1762,Z5297,Z1762,Z1762⟩,⟨Z2665,(R Z6006 u68 68),Z2665,Z2665⟩,⟨Z3722,Z7063,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R Z7091 u44 44),(R u1 Z18 1)⟩,⟨Z909,Z4654,Z909,Z909⟩,⟨Z1819,Z5433,Z1819,Z1819⟩,⟨(R (R u117 Z2771 117) u125 125),Z6199,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z290,(R (R Z4079 u38 38) u102 102),(R Z7261 u44 44),Z290⟩,⟨(R Z1125 u118 118),Z5001,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2115 121),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R Z6731 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,Z4227,(R Z7471 u80 80),Z473⟩,⟨Z1370,(R (R Z5110 u84 84) u93 93),Z1370,Z1370⟩,⟨(R Z2344 u125 125),(R (R (R Z5654 u38 38) u102 102) u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,(R (R Z6814 u44 44) u68 68),Z3384,Z3384⟩⟩,⟨⟨Z696,Z4443,Z7707,Z696⟩,⟨(R Z1605 u93 93),(R Z5228 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2515 57),Z5772,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,(R Z6933 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R (R Z7133 u28 28) u44 44),Z35⟩,⟨Z943,(R Z4911 u84 84),Z943,Z943⟩,⟨(R Z1866 u68 68),(R (R Z5456 u38 38) u102 102),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u117 Z2863 117),Z6382,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4100,(R Z7298 u80 80),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5023 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,(R (R Z5558 u93 93) u107 107),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6748 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4331,(R Z7524 u28 28),(R Z540 u76 76)⟩,⟨Z1390,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1390,Z1390⟩,⟨(R u126 Z2393 126),(R Z5679 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,(R (R Z6847 u28 28) u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4518 u38 38) u102 102) u107 107),(R Z7745 u28 28),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5249 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u58 58),(R Z5806 u107 107),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3644,(R Z6988 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R Z7189 u80 80),(R u65 Z71 65)⟩,⟨Z1024,(R Z4957 u107 107),Z1024,Z1024⟩,⟨(R u7 Z1993 7),(R Z5480 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),Z6514,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4142 u84 84),(R (R Z7358 u28 28) u44 44),(R u7 Z341 7)⟩,⟨Z1210,Z5056,Z1210,Z1210⟩,⟨Z2209,Z5590,Z2209,Z2209⟩,⟨Z3254,(R Z6767 u68 68),Z3254,Z3254⟩⟩,⟨⟨Z615,(R Z4374 u93 93),(R Z7589 u28 28),Z615⟩,⟨(R u126 Z1541 126),(R (R Z5160 u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2426,(R (R Z5710 u38 38) u102 102),Z2426,Z2426⟩,⟨Z3506,(R Z6882 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4550 u38 38) u102 102),(R Z7778 u44 44),(R u12 Z777 12)⟩,⟨Z1715,Z5275,Z1715,Z1715⟩,⟨(R u116 Z2643 116),(R Z5962 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3691,Z7048,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4052 u84 84),Z7220,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R Z4978 u93 93),Z1089,Z1089⟩,⟨Z2048,(R Z5513 u93 93),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6674 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4187 u84 84),(R Z7437 u80 80),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2299,(R Z5617 u107 107),Z2299,Z2299⟩,⟨Z3333,(R (R Z6788 u68 68) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z654,(R Z4399 u93 93),(R Z7633 u28 28),Z654⟩,⟨Z1576,(R Z5192 u84 84),Z1576,Z1576⟩,⟨Z2463,(R (R Z5732 u38 38) u102 102),Z2463,Z2463⟩,⟨Z3551,Z6900,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z853 65),(R Z4595 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,Z5305,Z1768,Z1768⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6030,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3739,(R Z7069 u80 80),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3822,(R Z7097 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4672,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5438,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2843,(R Z6294 u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z297 u102 102),Z4084,Z7269,(R Z297 u102 102)⟩,⟨Z1129,(R (R Z5005 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3069 u107 107),(R Z6735 u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4247,(R Z7491 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1375,(R Z5117 u84 84),Z1375,Z1375⟩,⟨Z2348,(R (R Z5658 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3390,(R Z6822 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R Z702 u80 80),Z4466,(R Z7723 u44 44),(R Z702 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5234 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z5778,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R Z6938 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,Z7145,(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z4915 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1897 u53 53),(R (R Z5462 u38 38) u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2869,(R Z6410 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z329 71),Z4115,(R (R Z7303 u44 44) u80 80),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5030,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,(R Z5565 u93 93),Z2173,Z2173⟩,⟨(R u62 Z3191 62),(R Z6752 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4336 u107 107),(R Z7530 u28 28),(R Z545 u107 107)⟩,⟨Z1427,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1427,Z1427⟩,⟨Z2403,Z5685,Z2403,Z2403⟩,⟨Z3470,(R Z6856 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4523 u38 38) u102 102),(R (R Z7750 u28 28) u44 44),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),Z5256,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2602 116),Z5823,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3651,(R (R Z6997 u28 28) u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3899,(R Z7193 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),Z4964,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2007 71),Z5487,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6546 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4154 u84 84) u107 107),(R Z7400 u80 80),(R u71 Z363 71)⟩,⟨(R u120 Z1223 120),(R Z5061 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2214 u44 44),Z5597,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6772 u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z625,(R (R (R Z4379 u38 38) u93 93) u102 102),(R (R Z7593 u28 28) u44 44),Z625⟩,⟨Z1553,(R Z5166 u84 84),Z1553,Z1553⟩,⟨Z2435,(R (R Z5716 u38 38) u102 102),Z2435,Z2435⟩,⟨Z3519,Z6887,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R Z4555 u107 107),Z7800,(R u1 Z814 1)⟩,⟨Z1736,(R Z5283 u107 107),Z1736,Z1736⟩,⟨(R u116 Z2647 116),(R Z5974 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3710,Z7054,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4062,Z7235,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R Z4982 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2055 u56 56),(R Z5519 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),(R Z6713 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4206,(R (R Z7446 u28 28) u80 80),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5095 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2319,Z5625,Z2319,Z2319⟩,⟨Z3351,(R Z6795 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z665,(R Z4418 u93 93),(R Z7649 u28 28),Z665⟩,⟨Z1584,(R (R Z5211 u38 38) u102 102),Z1584,Z1584⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z5738 u38 38) u102 102),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3568,(R Z6913 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z864,(R Z4614 u107 107),Z864,Z864⟩,⟨Z1779,(R Z5419 u93 93),Z1779,Z1779⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6114,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3756,(R Z7073 u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,Z7107,(R u65 Z27 65)⟩,⟨Z921,Z4690,Z921,Z921⟩,⟨Z1846,(R Z5445 u107 107),Z1846,Z1846⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6350,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4090,Z7275,(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R (R Z5011 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2143,(R Z5545 u93 93),Z2143,Z2143⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6739 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4315 u93 93),(R Z7502 u28 28),Z493⟩,⟨Z1379,(R Z5121 u84 84),Z1379,Z1379⟩,⟨(R u62 Z2360 62),Z5667,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3437,(R (R Z6835 u44 44) u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),Z4482,(R Z7736 u28 28),(R u7 Z707 7)⟩,⟨Z1637,Z5239,Z1637,Z1637⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5790 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3616,(R Z6945 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7154 u44 44),(R u1 Z43 1)⟩,⟨Z973,Z4925,Z973,Z973⟩,⟨(R Z1919 u102 102),Z5467,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6426,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4122 u84 84),(R Z7333 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z5036,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,(R Z5572 u93 93),Z2183,Z2183⟩,⟨(R u126 Z3209 126),(R Z6756 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4344,(R Z7557 u44 44),(R u12 Z557 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5148 u84 84) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2408,Z5691,Z2408,Z2408⟩,⟨Z3475,(R Z6864 u68 68),Z3475,Z3475⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4528 u38 38) u102 102),(R (R Z7759 u28 28) u44 44),(R u12 Z759 12)⟩,⟨(R u65 Z1695 65),(R (R Z5260 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z5838,Z2629,Z2629⟩,⟨Z3656,(R Z7038 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3927,(R Z7197 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1056 117),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2016 71),Z5494,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R Z6586 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4162 u84 84),(R Z7412 u80 80),Z387⟩,⟨Z1235,(R Z5066 u84 84),Z1235,Z1235⟩,⟨Z2285,(R (R Z5601 u38 38) u102 102),Z2285,Z2285⟩,⟨(R Z3263 u125 125),(R Z6776 u68 68),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z638,(R Z4384 u93 93),Z7605,Z638⟩,⟨Z1557,(R Z5173 u84 84),Z1557,Z1557⟩,⟨(R Z2448 u107 107),(R (R (R Z5720 u38 38) u102 102) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3528,(R Z6891 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z827 1),Z4560,(R Z7814 u44 44),(R u1 Z827 1)⟩,⟨Z1758,Z5291,Z1758,Z1758⟩,⟨Z2655,(R (R Z5990 u28 28) u68 68),Z2655,Z2655⟩,⟨Z3716,(R Z7058 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z247,(R Z4067 u93 93),(R Z7248 u28 28),Z247⟩,⟨Z1107,Z4990,Z1107,Z1107⟩,⟨(R u120 Z2075 120),(R Z5524 u93 93),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3029 57),(R Z6717 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4216,(R (R Z7452 u28 28) u80 80),Z436⟩,⟨Z1355,(R Z5101 u84 84),Z1355,Z1355⟩,⟨Z2323,Z5636,Z2323,Z2323⟩,⟨Z3359,(R Z6801 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4427 u38 38) u102 102),(R Z7688 u28 28),(R Z676 u30 30)⟩,⟨Z1589,Z5217,Z1589,Z1589⟩,⟨Z2491,(R (R Z5746 u38 38) u102 102),Z2491,Z2491⟩,⟨Z3574,(R Z6922 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u26 Z875 26),Z4623,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1790,(R Z5423 u93 93),Z1790,Z1790⟩,⟨(R u117 Z2757 117),(R Z6130 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3762,(R (R Z7078 u44 44) u80 80),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7088,(R u1 Z15 1)⟩,⟨(R u26 Z884 26),Z4647,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1816 u107 107),(R Z5430 u93 93),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6183,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z270 u38 38),Z4074,(R Z7254 u28 28),(R Z270 u38 38)⟩,⟨Z1116,Z4995,Z1116,Z1116⟩,⟨(R u57 Z2089 57),(R Z5531 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6724 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4223,(R Z7465 u80 80),(R u12 Z453 12)⟩,⟨(R Z1365 u28 28),(R (R (R Z5106 u84 84) u93 93) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,Z5646,Z2336,Z2336⟩,⟨Z3378,(R Z6810 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z686,Z4438,(R Z7696 u28 28),Z686⟩,⟨(R Z1602 u93 93),(R Z5225 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5762,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3593,Z6927,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7129 u28 28),(R u65 Z32 65)⟩,⟨Z938,(R Z4908 u84 84),Z938,Z938⟩,⟨Z1855,Z5453,Z1855,Z1855⟩,⟨(R u120 Z2859 120),Z6366,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4096,(R Z7294 u80 80),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5020,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5552 u93 93) u107 107),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u116 Z3117 116),(R (R Z6744 u44 44) u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4326 u38 38) u102 102),(R Z7518 u44 44),(R u12 Z503 12)⟩,⟨Z1387,(R Z5131 u84 84),Z1387,Z1387⟩,⟨(R u126 Z2384 126),(R Z5674 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3447,(R (R Z6843 u28 28) u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),Z4510,(R Z7742 u28 28),(R u7 Z719 7)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5246,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z5800 u107 107),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3635,Z6976,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7179,(R u65 Z68 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4952 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R Z5474 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6502,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4135 u84 84) u93 93),(R Z7354 u28 28),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),Z5046,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2200,(R (R Z5587 u38 38) u102 102),Z2200,Z2200⟩,⟨(R Z3233 u64 64),(R Z6761 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,Z4366,Z7581,Z599⟩,⟨(R Z1470 u30 30),(R (R Z5157 u84 84) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2420,Z5707,Z2420,Z2420⟩,⟨Z3501,(R Z6875 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z773,(R (R Z4547 u38 38) u102 102),Z7771,Z773⟩,⟨(R u65 Z1704 65),(R (R Z5267 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u52 52),Z5868,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3670,Z7044,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3971,(R Z7211 u44 44),(R u12 Z161 12)⟩,⟨Z1079,(R Z4973 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z6638 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4182 u84 84),(R (R Z7424 u28 28) u80 80),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R (R Z5088 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5608 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3325,(R (R Z6785 u68 68) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z651 u93 93),(R Z4392 u93 93),Z7615,(R Z651 u93 93)⟩,⟨Z1568,(R Z5182 u84 84),Z1568,Z1568⟩,⟨Z2454,(R (R Z5727 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3547,Z6896,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z847 65),(R Z4590 u107 107),(R Z7843 u44 44),(R u65 Z847 65)⟩,⟨(R Z1763 u102 102),Z5298,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6010 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3733,(R Z7064 u44 44),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,Z7092,(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4667,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,(R Z5434 u107 107),Z1822,Z1822⟩,⟨(R u62 Z2790 62),Z6202,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z294,(R (R Z4080 u38 38) u102 102),Z7265,Z294⟩,⟨(R Z1126 u118 118),(R (R Z5002 u38 38) u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2117 121),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),(R Z6732 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z484,Z4228,(R (R Z7479 u44 44) u80 80),Z484⟩,⟨Z1372,(R (R Z5113 u84 84) u93 93),Z1372,Z1372⟩,⟨(R Z2345 u125 125),(R (R Z5655 u38 38) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,(R Z6818 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R Z699 u80 80),Z4446,(R Z7708 u44 44),(R Z699 u80 80)⟩,⟨Z1606,(R Z5229 u93 93),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z5773,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3608,(R Z6934 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7134 u28 28),(R u1 Z36 1)⟩,⟨Z954,(R (R Z4912 u84 84) u107 107),Z954,Z954⟩,⟨Z1871,(R (R Z5457 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u117 Z2865 117),(R Z6386 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4102,(R Z7299 u80 80),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5027 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2167,(R Z5559 u93 93),Z2167,Z2167⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6749 u68 68) u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4332,(R Z7526 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1391,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1391,Z1391⟩,⟨(R Z2396 u102 102),Z5680,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3456,(R Z6849 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4519 u38 38) u102 102) u107 107),(R Z7747 u28 28),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5250,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z5816 u107 107),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3645,(R Z6992 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z7190 u80 80),Z88⟩,⟨Z1025,Z4958,Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z5481,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z6518 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7359 u28 28),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),(R Z5058 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2210 u44 44),Z5591,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3255,(R (R Z6769 u28 28) u68 68),Z3255,Z3255⟩⟩,⟨⟨Z620,(R Z4375 u93 93),(R Z7590 u28 28),Z620⟩,⟨(R u126 Z1542 126),(R (R Z5163 u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,(R (R Z5711 u38 38) u102 102),Z2429,Z2429⟩,⟨Z3509,Z6884,Z3509,Z3509⟩⟩,⟨⟨Z778,(R (R Z4551 u38 38) u102 102),(R Z7787 u44 44),Z778⟩,⟨Z1726,Z5276,Z1726,Z1726⟩,⟨(R u116 Z2644 116),(R Z5963 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3696,(R Z7049 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4054,(R Z7223 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,Z4979,Z1092,Z1092⟩,⟨(R Z2052 u38 38),(R Z5514 u93 93),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6678,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4196,(R (R Z7440 u44 44) u80 80),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5092 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z5619 u107 107),Z2310,Z2310⟩,⟨Z3337,(R (R (R Z6789 u44 44) u68 68) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4402 u93 93),(R Z7639 u44 44),Z657⟩,⟨Z1577,(R Z5208 u93 93),Z1577,Z1577⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5733 u38 38) u102 102),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3563,Z6901,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R Z4596 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z5306,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6062 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3741,(R Z7070 u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7102,(R u65 Z23 65)⟩,⟨(R Z915 u90 90),Z4674,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5441,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z6310 u28 28) u80 80),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4086 u107 107),Z7271,(R Z298 u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z5006 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u107 107),(R (R (R Z5541 u38 38) u93 93) u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,(R Z6736 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4250,Z7494,(R (R Z490 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5118 u84 84) u107 107),Z1376,Z1376⟩,⟨(R u62 Z2351 62),(R (R Z5661 u38 38) u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,(R (R Z6829 u28 28) u68 68),Z3425,Z3425⟩⟩,⟨⟨Z703,Z4467,(R Z7727 u44 44),Z703⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5235,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5782,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,(R Z6939 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7147,(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z4916 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1909 117),(R (R Z5463 u38 38) u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6411 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4118,(R Z7310 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5031,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2175,(R Z5566 u93 93),Z2175,Z2175⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6753 u68 68),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4338,(R Z7535 u44 44),(R u12 Z547 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5143 u38 38) u84 84) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2404,Z5686,Z2404,Z2404⟩,⟨Z3471,(R Z6858 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4524 u38 38) u102 102),(R Z7751 u28 28),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5257,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u118 118),Z5826,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3652,(R Z6998 u28 28),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3903 u84 84),(R Z7194 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1047 u53 53),Z4965,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2010 71),Z5488,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),(R Z6550 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4155 u84 84) u107 107),(R (R Z7401 u28 28) u80 80),(R u71 Z364 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2279,(R (R Z5598 u38 38) u102 102),Z2279,Z2279⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6773 u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z626,(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7594 u28 28),Z626⟩,⟨Z1554,(R Z5170 u84 84),Z1554,Z1554⟩,⟨Z2437,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2437,Z2437⟩,⟨Z3521,Z6888,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R Z4556 u107 107),(R Z7808 u44 44),(R u1 Z817 1)⟩,⟨Z1746,(R Z5284 u107 107),Z1746,Z1746⟩,⟨(R u116 Z2648 116),(R Z5978 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3712,Z7055,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4063,(R Z7238 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z4985,Z1103,Z1103⟩,⟨(R u120 Z2062 120),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3020 57),(R Z6714 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4212 u38 38) u102 102),(R (R Z7448 u28 28) u80 80),(R u65 Z428 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5096 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2320,Z5626,Z2320,Z2320⟩,⟨Z3352,(R (R Z6796 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨Z667,(R Z4419 u93 93),(R Z7656 u44 44),Z667⟩,⟨Z1585,Z5212,Z1585,Z1585⟩,⟨Z2481,(R (R Z5741 u38 38) u102 102),Z2481,Z2481⟩,⟨Z3569,Z6918,Z3569,Z3569⟩⟩,⟨⟨(R u26 Z866 26),(R Z4615 u107 107),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1782,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1782,Z1782⟩,⟨(R u116 Z2706 116),Z6118,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3758,(R Z7074 u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7108 u28 28),(R u65 Z28 65)⟩,⟨Z924,Z4702,Z924,Z924⟩,⟨(R u116 Z1847 116),Z5446,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6354,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4091,(R Z7283 u44 44),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5013,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R Z5546 u93 93),Z2145,Z2145⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6740 u68 68),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4316 u93 93),(R Z7508 u44 44),(R u12 Z496 12)⟩,⟨Z1381,(R Z5126 u84 84),Z1381,Z1381⟩,⟨(R u62 Z2364 62),Z5670,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3441,(R (R Z6839 u28 28) u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),Z4486,(R (R Z7737 u28 28) u44 44),(R u7 Z710 7)⟩,⟨Z1643,Z5240,Z1643,Z1643⟩,⟨Z2560,(R Z5791 u107 107),Z2560,Z2560⟩,⟨Z3618,(R Z6949 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7163 u44 44),(R u1 Z44 1)⟩,⟨Z976,(R (R Z4926 u38 38) u102 102),Z976,Z976⟩,⟨Z1977,Z5468,Z1977,Z1977⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6430,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z334,(R Z4123 u84 84),Z7336,Z334⟩,⟨Z1182,Z5037,Z1182,Z1182⟩,⟨Z2185,(R Z5576 u93 93),Z2185,Z2185⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6757 u68 68),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4346,(R Z7561 u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5149 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2409,Z5692,Z2409,Z2409⟩,⟨Z3491,(R (R Z6865 u44 44) u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4532 u38 38) u102 102),(R Z7760 u28 28),(R u12 Z765 12)⟩,⟨(R u65 Z1698 65),(R (R Z5261 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z5842,Z2632,Z2632⟩,⟨Z3658,Z7039,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z3939 u107 107),(R (R Z7198 u44 44) u80 80),(R u12 Z155 12)⟩,⟨(R u117 Z1062 117),(R Z4969 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2018 71),Z5498,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6602,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4163 u84 84),(R (R Z7413 u28 28) u80 80),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5067 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2289 u107 107),(R (R Z5602 u38 38) u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3317,(R (R Z6779 u68 68) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4386 u93 93) u107 107),Z7607,(R Z646 u93 93)⟩,⟨Z1560,(R Z5176 u84 84),Z1560,Z1560⟩,⟨(R Z2449 u107 107),(R (R (R Z5723 u38 38) u102 102) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3530,Z6892,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z828 1),Z4564,(R Z7823 u44 44),(R u1 Z828 1)⟩,⟨(R Z1759 u102 102),Z5292,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2656,(R Z5994 u68 68),Z2656,Z2656⟩,⟨Z3718,Z7059,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z261,(R Z4068 u93 93),(R Z7249 u28 28),Z261⟩,⟨Z1108,(R (R Z4991 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u120 Z2076 120),(R Z5525 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3030 57),(R Z6719 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R Z4218 u107 107),(R (R Z7457 u44 44) u80 80),Z440⟩,⟨Z1358,(R (R Z5102 u84 84) u93 93),Z1358,Z1358⟩,⟨Z2325,Z5637,Z2325,Z2325⟩,⟨Z3372,(R (R Z6802 u44 44) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z677 u30 30),Z4430,(R Z7689 u28 28),(R Z677 u30 30)⟩,⟨Z1597,Z5221,Z1597,Z1597⟩,⟨(R Z2501 u128 128),(R (R Z5752 u38 38) u102 102),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3575,Z6923,Z3575,Z3575⟩⟩,⟨⟨Z877,Z4624,Z877,Z877⟩,⟨Z1791,(R Z5424 u93 93),Z1791,Z1791⟩,⟨(R u117 Z2758 117),(R Z6154 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3763,(R Z7079 u80 80),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z7089,(R u1 Z16 1)⟩,⟨Z887,Z4648,Z887,Z887⟩,⟨(R Z1817 u107 107),Z5431,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6194 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z285,Z4076,(R Z7256 u28 28),Z285⟩,⟨Z1119,Z4996,Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),(R Z6726 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4224,(R Z7469 u80 80),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1368,(R (R Z5107 u84 84) u93 93),Z1368,Z1368⟩,⟨Z2339,Z5652,Z2339,Z2339⟩,⟨Z3380,(R Z6811 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z687,Z4439,(R Z7701 u44 44),Z687⟩,⟨(R Z1603 u93 93),(R (R Z5226 u93 93) u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2507,Z5766,Z2507,Z2507⟩,⟨Z3594,(R Z6928 u44 44),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R Z7130 u28 28),(R u65 Z33 65)⟩,⟨Z940,(R Z4909 u84 84),Z940,Z940⟩,⟨(R u116 Z1856 116),(R (R Z5454 u38 38) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 Z2860 120),Z6370,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4097,(R Z7295 u80 80),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5021 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u58 58),(R (R Z5553 u93 93) u107 107),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3120 u128 128),(R Z6745 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z519,(R (R Z4328 u38 38) u102 102),(R Z7522 u28 28),Z519⟩,⟨Z1388,(R Z5132 u84 84),Z1388,Z1388⟩,⟨(R u126 Z2386 126),(R Z5675 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,(R (R (R Z6844 u28 28) u44 44) u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4515 u38 38) u102 102),(R Z7743 u28 28),(R u7 Z720 7)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5247 u38 38) u102 102),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z5801 u107 107),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3641,(R Z6978 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7184 u44 44),(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4953,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z5475 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),Z6506,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4138 u84 84),(R Z7355 u28 28),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),Z5049,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2204,Z5588,Z2204,Z2204⟩,⟨(R Z3234 u64 64),(R (R Z6764 u68 68) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z605,(R Z4370 u93 93),(R Z7584 u44 44),Z605⟩,⟨(R Z1471 u30 30),(R (R Z5158 u84 84) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2423,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2423,Z2423⟩,⟨Z3503,(R (R Z6878 u44 44) u68 68),Z3503,Z3503⟩⟩,⟨⟨Z774,(R (R Z4548 u38 38) u102 102),(R Z7772 u44 44),Z774⟩,⟨Z1706,Z5271,Z1706,Z1706⟩,⟨(R u116 Z2640 116),(R Z5958 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3689,Z7045,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z164,(R Z4050 u84 84),(R Z7217 u28 28),Z164⟩,⟨Z1082,(R Z4974 u93 93),Z1082,Z1082⟩,⟨Z2030,(R Z5511 u93 93),Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z6642,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4183 u84 84),(R Z7427 u80 80),(R u1 Z404 1)⟩,⟨(R u57 Z1253 57),(R Z5089 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2294 u76 76),Z5612,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3326,(R (R Z6786 u68 68) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z652,(R Z4393 u93 93),(R Z7623 u44 44),Z652⟩,⟨Z1569,(R Z5185 u84 84),Z1569,Z1569⟩,⟨Z2456,(R (R Z5730 u38 38) u102 102),Z2456,Z2456⟩,⟨Z3548,(R Z6897 u44 44),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z849 65),(R Z4592 u107 107),(R Z7845 u44 44),(R u65 Z849 65)⟩,⟨(R Z1764 u102 102),Z5301,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2694 116),(R (R Z6014 u44 44) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3735,Z7065,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7094,(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4670,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,Z5436,Z1825,Z1825⟩,⟨Z2825,(R Z6218 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R Z295 u102 102),Z4082,Z7267,(R Z295 u102 102)⟩,⟨(R Z1127 u118 118),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2119 121),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),(R (R Z6733 u68 68) u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4230,(R (R Z7483 u44 44) u80 80),(R (R Z487 u76 76) u90 90)⟩,⟨Z1373,(R (R Z5114 u84 84) u93 93),Z1373,Z1373⟩,⟨(R Z2346 u125 125),(R (R Z5656 u38 38) u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,(R (R Z6819 u28 28) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R Z700 u80 80),Z4450,Z7713,(R Z700 u80 80)⟩,⟨Z1614,(R Z5230 u93 93),Z1614,Z1614⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5774,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3609,(R (R Z6936 u28 28) u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7141 u44 44),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z4913 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1893 u38 38),(R (R Z5458 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u117 Z2866 117),Z6390,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4104,(R Z7300 u80 80),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5028 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2169,(R Z5560 u93 93),Z2169,Z2169⟩,⟨(R u62 Z3181 62),(R Z6750 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4334 u107 107),(R (R Z7527 u28 28) u44 44),(R (R Z543 u76 76) u107 107)⟩,⟨Z1392,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1392,Z1392⟩,⟨Z2401,Z5681,Z2401,Z2401⟩,⟨Z3458,(R Z6851 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4520 u38 38) u102 102) u107 107),(R Z7748 u28 28),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5251,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2589 116),Z5817,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3647,(R Z6993 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R Z7191 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,Z4959,Z1028,Z1028⟩,⟨(R u7 Z1996 7),Z5482,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6522,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4150 u84 84),(R Z7379 u44 44),(R u7 Z343 7)⟩,⟨(R u120 Z1217 120),(R (R Z5059 u84 84) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2212 u44 44),Z5592,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3256,(R Z6770 u68 68),Z3256,Z3256⟩⟩,⟨⟨Z621,(R (R (R Z4377 u38 38) u93 93) u102 102),(R Z7591 u28 28),Z621⟩,⟨(R u126 Z1546 126),(R (R Z5164 u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2430,(R (R Z5712 u38 38) u102 102),Z2430,Z2430⟩,⟨Z3510,Z6885,Z3510,Z3510⟩⟩,⟨⟨Z782,(R (R Z4552 u38 38) u102 102),(R Z7791 u44 44),Z782⟩,⟨(R Z1734 u38 38),(R Z5277 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2645 116),(R Z5966 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3707,Z7050,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4055,Z7224,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R (R Z4980 u38 38) u102 102),Z1095,Z1095⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5515 u93 93),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6690 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4199 u93 93),(R (R Z7444 u28 28) u80 80),(R u65 Z422 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5093 u84 84) u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2316,(R Z5620 u107 107),Z2316,Z2316⟩,⟨Z3339,(R (R Z6790 u68 68) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z659,(R Z4414 u93 93),(R Z7643 u28 28),Z659⟩,⟨Z1578,Z5209,Z1578,Z1578⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5736 u38 38) u102 102),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3564,(R Z6902 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R Z4599 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,Z5312,Z1771,Z1771⟩,⟨(R u116 Z2700 116),Z6102,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3750,(R Z7071 u80 80),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R Z7103 u44 44),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4686,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5442,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2850 u56 56),(R Z6322 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4087 u107 107),Z7273,(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R Z5007 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R (R Z5542 u93 93) u107 107),Z2136,Z2136⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6737 u68 68),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4251,(R Z7497 u44 44),(R Z491 u90 90)⟩,⟨Z1377,(R Z5119 u84 84),Z1377,Z1377⟩,⟨(R u62 Z2354 62),(R (R Z5662 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3433,(R Z6832 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R Z704 u80 80),Z4474,(R Z7733 u28 28),(R Z704 u80 80)⟩,⟨Z1633,(R (R Z5236 u38 38) u102 102),Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z5788,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z6941 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7148 u44 44),(R u1 Z41 1)⟩,⟨Z969,(R Z4919 u84 84),Z969,Z969⟩,⟨(R u117 Z1911 117),(R Z5464 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6418,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4119,Z7320,(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5034,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,(R Z5570 u93 93),Z2177,Z2177⟩,⟨(R u126 Z3205 126),(R (R Z6754 u28 28) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4340,(R Z7548 u44 44),(R u12 Z548 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5146 u38 38) u84 84) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2406,Z5687,Z2406,Z2406⟩,⟨Z3472,(R (R Z6859 u44 44) u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4526 u38 38) u102 102),(R Z7753 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R (R Z5258 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z5827,Z2613,Z2613⟩,⟨Z3653,(R Z7018 u44 44),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,(R Z7195 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4966 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2012 71),Z5489,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R (R Z6554 u28 28) u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4156 u84 84) u107 107),(R Z7404 u80 80),(R u71 Z370 71)⟩,⟨(R u120 Z1228 120),(R (R Z5064 u84 84) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2280,(R (R (R Z5599 u38 38) u102 102) u107 107),Z2280,Z2280⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6774 u68 68),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z629,(R Z4382 u93 93),(R Z7596 u28 28),Z629⟩,⟨Z1555,(R Z5171 u84 84),Z1555,Z1555⟩,⟨Z2441,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2441,Z2441⟩,⟨Z3522,Z6889,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),Z4558,Z7809,(R u1 Z823 1)⟩,⟨Z1752,Z5286,Z1752,Z1752⟩,⟨(R u116 Z2649 116),(R Z5982 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3713,Z7056,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4064,(R Z7244 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,Z4986,Z1104,Z1104⟩,⟨(R u120 Z2064 120),(R Z5522 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3021 57),(R Z6715 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4214,(R (R (R Z7449 u28 28) u44 44) u80 80),(R u65 Z430 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5097 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2321,Z5631,Z2321,Z2321⟩,⟨Z3353,(R Z6798 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R Z673 u30 30),Z4422,(R Z7669 u44 44),(R Z673 u30 30)⟩,⟨Z1586,(R Z5213 u107 107),Z1586,Z1586⟩,⟨Z2482,(R (R Z5742 u38 38) u102 102),Z2482,Z2482⟩,⟨Z3570,Z6919,Z3570,Z3570⟩⟩,⟨⟨(R u26 Z869 26),(R Z4618 u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1787,(R Z5421 u93 93),Z1787,Z1787⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6122,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3759,(R Z7075 u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7118 u28 28),(R u65 Z29 65)⟩,⟨Z926,Z4706,Z926,Z926⟩,⟨Z1849,Z5448,Z1849,Z1849⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6358,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4092,(R Z7287 u44 44),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z5015,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2154,(R Z5549 u93 93),Z2154,Z2154⟩,⟨(R u116 Z3105 116),(R Z6741 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z497 12),Z4318,(R Z7512 u28 28),(R u12 Z497 12)⟩,⟨Z1384,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1384,Z1384⟩,⟨(R u62 Z2367 62),Z5671,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3443,(R (R Z6840 u28 28) u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),Z4490,(R Z7738 u28 28),(R u7 Z713 7)⟩,⟨(R Z1654 u128 128),Z5241,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2566,(R Z5794 u107 107),Z2566,Z2566⟩,⟨Z3619,(R Z6955 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R Z7167 u44 44),(R u1 Z45 1)⟩,⟨Z982,Z4927,Z982,Z982⟩,⟨(R u7 Z1981 7),Z5471,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),(R Z6434 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4124 u84 84),Z7337,(R u7 Z335 7)⟩,⟨Z1187,Z5040,Z1187,Z1187⟩,⟨Z2186,(R Z5579 u93 93),Z2186,Z2186⟩,⟨Z3211,(R Z6758 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4348,(R Z7568 u28 28),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5151 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2412,Z5696,Z2412,Z2412⟩,⟨Z3495,(R Z6866 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4534 u38 38) u102 102),(R Z7762 u28 28),(R u12 Z770 12)⟩,⟨(R u65 Z1700 65),(R (R Z5262 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,Z5846,Z2633,Z2633⟩,⟨Z3661,Z7041,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3942,(R Z7199 u80 80),(R u12 Z156 12)⟩,⟨(R Z1070 u93 93),(R (R Z4970 u93 93) u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),Z5502,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6610,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4166 u84 84),(R Z7416 u80 80),(R u1 Z396 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5068 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5603 u38 38) u102 102),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3318,(R (R Z6780 u68 68) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z647,(R (R Z4387 u93 93) u107 107),(R Z7608 u44 44),Z647⟩,⟨Z1562,(R Z5177 u84 84),Z1562,Z1562⟩,⟨(R Z2450 u107 107),(R (R (R Z5724 u38 38) u102 102) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3531,Z6893,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),Z4570,Z7824,(R u65 Z840 65)⟩,⟨(R Z1760 u102 102),Z5293,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2658,(R Z5998 u68 68),Z2658,Z2658⟩,⟨Z3719,Z7060,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z264,Z4070,(R Z7250 u28 28),Z264⟩,⟨Z1110,Z4992,Z1110,Z1110⟩,⟨(R Z2078 u102 102),(R Z5526 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3031 57),(R Z6720 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4219 u107 107),(R Z7461 u80 80),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1361,(R (R Z5103 u84 84) u93 93),Z1361,Z1361⟩,⟨Z2326,Z5638,Z2326,Z2326⟩,⟨Z3373,(R Z6803 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z678 u30 30),Z4431,(R Z7690 u28 28),(R Z678 u30 30)⟩,⟨Z1598,(R Z5222 u93 93),Z1598,Z1598⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5753 u107 107),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3579,Z6924,Z3579,Z3579⟩⟩,⟨⟨(R u26 Z878 26),Z4630,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1813 u107 107),(R Z5425 u93 93),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2761 117),(R Z6174 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3764,Z7082,Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36196 ok36196)
