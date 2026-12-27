import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34332 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144019866924613643) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 8486457131592242069548) (lf 1335331) (lf 1335331)) (node (lf 7047012421) (lf 1144034160576036954) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 855785094202769428) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 11543085080) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 9150566944242804670516) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 666607518621007880) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 855785094605422618) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 125351037239320) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 17046683744) (lf 12953460909) (lf 12953460909)) (node (lf 14564253847) (lf 891787499989942280) (lf 14564253847) (lf 14564253847)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 9150503880653881835548) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117023) (lf 9371981922920320254016) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018385) (lf 8191120057635816423436) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260783) (lf 999913478834339920) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1597575) (lf 1035944469373550603) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 9150620983040286703660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047094281) (lf 1117018059967332448) (lf 7047094281) (lf 7047094281)) (node (lf 1957999) (lf 7674755343157132083220) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 1053941275965161496) (lf 385041) (lf 385041)) (node (lf 26391299309604) (lf 9372026952319524274228) (lf 26391299309604) (lf 26391299309604)) (node (lf 7583965261) (lf 6125039683181291503624) (lf 7583965261) (lf 7583965261)) (node (lf 8121147495) (lf 7305658338692754096160) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626131) (lf 1144050653250650136) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 9150449853951027707962) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 6124985642184786214924) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 891803992664358950) (lf 3326231) (lf 3326231))) (node (node (lf 10805813397) (lf 1053928081825988636) (lf 10805813397) (lf 10805813397)) (node (lf 106115691389089) (lf 1026932871938179148) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 7969876222341210996748) (lf 15369789603) (lf 15369789603)) (node (lf 119855827861528) (lf 7969930293024530235454) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 9463472261) (lf 126452897726560) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 8412553066105004310580) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173398221003) (lf 9371999957110039068772) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 140203907735783) (lf 882806692101259286) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695903) (lf 1116994970222805016) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 131954281152576) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 8781397851398063046664) (lf 14295916691) (lf 14295916691)) (node (lf 136905708208312) (lf 101165808025632) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10671546515) (lf 8486313007608072929308) (lf 10671546515) (lf 10671546515)) (node (lf 99517749035156) (lf 9150666026733141884986) (lf 99517749035156) (lf 99517749035156)) (node (lf 51683154018330) (lf 6125012663782550487052) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309863) (lf 936842187961401386) (lf 3309863) (lf 3309863))) (node (node (lf 10805829783) (lf 9150666010240467468316) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 9372026965513663807564) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 7305586274501646270484) (lf 125909249589412) (lf 125909249589412)) (node (lf 11543085067) (lf 972885278631592004) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1122439) (lf 1144046255204073483) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 8855355988668131672116) (lf 11879620745) (lf 11879620745)) (node (lf 112713566560397) (lf 5682227753418909384712) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762097385646) (lf 972859989864153110) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456909) (lf 1117004865827602456) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 7305766411889671651336) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203706269886) (lf 7969903254934091546656) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 85231410240267290920763402) (lf 139648446742556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 8634058116775067467840) (lf 102816351084699) (lf 102816351084699)) (node (lf 1745101) (lf 7453205258689818394636) (lf 1745101) (lf 1745101)) (node (lf 3227975) (lf 936853188446388286) (lf 3227975) (lf 3227975))) (node (node (lf 53328528777241) (lf 126455380754476) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 9150611997831264501844) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 7305631310497920057364) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15301640199)))) (node (node (node (node (lf 155659) (lf 112156629106699) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 981879283209945132) (lf 11208532131) (lf 11208532131)) (node (lf 5436399625) (lf 9150612001129799385178) (lf 5436399625) (lf 5436399625)) (node (lf 60480320782378) (lf 7674701299961603538964) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 95118293082253) (lf 981879282806915096) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167055019) (lf 1116991671688233012) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 7231799291609604079624) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7305793443383040573466) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 136347495694360) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 136354743648356) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577716423) (lf 909801898499457032) (lf 16577716423) (lf 16577716423)) (node (lf 3260687) (lf 7010528451209908797478) (lf 3260687) (lf 3260687))) (node (node (lf 144131132739452940) (lf 8634031075386093895708) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 1144019871287689390) (lf 9150666030031676768320) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332622901328) (lf 7969786150348663422988) (lf 53332622901328) (lf 53332622901328)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619)))) (node (node (node (lf 873787397950718084) (lf 1080980466318344203) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056227) (lf 105565196386356) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 1117019159478976608) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574767) (lf 8781587009179482718228) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385055) (lf 12482723864) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 12483035194) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 7231844327605877866504) (lf 62128917192721) (lf 62128917192721)) (node (lf 2040055) (lf 7305676353091263610912) (lf 2040055) (lf 2040055))) (node (node (lf 117110136283269) (lf 7822194192156302082076) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 8634058113476532584506) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865689) (lf 7010429357724455305228) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 7969786166841337839658) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 8486529180390187106332) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 1144026463994642508) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772442819) (lf 891789699013197836) (lf 15772442819) (lf 15772442819)) (node (lf 125353386082328) (lf 972881980096708670) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 10000375941) (lf 136348502524000) (lf 10000375941) (lf 10000375941)) (node (lf 1324083581831888902) (lf 7822284277342989189172) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 44535388921925) (lf 8855491124144743727206) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735727) (lf 855766399552307222) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140957193) (lf 105559559241752) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 119860458373196) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 7674611221371986198536) (lf 14698569923) (lf 14698569923)) (node (lf 69826975227999) (lf 7969849211738563002400) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 48929945346069) (lf 9371756723147742019612) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622837) (lf 8412634137495366893632) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 7231817308207136849932) (lf 14967070875) (lf 14967070875)) (node (lf 3244331) (lf 7231979457584931782704) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 7822230229749414133804) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 8855419056655101018196) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 675621314945531924) (lf 61029942616135) (lf 61029942616135)) (node (lf 864790088797028363) (lf 7969930297422576746566) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 1122313) (lf 864776894657298456) (lf 1122313) (lf 1122313)) (node (lf 101166882275492) (lf 954862083492184116) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027432077) (lf 7453115184498247565320) (lf 14027432077) (lf 14027432077)) (node (lf 62129856716849) (lf 828750302701420570) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940553) (lf 1035944469373550616) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605713) (lf 14630518874) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368581) (lf 8781505937789120135176) (lf 14564368581) (lf 14564368581)) (node (lf 3227907) (lf 936836690403262496) (lf 3227907) (lf 3227907))) (node (node (lf 102815008792731) (lf 864776896805077020) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816283967642) (lf 1026926274868412480) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 720652913172807692) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 1071961177267748926) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293657) (lf 139649520484396) (lf 53330676293657) (lf 53330676293657)) (node (lf 954875284410613892) (lf 9150621005030519259220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 8191075026037589147668) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 16643981323)))) (node (node (node (node (lf 548899) (lf 1117004866834595916) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 9371927868729675431980) (lf 11476983971) (lf 11476983971)) (node (lf 5973352517) (lf 8855491117547673960538) (lf 5973352517) (lf 5973352517)) (node (lf 131407411962027) (lf 7453367392674450538516) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 1116987273641295896) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053944579064430763) (lf 8855464075059188760628) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040714443) (lf 8191029983444245594120) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 7453376403172240179226) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 1080989262411497496) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686353) (lf 136354877866086) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568621060294) (lf 8191327221019652587528) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3195157) (lf 936849888703545382) (lf 3195157) (lf 3195157))) (node (node (lf 17594132365324) (lf 981870487116922908) (lf 17594132365324) (lf 17594132365324)) (node (lf 1144019321196232862) (lf 8634031101774372962380) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332220182560) (lf 936849886958714892) (lf 53332220182560) (lf 53332220182560)) (node (lf 9060483083) (lf 882809987549134910) (lf 9060483083) (lf 9060483083)))) (node (node (node (lf 2483101701) (lf 119853210615819) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 12080382004) (lf 12148121765) (lf 12148121765)) (node (lf 113813212455107) (lf 1144042956669141088) (lf 113813212455107) (lf 113813212455107)) (node (lf 110620845065368920025317422) (lf 6493974572352735019030) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 14630469656) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 136351925076026) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791199888) (lf 8191075019440519381000) (lf 114912791199888) (lf 114912791199888)) (node (lf 2039929) (lf 7305703374689027883040) (lf 2039929) (lf 2039929))) (node (node (lf 954862087049461892) (lf 8633850931400998748188) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557064724) (lf 8486529196882861523002) (lf 3557064724) (lf 3557064724)) (node (lf 8120901657) (lf 7674512144379207122956) (lf 8120901657) (lf 8120901657)) (node (lf 3244321) (lf 101166479114282) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 9371972895929856196636) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9150611993433217990732) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 8191264172823892541452) (lf 57731139018789) (lf 57731139018789)) (node (lf 136348502523928) (lf 7674737355146901635140) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 13221666949) (lf 1053967664244621323) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 8633941016587685855284) (lf 15503581351) (lf 15503581351)) (node (lf 43985633099844) (lf 9372026979807314968678) (lf 43985633099844) (lf 43985633099844)) (node (lf 140203773485263) (lf 882787997316579350) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2214731785) (lf 1080969471201902616) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 128656551526476) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 792708308187611144) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826907979838) (lf 7674728328156437577760) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 18143619751945) (lf 116558702215196) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 8043735284817523802176) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 7969687071156861091852) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244337) (lf 7969876242132420296752) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 8633886968994110799916) (lf 14966841503) (lf 14966841503)) (node (lf 5704884293) (lf 1035944469373648980) (lf 5704884293) (lf 5704884293)) (node (lf 131407143526599) (lf 7305604288900155785236) (lf 131407143526599) (lf 131407143526599)) (node (lf 1116991671687872523) (lf 972886378143219782) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 79174032212100) (lf 85768349646872) (lf 79174032212100) (lf 79174032212100)) (node (lf 101166882259080) (lf 8855392017465150701620) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465227) (lf 5903624711100845686792) (lf 5436465227) (lf 5436465227)) (node (lf 62129789599792) (lf 7674566195271317061658) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 7674638256168252833928) (lf 1144030862041055256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91882494649641645491191824) (lf 131956025983066) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 972894631594852500) (lf 7969876220142187741192) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211529) (lf 7969759141945038684196) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776339) (lf 8855301932278463594524) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956063) (lf 1116998268757999680) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357932668928030) (lf 7305658327697637818380) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162463) (lf 972885284000301124) (lf 3162463) (lf 3162463))) (node (node (lf 106113677910173) (lf 864785692898099244) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 9371999948313946046548) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 7674584206371291693076) (lf 66528037642343) (lf 66528037642343)) (lf 1035930175722176523)))) (node (node (node (node (lf 1335429) (lf 116557293027412) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1116987273641721900) (lf 15235113123) (lf 15235113123)) (node (lf 5973254153) (lf 9372063002007264231514) (lf 5973254153) (lf 5973254153)) (node (lf 130857656139946) (lf 882786897804951572) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 918828892453732493) (lf 981883680853491736) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055131685) (lf 8855491096656953032756) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 7305604282303086018568) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 936833391868379162) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 1117019159478976536) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 139653681234026) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568620961942) (lf 5534689831825006821388) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3211543) (lf 7674728331454972461094) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 9150566931048665137180) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362584096) (lf 8412697194487219961932) (lf 4362584096) (lf 4362584096)) (node (lf 7181492323) (lf 7453340366678639755276) (lf 7181492323) (lf 7181492323)) (node (lf 112159246352408) (lf 891817186803892286) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 4630618117) (lf 1080983764853276683) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 131953475846196) (lf 15369412773) (lf 15369412773)) (node (lf 129206509461699) (lf 9150621013826612281444) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090855) (lf 7969714098252183502870) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302663) (lf 15704342552) (lf 1302663) (lf 1302663)) (node (lf 96768634421388) (lf 12885688384) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728595) (lf 7305658325498614562824) (lf 1728595) (lf 1728595)) (node (lf 8121024600) (lf 909828290536620064) (lf 8121024600) (lf 8121024600))) (node (node (lf 10256524826167014998022) (lf 7527082315773431414812) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101716973625493) (lf 9371972912422530613306) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909905947) (lf 8781316788803793485836) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 7674737340853250474026) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 9371981903129110954012) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 9371981929517390020684) (lf 13356277955) (lf 13356277955)) (node (lf 57181383196708) (lf 972854492306014220) (lf 57181383196708) (lf 57181383196708)) (node (lf 85770967449628) (lf 909834883848290372) (lf 85770967449628) (lf 85770967449628)))) (node (node (node (lf 73735) (lf 1080990361923141643) (lf 73735) (lf 73735)) (node (lf 11208532105) (lf 918833286473154612) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 9372063010803357253738) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762366017742) (lf 891795196571336726) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5436088337) (lf 112156629106712) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (node (lf 396363501956268052) (lf 936849886690279432) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 140203773386943) (lf 7674737335355692335136) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 396334361072549908) (lf 126454307012636) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 32438948806682) (lf 8634031095177303195712) (lf 32438948806682) (lf 32438948806682)) (node (lf 999919527894007962) (lf 828750301761896460) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277119) (lf 936845486496284720) (lf 3277119) (lf 3277119))) (node (node (lf 53328528793629) (lf 116559775957036) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042021381) (lf 1144030862041153620) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941351) (lf 6493974571253223391252) (lf 135805726941351) (lf 135805726941351)) (node (lf 13690830859) (lf 972891875701358672) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 614411) (lf 1080949679992307736) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 8412697181293080428596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 7305577260705321746440) (lf 5302214727) (lf 5302214727)) (node (lf 16175186096) (lf 7453250302382673575962) (lf 16175186096) (lf 16175186096))) (node (node (lf 1812127763) (lf 1053962166686400536) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 15435874400) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967054535) (lf 7453376393276635529224) (lf 14967054535) (lf 14967054535)) (node (lf 3178765) (lf 101166076461092) (lf 3178765) (lf 3178765))) (node (node (lf 981886983952629915) (lf 8412634117704157593628) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115691405487) (lf 8855464081656258527296) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202699612319) (lf 7010528436916257636364) (lf 140202699612319) (lf 140202699612319)) (node (lf 3228009) (lf 108864000032838) (lf 3228009) (lf 3228009))) (node (node (lf 105563922088092) (lf 9150503889449974857772) (lf 105563922088092) (lf 105563922088092)) (node (lf 15503843527) (lf 1026940568519573594) (lf 15503843527) (lf 15503843527)) (node (lf 7584161893) (lf 6494019607249497178132) (lf 7584161893) (lf 7584161893)) (lf 981890277923356683))))) (node (node (node (node (node (lf 155653) (lf 954875280248963148) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 8634031084182186917932) (lf 2617548835) (lf 2617548835)) (node (lf 4765294601) (lf 8486529214475047567450) (lf 4765294601) (lf 4765294601)) (node (lf 61030076604459) (lf 891813891221798932) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 864785690750451736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 1026919677798645812) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 5903633718300100444168) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 936849887898239002) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 126450683084824) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 126459138850916) (lf 11879686289) (lf 11879686289)) (node (lf 16577667223) (lf 8781541966586139164680) (lf 16577667223) (lf 16577667223)) (node (lf 3162383) (lf 891802893152731172) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 9371864809538799108124) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866543) (lf 8855491103254022799424) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018337) (lf 765688909446594572) (lf 53332690018337) (lf 53332690018337)) (node (lf 3285391) (lf 114361558171728) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 1053958868151468039) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 9371999926323713490988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047159817) (lf 1144039658134208608) (lf 7047159817) (lf 7047159817)) (node (lf 62129856929895) (lf 7969930269934786052116) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 1080962874132037656) (lf 647185) (lf 647185)) (node (lf 26391299309580) (lf 9372062981116543303732) (lf 26391299309580) (lf 26391299309580)) (node (lf 62128917192781) (lf 6493974564656153624584) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 7674593220167616217120) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283283) (lf 6641602571436743295004) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 9150503897146556252218) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 6272559594774731063308) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162395) (lf 936839988938145830) (lf 3162395) (lf 3162395))) (node (node (lf 10805813389) (lf 1080949679992864796) (lf 10805813389) (lf 10805813389)) (node (lf 106115691323553) (lf 1053954470105055308) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 882782499758440460) (lf 15772475619) (lf 15772475619)) (node (lf 119852807421963) (lf 8191291221909447508030) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 10000343173) (lf 126450683084811) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 8633913994989921583156) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053962173263995074) (lf 9150666049822886068324) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 132507192058063) (lf 936849887629803542) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695919) (lf 918839882200645656) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 136352327729216) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 6494019600652427411464) (lf 1794259) (lf 1794259)) (node (lf 136905708208312) (lf 7231979448788838760480) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 86871553228934) (lf 8633886960198017777692) (lf 86871553228934) (lf 86871553228934)) (node (lf 101167217803412) (lf 7822338327135587500096) (lf 101167217803412) (lf 101167217803412)) (node (lf 50033282596890) (lf 6272586616372495335436) (lf 50033282596890) (lf 50033282596890)) (node (lf 3326247) (lf 936849889374634032) (lf 3326247) (lf 3326247))) (node (node (lf 12819112095) (lf 9372062967922403770396) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 9372062994310682837068) (lf 14161600707) (lf 14161600707)) (node (lf 125909249589412) (lf 7674521155976508391444) (lf 125909249589412) (lf 125909249589412)) (node (lf 954857684640038923) (lf 999906876395864132) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1237127) (lf 774704900767711256) (lf 1237127) (lf 1237127)) (node (lf 12416491657) (lf 9150503893848021368884) (lf 12416491657) (lf 12416491657)) (node (lf 13758980237) (lf 5903588682303826657288) (lf 13758980237) (lf 13758980237)) (node (lf 9372022478413690945710) (lf 999881587628425238) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026940557) (lf 981901273039798296) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 7674701293364533772296) (lf 14295916741) (lf 14295916741)) (node (lf 1148553160883421374) (lf 909815092638990368) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85232590831888008332066826) (lf 9150422815860589019164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454634) (lf 8855419045659984740416) (lf 104466155454634) (lf 104466155454634)) (node (lf 1745053) (lf 7674566187574735667212) (lf 1745053) (lf 1745053)) (node (lf 3260743) (lf 972881985465417790) (lf 3260743) (lf 3260743))) (node (node (lf 35736342732817) (lf 128654404042796) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907840311429) (lf 9371972926716181774420) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 7453205263087864905748) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 15301640203)))) (node (node (node (node (lf 286731) (lf 1035940071326973963) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 8486484153190006341676) (lf 11476967587) (lf 11476967587)) (node (lf 7047159879) (lf 9371972930014716657754) (lf 7047159879) (lf 7047159879)) (node (lf 58830449360938) (lf 7969849205141493235732) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 112711552868493) (lf 94564442800152) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167022243) (lf 1144013269855109172) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 7305586267904576503816) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 7674728324857902694426) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 139646433230872) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 139653278580836) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966907031) (lf 7969930263337716285448) (lf 14966907031) (lf 14966907031)) (node (lf 3293455) (lf 7231916401692590342182) (lf 3293455) (lf 3293455))) (node (node (lf 17594132414484) (lf 8855392004271011168284) (lf 17594132414484) (lf 17594132414484)) (node (lf 1144019871287689374) (lf 9372062987713613070400) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 53332622901280) (lf 792710507210866700) (lf 53332622901280) (lf 53332622901280)) (node (lf 3187075) (lf 7453367415764194721854) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 1117009264881107028) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 112162266251316) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 1144040757645852768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 972858890352525332) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 12885426200) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 125356808634426) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595533) (lf 7305631303900850290696) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114783975) (lf 7674611234566125731872) (lf 17114783975) (lf 17114783975))) (node (node (lf 810733704834072708) (lf 774704904257503260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557179428) (lf 8855419042361449857082) (lf 3557179428) (lf 3557179428)) (node (lf 8120967257) (lf 7231790286609372577804) (lf 8120967257) (lf 8120967257)) (node (lf 3293467) (lf 792726999885283370) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 8634103132980131954716) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272032) (lf 8486529206778466173004) (lf 106115624272032) (lf 106115624272032)) (node (lf 15772442787) (lf 8781541968785162420236) (lf 15772442787) (lf 15772442787)) (node (lf 126452897726488) (lf 8781623061066245931070) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 11074117765) (lf 136347495694347) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 8043645206227906461748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 9150639029324633423974) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485287) (lf 7305793441184017317910) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214731789) (lf 1026926274868150296) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 13690994764) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 765686710423339016) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 8191210140623480274976) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768329) (lf 102265050841116) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 8633995066380284166208) (lf 16711688377) (lf 16711688377)) (node (lf 14698569931) (lf 7305604284502109274124) (lf 14698569931) (lf 14698569931)) (node (lf 3309867) (lf 7305766433879904206896) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 8043591158634331406380) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 9150566961834990714964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 828747003763834900) (lf 61029942616103) (lf 61029942616103)) (node (lf 918833289090400308) (lf 8191291226307494019142) (lf 918833289090400308) (lf 918833289090400308)))) (node (node (node (lf 1677795333) (lf 918820090991050776) (lf 1677795333) (lf 1677795333)) (node (lf 96768164659336) (lf 8412670159695316156468) (lf 96768164659336) (lf 96768164659336)) (node (lf 13758931085) (lf 7674476113383164837896) (lf 13758931085) (lf 13758931085)) (node (lf 62129454063665) (lf 7010483408616565243930) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 1053958868151468056) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 125358956118106) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564368533) (lf 7305793433487435923464) (lf 14564368533) (lf 14564368533)) (node (lf 3252619) (lf 972865487422292000) (lf 3252619) (lf 3252619))) (node (node (lf 102814874558611) (lf 8412580074508629049372) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 1035933474257371200) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034767) (lf 7969732107153134878732) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195211) (lf 891820490707484740) (lf 3195211) (lf 3195211))) (node (node (lf 87045020344130017658339344) (lf 9150422824656682041388) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026932878448541828) (lf 9371981933915436531796) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243941) (lf 720657311219318804) (lf 62129454243941) (lf 62129454243941)) (lf 17046683659)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144026463994478603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1026915279752134700) (lf 12013854883) (lf 12013854883)) (node (lf 7047094341) (lf 9150639022727563657306) (lf 7047094341) (lf 7047094341)) (node (lf 131407411765419) (lf 7674728321559367811092) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 774704907479523460) (lf 12080021528) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053944578930204834) (lf 9150611980239078457396) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14966972615) (lf 675614717875765256) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 7674737332057157451802) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 1117018059967332376) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607889) (lf 139653412798566) (lf 132504104607889) (lf 132504104607889)) (node (lf 999917878626533526) (lf 972852293282758664) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3227925) (lf 101166210678822) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 8486484144393913319452) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 8855392030659290234956) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 972878683977744396) (lf 1859683) (lf 1859683)) (node (lf 85770966892568) (lf 8781532989073698357310) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 4630585349) (lf 1026940568519524363) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 125356405981236) (lf 11611185285) (lf 11611185285)) (node (lf 129206509478091) (lf 1117024657037197408) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361578709332567638062) (lf 828750302432985110) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302673) (lf 786456) (lf 1302673) (lf 1302673)) (node (lf 96768634470564) (lf 112163071557696) (lf 96768634470564) (lf 96768634470564)) (node (lf 1080978823360118928) (lf 720650714149552136) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 66528373178456) (lf 855785095008075808) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 7822230220957683957892) (lf 9150359765465805717532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 8634103149472806371386) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885013) (lf 7969660049559096819724) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 7231979454286396899370) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 8634112140179386712092) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 9371972922318135263308) (lf 4765294659) (lf 4765294659)) (node (lf 57181383442500) (lf 909804097522712588) (lf 57181383442500) (lf 57181383442500)) (node (lf 139646432641035) (lf 7969885260326791331908) (lf 139646432641035) (lf 139646432641035)))) (node (node (node (lf 13221798021) (lf 1144039658134208519) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 9371810779537410097204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43985633099788) (lf 9372063008604333998182) (lf 43985633099788) (lf 43985633099788)) (node (lf 140203773485231) (lf 7674737329858134196246) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473609) (lf 1116998268757737496) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 131955086458956) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 855785093397463048) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826371108926) (lf 7969876233336327274528) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 48930482233365) (lf 119857237147676) (lf 48930482233365) (lf 48930482233365)) (node (lf 34088820293674) (lf 954868680561950784) (lf 34088820293674) (lf 34088820293674)) (node (lf 122610245066907) (lf 8191048000041778364428) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260721) (lf 882802290967740464) (lf 3260721) (lf 3260721))) (node (node (lf 8191210140627843104918) (lf 9150395803058917769260) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6778626117) (lf 1053958868151566420) (lf 6778626117) (lf 6778626117)) (node (lf 131407143526567) (lf 7674539170375017906196) (lf 131407143526567) (lf 131407143526567)) (node (lf 12482723851) (lf 999907975907491910) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 106507) (lf 1026906483658555416) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 9150539922645040398388) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 6493920521460625080328) (lf 5436465223) (lf 5436465223)) (node (lf 62129386946608) (lf 7969714100451206758426) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1204243) (lf 119853210615832) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 136354072559706) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967054547) (lf 8191237149027105013768) (lf 14967054547) (lf 14967054547)) (node (lf 3227913) (lf 765702103586127908) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 9150449837458353291292) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608856825886) (lf 1144019866924875840) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913288357382577569822) (lf 7453232280287582666764) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277151) (lf 107764488405060) (lf 3277151) (lf 3277151))) (node (node (lf 106113677893777) (lf 9150449846254446313516) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106338197510) (lf 9150666041026793046100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584161895) (lf 738671709728833556) (lf 7584161895) (lf 7584161895)) (lf 1144016568389681163)))) (node (node (node (node (lf 1597573) (lf 116554675683339) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 8486529189186280128556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7046995977) (lf 1035953265466703968) (lf 7046995977) (lf 7046995977)) (node (lf 130857655943338) (lf 7674737328758622568468) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 918828892453707908) (lf 98962489376792) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131661) (lf 9150639001836842729524) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 7453178234893030866952) (lf 6510223439) (lf 6510223439)) (node (lf 135255098540210) (lf 972862188887408666) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 83417800140907063963435012) (lf 1117021358502264856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 136355548954736) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568218308758) (lf 5682263784414951669772) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227927) (lf 7969876236634862157862) (lf 3227927) (lf 3227927))) (node (node (lf 10537361557) (lf 9371927859933582409756) (lf 10537361557) (lf 10537361557)) (node (lf 35738289045536) (lf 8634058123372137234508) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504023779) (lf 855760901994168332) (lf 15504023779) (lf 15504023779)) (node (lf 112155286503435) (lf 8781541996272953114686) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 2483200005) (lf 1144034160575987723) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 136351522422836) (lf 15369281669) (lf 15369281669)) (node (lf 129207314768067) (lf 9371981942711529554020) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735787) (lf 720658410730946582) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433735) (lf 16107044888) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 125357211287616) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 7674593206973476683784) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 936849888300892192) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256524826167014998022) (lf 7822230220953321111580) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101167217918116) (lf 8855473085556978401338) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232909840411) (lf 7231799293808627335180) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7674755355251759988778) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 8855491083462813499420) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 9150639015030982262860) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1071933684510949388) (lf 125909316706469) (lf 125909316706469)) (node (lf 1035913685262712860) (lf 7969930296323065118788) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 188423) (lf 1144040757645852679) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 8412634130898297126964) (lf 12416589991) (lf 12416589991)) (node (lf 14027432139) (lf 9372063014101892137072) (lf 14027432139) (lf 14027432139)) (node (lf 9372026984762366017710) (lf 7674755344256643710998) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5436219409) (lf 1026932871938015256) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 14227865684) (lf 12819226795) (lf 12819226795)) (node (lf 46734747664404) (lf 972878683709308936) (lf 46734747664404) (lf 46734747664404)) (node (lf 140204243271902) (lf 7969885240535582031904) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 396334361072533512) (lf 128653330300956) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 105015911276715) (lf 9150539929242110165056) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794261) (lf 7010483400919983849484) (lf 1794261) (lf 1794261)) (node (lf 3309887) (lf 972874283515314224) (lf 3309887) (lf 3309887))) (node (node (lf 53330676293663) (lf 119858310889516) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907840311491) (lf 8486529211176512684116) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 828750302298767380) (lf 131407143297191) (lf 131407143297191)) (node (lf 14630469643) (lf 999913473465630800) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 1155085) (lf 1116978477548142616) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 8486484157588052852788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 7674512142180183867400) (lf 6375989323) (lf 6375989323)) (node (lf 132507124760752) (lf 7674611231267590848538) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10134659219) (lf 1080983764853276696) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 15704342624) (lf 12953460911) (lf 12953460911)) (node (lf 16577716441) (lf 7674737322161552801800) (lf 16577716441) (lf 16577716441)) (node (lf 3195149) (lf 7305793448880598712356) (lf 3195149) (lf 3195149))) (node (node (lf 981886983818403986) (lf 8486421093999130017820) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691405471) (lf 9150611986836148224064) (lf 106115691405471) (lf 106115691405471)) (node (lf 17114587343) (lf 7305676342096147333132) (lf 17114587343) (lf 17114587343)) (node (lf 3342697) (lf 936859785516154954) (lf 3342697) (lf 3342697))) (node (node (lf 864779649745649808) (lf 9371864818334892130348) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177349128326) (lf 1053962166686449754) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 7674611227969055965204) (lf 8121032805) (lf 8121032805)) (lf 105559559241739))))) (node (node (node (node (node (lf 286725) (lf 954875276826345483) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 9150539918246993887276) (lf 2885984291) (lf 2885984291)) (node (lf 5973352519) (lf 8634103167064992415834) (lf 5973352519) (lf 5973352519)) (node (lf 60480320979018) (lf 936849887495585812) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 81000834017446539126980612) (lf 918828887084204056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 1035926877187604532) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 6493929528659879837704) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 972878684917268506) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 128649974775832) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 128658162139236) (lf 16174686381) (lf 16174686381)) (node (lf 14967005383) (lf 7674755336560062316552) (lf 14967005383) (lf 14967005383)) (node (lf 3211535) (lf 936838889426518052) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 8412670146501176623132) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866527) (lf 9150639008433912496192) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332689952801) (lf 8781415867995595816972) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309935) (lf 1071971072872398928) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597587) (lf 1053958870097805396) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 9150666019036560490540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 1053968763756265568) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 8191291198819703324692) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385035) (lf 1116991671687872536) (lf 385035) (lf 385035)) (node (lf 24741830492172) (lf 116560715481146) (lf 24741830492172) (lf 24741830492172)) (node (lf 7584096337) (lf 828750301493461000) (lf 7584096337) (lf 7584096337)) (node (lf 17114800375) (lf 747685506053357600) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516339626117) (lf 7084324429206577840156) (lf 99516339626117) (lf 99516339626117)) (node (lf 837768498751226002) (lf 8634031091878768312378) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8120901717) (lf 6493920523659648335884) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 972868785957175334) (lf 3195163) (lf 3195163))) (node (node (lf 10537312397) (lf 1116978477548699676) (lf 10537312397) (lf 10537312397)) (node (lf 106115288670369) (lf 1080976068271931468) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 7453376395475658784780) (lf 15504007363) (lf 15504007363)) (node (lf 9060483096) (lf 936853183077679166) (lf 9060483096) (lf 9060483096)))) (node (node (node (lf 11074084997) (lf 128649974775819) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 9150422829054728552500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053962173398212802) (lf 9372026978707803340900) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192058031) (lf 972878684648833046) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 927837191354318982) (lf 954868679756480536) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 139650862661696) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 7305676339897124077576) (lf 1728707) (lf 1728707)) (node (lf 16711876792) (lf 7305766425083811184672) (lf 16711876792) (lf 16711876792))) (node (node (lf 18143619768341) (lf 8855247889082935050268) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526453) (lf 8043699256020504772672) (lf 12953526453) (lf 12953526453)) (node (lf 423388398255423514) (lf 828747003226963980) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3162411) (lf 972878686393663536) (lf 3162411) (lf 3162411))) (node (node (lf 14966595743) (lf 98967589650476) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 981901273442500692) (lf 15235342531) (lf 15235342531)) (node (lf 15369535652) (lf 7969669061156398088212) (lf 15369535652) (lf 15369535652)) (node (lf 1144008871808172039) (lf 1071964470836527172) (lf 1144008871808172039) (lf 1144008871808172039)))) (node (node (node (lf 1368199) (lf 810733698323546136) (lf 1368199) (lf 1368199)) (node (lf 12416589961) (lf 9371864822732938641460) (lf 12416589961) (lf 12416589961)) (node (lf 14027432133) (lf 7231754255613330292744) (lf 14027432133) (lf 14027432133)) (node (lf 1974385) (lf 1071939182069088278) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 116554675683352) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (node (lf 14295916693) (lf 7969849198544423469064) (lf 14295916693) (lf 14295916693)) (node (lf 3162371) (lf 7969930276531855818784) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 7822284264148849655836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155454618) (lf 9150566950839874437184) (lf 104466155454618) (lf 104466155454618)) (node (lf 1679517) (lf 7969714092754625363980) (lf 1679517) (lf 1679517)) (node (lf 3293511) (lf 999903583229689918) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293661) (lf 131952938975276) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 8634112170965712289876) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 7674566191972782178324) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 15436144742)))) (node (node (node (node (lf 548875) (lf 1053954470104891403) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 8634058105779951190060) (lf 12013838499) (lf 12013838499)) (node (lf 5973270537) (lf 8855473103149164445786) (lf 5973270537) (lf 5973270537)) (node (lf 495454789460115498) (lf 855765300040679444) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 95118293049477) (lf 1026915279751708696) (lf 95118293049477) (lf 95118293049477)) (node (lf 837765199746654370) (lf 8486529193584326639668) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13893198023) (lf 7674521149379438624776) (lf 13893198023) (lf 13893198023)) (node (lf 64877763379250) (lf 7969876230037792391194) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7748434236364146507923) (lf 1035953265466703896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 128658296356966) (lf 12953460881) (lf 12953460881)) (node (lf 16577716375) (lf 8191291192222633558024) (lf 16577716375) (lf 16577716375)) (node (lf 3326223) (lf 7305703377987562766374) (lf 3326223) (lf 3326223))) (node (node (lf 17594132414476) (lf 9150539909450900865052) (lf 17594132414476) (lf 17594132414476)) (node (lf 9371810785588751483038) (lf 954875277631717452) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332622835744) (lf 882806691430170636) (lf 53332622835744) (lf 53332622835744)) (node (lf 3219847) (lf 7674728344649111994430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 1117009263874179083) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 116560312827956) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 1080992560946430048) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 8781650059574266019860) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 13690830872) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 126456320278586) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579089) (lf 7674566185375712411656) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089207) (lf 7969759139746015428640) (lf 2089207) (lf 2089207))) (node (node (lf 954848892909928580) (lf 8412490002516081475612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557179412) (lf 9150566947541339553850) (lf 3557179412) (lf 3557179412)) (node (lf 6510288921) (lf 7305577262904345001996) (lf 6510288921) (lf 6510288921)) (node (lf 3326235) (lf 936849888971980842) (lf 3326235) (lf 3326235))) (node (node (lf 2214846487) (lf 8855464061865049227292) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 8634103159368411021388) (lf 106115624206496) (lf 106115624206496)) (node (lf 8634112179769926238370) (lf 7674755338759085572108) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 126450682494987) (lf 1071961172301643838) (lf 126450682494987) (lf 126450682494987)))) (node (node (node (lf 13221601413) (lf 139647037456480) (lf 13221601413) (lf 13221601413)) (node (lf 1324114368627269638) (lf 8412580087702768582708) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 42336231399437) (lf 9371999958209550696550) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 7453367393773962166294) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473613) (lf 1035933474257109016) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 125358016593996) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 7231916385199915925512) (lf 1744981) (lf 1744981)) (node (lf 69826908110942) (lf 855771897110446112) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 48930482233367) (lf 105563585773596) (lf 48930482233367) (lf 48930482233367)) (node (lf 136352328261812) (lf 8855355995265201438784) (lf 136352328261812) (lf 136352328261812)) (node (lf 14698569883) (lf 7453178237092054122508) (lf 14698569883) (lf 14698569883)) (node (lf 3178801) (lf 7305793455477668479024) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 8412526040109193527340) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 9371927890719907987540) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7010456383720266088468) (lf 57731273252903) (lf 57731273252903)) (node (lf 954862082686615563) (lf 936857581124190278) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 9739988966106397196292) (lf 954848888546885656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166211170440) (lf 8486457135990288580660) (lf 101166211170440) (lf 101166211170440)) (node (lf 936861435992506508) (lf 7969624018563054534664) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129789796432) (lf 7231844337501482516506) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14027071633) (lf 1080980466318344216) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 126458467762266) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 7453367386077380771848) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 8781650066171335786528) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 8486367050803601473564) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 1053947873035288640) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 738667311682322444) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260747) (lf 909834889216999492) (lf 3260747) (lf 3260747))) (node (node (lf 87046200935750735069642768) (lf 7822284272944942678060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026937276495052932) (lf 8855491114249139077204) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 6272631656766815633428) (lf 66527500755045) (lf 66527500755045)) (lf 954865381221548043)))) (node (node (node (node (lf 1106053) (lf 981901273039798283) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1035922479141093420) (lf 15235080355) (lf 15235080355)) (node (lf 5436383241) (lf 9371999951612480929882) (lf 5436383241) (lf 5436383241)) (node (lf 129207851638955) (lf 7969876226739257507860) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 918820095555379332) (lf 918833285130780696) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064422562) (lf 9371972909123995729972) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714439) (lf 5903651732698609958920) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 891797395594592282) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 1144039658134208536) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 131957099724906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568621060246) (lf 999873891047030792) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3277077) (lf 7305766428382346068006) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397517) (lf 8634058096983858167836) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 9150539935839179931724) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 101164465848332) (lf 6913040483) (lf 6913040483)) (node (lf 1105944) (lf 7674737351848366751806) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1409392645) (lf 1035947767908483083) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 126455917625396) (lf 15369347237) (lf 15369347237)) (node (lf 129206375243971) (lf 1144050653250650208) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361578709332299202606) (lf 7305631311597431685142) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433745) (lf 15301640216) (lf 1433745) (lf 1433745)) (node (lf 96768634470540) (lf 116561118134336) (lf 96768634470540) (lf 96768634470540)) (node (lf 131955422773392) (lf 6494001586253917896712) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121139304) (lf 882806692772347936) (lf 8121139304) (lf 8121139304))) (node (node (lf 954862087519248516) (lf 98966515908636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973740181) (lf 8855464078357723643962) (lf 101716973740181) (lf 101716973740181)) (node (lf 16644776148) (lf 8191020978444014092300) (lf 16644776148) (lf 16644776148)) (node (lf 3195173) (lf 855777394668585002) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 8855473069064303984668) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8855473095452583051340) (lf 5033730115) (lf 5033730115)) (node (lf 57181383442468) (lf 8781559983183671934988) (lf 57181383442468) (lf 57181383442468)) (node (lf 810733698323546123) (lf 891820485338775620) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 7231862348606289805445) (lf 1144039658134208523) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 7822338320538517733428) (lf 11879637157) (lf 11879637157)) (node (lf 42336164282380) (lf 9150666053121420951658) (lf 42336164282380) (lf 42336164282380)) (node (lf 140203773452495) (lf 7969885235038023893014) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957257) (lf 1144019866924613656) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 136353133035596) (lf 12819243183) (lf 12819243183)) (node (lf 48384216547396) (lf 882806691161735176) (lf 48384216547396) (lf 48384216547396)) (node (lf 140204310388959) (lf 8191237162221244547104) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 48929945329673) (lf 10469769244) (lf 48929945329673) (lf 48929945329673)) (node (lf 34088820293658) (lf 8412670166292385923136) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610245001371) (lf 693631315408535564) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 7674737344151785357360) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 102266124582956) (lf 1318945) (lf 1318945)) (node (lf 6778691653) (lf 1080980466318442580) (lf 6778691653) (lf 6778691653)) (node (lf 127008828350631) (lf 7969687075554907602964) (lf 127008828350631) (lf 127008828350631)) (node (lf 12886007872) (lf 936859780147445834) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 221195) (lf 1035913683047514136) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 9371900851529957670964) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 828743704423596040) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 720660609754202138) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 1026940568519524376) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 139652607492186) (lf 11879702701) (lf 11879702701)) (node (lf 14564352199) (lf 882780300735184904) (lf 14564352199) (lf 14564352199)) (node (lf 3260681) (lf 7969786163542802956324) (lf 3260681) (lf 3260681))) (node (node (lf 837756402579759250) (lf 9371810766343270563868) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11732696719620923834398) (lf 8486529200181396406336) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14967070927) (lf 747674510937079820) (lf 14967070927) (lf 14967070927)) (node (lf 3318163) (lf 936857586492899398) (lf 3318163) (lf 3318163))) (node (node (lf 864779649745649808) (lf 7822338316140471222316) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13893165251) (lf 9372026969911710318676) (lf 13893165251) (lf 13893165251)) (node (lf 8121032807) (lf 7674593213570546450452) (lf 8121032807) (lf 8121032807)) (lf 954868683179196480)))) (node (node (node (node (lf 1204359) (lf 1026937269984591883) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 9150611975841031946284) (lf 1351717) (lf 1351717)) (node (lf 7047159889) (lf 1053967664244621408) (lf 7047159889) (lf 7047159889)) (node (lf 129207784521898) (lf 7969885233938512265236) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 139275) (lf 1026919677798285336) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 9371999930721760002100) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965263) (lf 7674539163777948139528) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 7305649331493499338784) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 1144042956669141016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 139654083887216) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 5903624713299868942348) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 882796793409601574) (lf 3277079) (lf 3277079))) (node (node (lf 10537361549) (lf 1026906483659112476) (lf 10537361549) (lf 10537361549)) (node (lf 4362469408) (lf 9150566957436944203852) (lf 4362469408) (lf 4362469408)) (node (lf 15772459235) (lf 7305793435686459179020) (lf 15772459235) (lf 15772459235)) (node (lf 116557292929048) (lf 7969903271426765963326) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 4630683653) (lf 125353386082400) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 139650057355316) (lf 99517413499013) (lf 99517413499013)) (node (lf 981897982156300482) (lf 8855491123045232099428) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507192090831) (lf 7305703369191469744150) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695879) (lf 16643981336) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 126456722931776) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 7969741112153366380552) (lf 1745107) (lf 1745107)) (node (lf 16712122584) (lf 972878685319921696) (lf 16712122584) (lf 16712122584))) (node (node (lf 1252017190694215686) (lf 810733701276532764) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 101167217918100) (lf 9150620990736868098106) (lf 101167217918100) (lf 101167217918100)) (node (lf 51683154083914) (lf 7453160222693544607756) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227943) (lf 909820590197129258) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 9150638988642703196188) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 9371999943915899535436) (lf 14161584323) (lf 14161584323)) (node (lf 15369781444) (lf 6493929535256949604372) (lf 15369781444) (lf 15369781444)) (node (lf 1035913683047514123) (lf 8191291225207982391364) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 319495) (lf 1144040757645852683) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 8486421107193269551156) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082829) (lf 5460866824533992112136) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855513644349823500462) (lf 7969930271034297679894) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 1053954470104891416) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (node (lf 48384216432660) (lf 101164197412872) (lf 48384216432660) (lf 48384216432660)) (node (lf 140204243271870) (lf 891800694129475616) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 9371900858127027437632) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794253) (lf 7231844329804901122060) (lf 1794253) (lf 1794253)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935))) (node (node (lf 18143888220177) (lf 11543511084) (lf 18143888220177) (lf 18143888220177)) (node (lf 125908377182403) (lf 8634103163766457532500) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 7010483405318030360596) (lf 135805189808295) (lf 135805189808295)) (node (lf 1106016) (lf 8781650092559614853200) (lf 1106016) (lf 1106016)))) (node (node (node (lf 42333143965709) (lf 1144000075715018776) (lf 42333143965709) (lf 42333143965709)) (node (lf 90068884532267569981440010) (lf 8634058110177997701172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 7969660047360073564168) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 8191120065332397817882) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403094675) (lf 1117012562409111576) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 16107044960) (lf 16174686383) (lf 16174686383)) (node (lf 14967054487) (lf 7969885227341442498568) (lf 14967054487) (lf 14967054487)) (node (lf 3244301) (lf 7674728330355460833316) (lf 3244301) (lf 3244301))) (node (node (lf 981886983952621714) (lf 8633995046589074866204) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 140200686117051) (lf 9371972915721065496640) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587295) (lf 7453250294686092181516) (lf 17114587295) (lf 17114587295)) (node (lf 3162479) (lf 111063023288394) (lf 3162479) (lf 3162479))) (node (node (lf 105563922088080) (lf 954857685445673004) (lf 105563922088080) (lf 105563922088080)) (node (lf 5436399685) (lf 1080983764853325914) (lf 5436399685) (lf 5436399685)) (node (lf 8121098345) (lf 7674638249566820237332) (lf 8121098345) (lf 8121098345)) (lf 1035933476472012864))))) (node (node (node (node (node (lf 548869) (lf 981896874993221643) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 9371900847131911159852) (lf 2886000675) (lf 2886000675)) (node (lf 7047094343) (lf 8855464095949909688410) (lf 7047094343) (lf 7047094343)) (node (lf 60480320978986) (lf 972878684514615316) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 95117487743109) (lf 954857684640038936) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167038635) (lf 1053941275965521972) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 828744803935240200) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 855768598575562778) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 131948912312344) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 131956697071716) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005335) (lf 7969903241739952013320) (lf 14967005335) (lf 14967005335)) (node (lf 3244303) (lf 972867686445547556) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 8486457122796149047324) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299262110) (lf 9371999937318829768768) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287299617) (lf 7453277316283856453644) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342703) (lf 118759604682840) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597603) (lf 1053958868151468043) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 9372062976718496792620) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 1080990361923141728) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 936830093333495828) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647179) (lf 1144013269854748696) (lf 647179) (lf 647179)) (node (lf 26391299260428) (lf 119859250413626) (lf 26391299260428) (lf 26391299260428)) (node (lf 6510223377) (lf 7010483398720960593928) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 7010528447911373914144) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136348821) (lf 7527046286976412385308) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 9150539925943575281722) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 828743704692031500) (lf 5973385241) (lf 5973385241)) (node (lf 3244315) (lf 7305703380186586021930) (lf 3244315) (lf 3244315))) (node (node (lf 720662262378037388) (lf 1144000075715575836) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 1117004865827766348) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007331) (lf 7674737324360576057356) (lf 15504007331) (lf 15504007331)) (node (lf 6442647563) (lf 8191327250706466537534) (lf 6442647563) (lf 6442647563)))) (node (node (node (lf 13221568645) (lf 131948912312331) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 7527136372163099492404) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 9372063007504822370404) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 101165136936982) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187857) (lf 981890277923356696) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 116561923440716) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 7453250292487068925960) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 7674701306558673305632) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 9150395794262824747036) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184565) (lf 918839883542921280) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967070923) (lf 7010456379322219577356) (lf 14967070923) (lf 14967070923)) (node (lf 3195179) (lf 101166881767472) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 7527082324569524437036) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 8634058127770183745620) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 8191029990041315360788) (lf 1892455) (lf 1892455)) (node (lf 12080021515) (lf 7674755370644922777670) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 1630343) (lf 10469212184) (lf 1630343) (lf 1630343)) (node (lf 828759099600830600) (lf 8043735278220454035508) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724033677) (lf 7305541231908302716936) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 6272613645666841002010) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456905) (lf 1026937269984591896) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 139652204838996) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 855758702970912776) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 8191291205416773091360) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 8043645193033766928412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 9371927879724791709760) (lf 104466155389082) (lf 104466155389082)) (node (lf 119860996178076) (lf 8191075021639542636556) (lf 119860996178076) (lf 119860996178076)) (node (lf 3342663) (lf 104465953521726) (lf 3342663) (lf 3342663))) (node (node (lf 53328528744465) (lf 136350985551916) (lf 53328528744465) (lf 53328528744465)) (node (lf 1026937276964839618) (lf 8855473099850629562452) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720617126) (lf 7969714097152671875092) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 16107044875)))) (node (node (node (node (lf 286739) (lf 1117004865827602439) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 7047012361) (lf 9150621008329054142554) (lf 7047012361) (lf 7047012361)) (node (lf 131407411962059) (lf 7305793440084505690132) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552835717) (lf 1080958476085461016) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053937981860438178) (lf 8634103146174271488052) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966972619) (lf 7969669054559328321544) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 882790196339834906) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1053967664244621336) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 131956831289446) (lf 16174817457) (lf 16174817457)) (node (lf 16577519767) (lf 936823496263729160) (lf 16577519767) (lf 16577519767)) (node (lf 3178773) (lf 855785095410728998) (lf 3178773) (lf 3178773))) (node (node (lf 15944663597068) (lf 9371900838335818137628) (lf 15944663597068) (lf 15944663597068)) (node (lf 1144019871287591070) (lf 8486457149184428113996) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 436900846807679008) (lf 909828289194442764) (lf 436900846807679008) (lf 436900846807679008)) (node (lf 9059893259) (lf 7969876249829001691198) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1409359877) (lf 1144030862041055243) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 119858847760436) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 1117021358502264928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332567834670) (lf 1071938082557460500) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 81605370723245044590002182) (lf 14227767320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 131953878499386) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422773452) (lf 7969714090555602108424) (lf 131955422773452) (lf 131955422773452)) (node (lf 2023655) (lf 828759099197227040) (lf 2023655) (lf 2023655))) (node (node (lf 954862087519248530) (lf 8486276978811053899804) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 29140413874196) (lf 1116994970223116346) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769369) (lf 7453151215494289850380) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211553) (lf 972878685991010346) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 9150611967044938924060) (lf 4228128799) (lf 4228128799)) (node (lf 106115221553312) (lf 8855464088253328293964) (lf 106115221553312) (lf 106115221553312)) (node (lf 1876069) (lf 7969903243938975268876) (lf 1876069) (lf 1876069)) (node (lf 128649974185995) (lf 7453376426261984362564) (lf 128649974185995) (lf 128649974185995)))) (node (node (node (lf 11074183301) (lf 139646433230859) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 8486367063997741006900) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 9150666050922397696102) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 7674728322658879438870) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957261) (lf 1053947873035026456) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 126457528238156) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369429) (lf 7305703361494888349704) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826908110910) (lf 7305793446681575456800) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 48929945346057) (lf 112160655638556) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 9150503900445091135552) (lf 1531963) (lf 1531963)) (node (lf 14698504347) (lf 7674539165976971395084) (lf 14698504347) (lf 14698504347)) (node (lf 3211569) (lf 7674728336952530599984) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 8486313016404165951532) (lf 14966579351) (lf 14966579351)) (node (lf 5167947843) (lf 1026937269984690260) (lf 5167947843) (lf 5167947843)) (node (lf 61029808136231) (lf 7231817312605183361044) (lf 61029808136231) (lf 61029808136231)) (node (lf 981883680853491723) (lf 8191327255104513048646) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 9731907717) (lf 981870486713761816) (lf 9731907717) (lf 9731907717)) (node (lf 101166882275464) (lf 8634031088580233429044) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695823) (lf 5682263782215928414216) (lf 1695823) (lf 1695823)) (node (lf 62129789796400) (lf 7305631313796454940698) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14027202705) (lf 1117009263874179096) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 128657491050586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295802005) (lf 7674728314962298044424) (lf 14295802005) (lf 14295802005)) (node (lf 3178761) (lf 1071944679627227168) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 8633941003393546321948) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 1080969471202164800) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393756454942) (lf 6272640659568023879692) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342667) (lf 936856486981271620) (lf 3342667) (lf 3342667))) (node (node (lf 87046201075363972919787536) (lf 8043645201829859950636) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026937276964839556) (lf 9150639019429028773972) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274597) (lf 6493992585651732906004) (lf 7047274597) (lf 7047274597)) (lf 981886979388424203)))) (node (node (node (node (lf 1204357) (lf 116554675683335) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1080958476085887020) (lf 12013887651) (lf 12013887651)) (node (lf 7047159877) (lf 9150666044325327929434) (lf 7047159877) (lf 7047159877)) (node (lf 130857656139978) (lf 8191237155624174780436) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 918828891648401540) (lf 954862082686615576) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417261) (lf 8634112153373526245428) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 7231817306008113594376) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 7674755346455666966554) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 1080990361923141656) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 136355146301546) (lf 1466419) (lf 1466419)) (node (lf 1108004269683425430) (lf 1071931485487693832) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3162391) (lf 855775195645329446) (lf 3162391) (lf 3162391))) (node (node (lf 10805813403) (lf 8855419025868775440412) (lf 10805813403) (lf 10805813403)) (node (lf 4362584112) (lf 9371900864724097204300) (lf 4362584112) (lf 4362584112)) (node (lf 7181475939) (lf 7231979437793722482700) (lf 7181475939) (lf 7181475939)) (node (lf 105557411430411) (lf 7969885257028256448574) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 2483134469) (lf 1053962166686400523) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 128654940913716) (lf 12148056197) (lf 12148056197)) (node (lf 129207314784459) (lf 8855473108646722584676) (lf 129207314784459) (lf 129207314784459)) (node (lf 110621361574202983892762670) (lf 7674566193072293806102) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695889) (lf 15435874328) (lf 1695889) (lf 1695889)) (node (lf 95119165653132) (lf 119859653066816) (lf 95119165653132) (lf 95119165653132)) (node (lf 131955422757008) (lf 7231871349203642138632) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121139288) (lf 891813892027105312) (lf 8121139288) (lf 8121139288))) (node (node (lf 1237015) (lf 7084360458003596869660) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 9150611983537613340730) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 666609717644263436) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 8781505956480817807402) (lf 3227941) (lf 3227941))) (node (node (lf 6375596059) (lf 9150620974244193681436) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 9150621000632472748108) (lf 5033746499) (lf 5033746499)) (node (lf 55531914428452) (lf 936825695286984716) (lf 55531914428452) (lf 55531914428452)) (node (lf 10469212171) (lf 7674755369545411149892) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1105927) (lf 1053968763756265483) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 8043699249423435006004) (lf 12416508069) (lf 12416508069)) (node (lf 43985633050636) (lf 9372026982006338224234) (lf 43985633050636) (lf 43985633050636)) (node (lf 140203773452463) (lf 8191246163922941165590) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288604689) (lf 954875276826345496) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 139651667968076) (lf 16040468655) (lf 16040468655)) (node (lf 48384216547348) (lf 891813890416492552) (lf 48384216547348) (lf 48384216547348)) (node (lf 140204310388927) (lf 882793494874718240) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48930482233353) (lf 125354795368476) (lf 48930482233353) (lf 48930482233353)) (node (lf 34088820228122) (lf 8486457142587358347328) (lf 34088820228122) (lf 34088820228122)) (node (lf 120410684874907) (lf 8781343810401557757964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162431) (lf 891809490222497840) (lf 3162431) (lf 3162431))) (node (node (lf 35736342749213) (lf 105564659515436) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042086981) (lf 1117009263874277460) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 693635713455046676) (lf 135805726941383) (lf 135805726941383)) (node (lf 12885426187) (lf 972888577166475338) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 352267) (lf 1053928081825431576) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 981883681256456244) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 7231790284410349322248) (lf 7449747535) (lf 7449747535)) (node (lf 16175186128) (lf 7453223280784909303834) (lf 16175186128) (lf 16175186128))) (node (node (lf 1812111379) (lf 1035947767908483096) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 15301640288) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564352151) (lf 8781532959386884407304) (lf 14564352151) (lf 14564352151)) (node (lf 3293449) (lf 792723701350400036) (lf 3293449) (lf 3293449))) (node (node (lf 981871590655615122) (lf 918820092333621276) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11732696719070832476190) (lf 8634103152771341254720) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 17114587355) (lf 8781397853597086302220) (lf 17114587355) (lf 17114587355)) (node (lf 3342687) (lf 972886383511928902) (lf 3342687) (lf 3342687))) (node (node (lf 88521290514576) (lf 918828888426643500) (lf 88521290514576) (lf 88521290514576)) (node (lf 15503777987) (lf 9372062998708729348180) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642341) (lf 747678908983590932) (lf 66528037642341) (lf 66528037642341)) (lf 954868679756480523)))) (node (node (node (node (lf 1335431) (lf 1035944471588290644) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 8855473077860397006892) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352457) (lf 1080989262411497568) (lf 5973352457) (lf 5973352457)) (node (lf 1071985919098699946) (lf 891794097059708948) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 1035926877187244056) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 9150666023434607001652) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 693629116385280008) (lf 6510223437) (lf 6510223437)) (node (lf 8523817079) (lf 7969732118148251156512) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840614172431630340) (lf 1117024657037197336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 139654620758136) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 6051198665889813790732) (lf 6510288981) (lf 6510288981)) (node (lf 3293463) (lf 7674737338654227218470) (lf 3293463) (lf 3293463))) (node (node (lf 88521223348365) (lf 1035913683048071196) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 9371927886321861476428) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 7674728317161321299980) (lf 15369789635) (lf 15369789635)) (node (lf 116553869885451) (lf 909831585313407038) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 4630814725) (lf 125351037239307) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 7084387492795500675124) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053955576194228418) (lf 9150639028225121796196) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 132507192090799) (lf 792716004769005590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433759) (lf 17046683672) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 128655746220096) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 747672311913824264) (lf 14295916739) (lf 14295916739)) (node (lf 16712122552) (lf 999900283084193824) (lf 16712122552) (lf 16712122552))) (node (node (lf 1252017190627065862) (lf 8412526031313100505116) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 828761849185206420) (lf 9371981919621785370682) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51683154083866) (lf 7674521151578461880332) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260711) (lf 8191291210914331230250) (lf 3260711) (lf 3260711))) (node (node (lf 10805829787) (lf 9371999917527620468764) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 9150666036628746534988) (lf 15235326147) (lf 15235326147)) (node (lf 15369781412) (lf 828744804740546580) (lf 15369781412) (lf 15369781412)) (node (lf 1116978477548142603) (lf 936856481612562500) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 581639) (lf 1117024658043895920) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 8633995059783214399540) (lf 12416589989) (lf 12416589989)) (node (lf 13758980293) (lf 5534653800828964536328) (lf 13758980293) (lf 13758980293)) (node (lf 9372026984762365821102) (lf 936831192845123606) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805715085) (lf 1080976068271767576) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 7231979435594699227144) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204243140798) (lf 7674755349754201849888) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50031738724379) (lf 136349911810076) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 8412697187890150195264) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794205) (lf 7305631306099873546252) (lf 1794205) (lf 1794205)) (node (lf 3211591) (lf 909831590682116158) (lf 3211591) (lf 3211591))) (node (node (lf 35736342732825) (lf 125355869110316) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 8855464092651374805076) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 7231844334202947633172) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 786443) (lf 999917871512141912) (lf 786443) (lf 786443)))) (node (node (node (lf 42334217805837) (lf 810742494416699416) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 8855419039062914973748) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 8191020976244990836744) (lf 6375989319) (lf 6375989319)) (node (lf 16174940336) (lf 7453277323980437848090) (lf 16174940336) (lf 16174940336))) (node (node (lf 12013707411) (lf 1144034160575987736) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 16643981408) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577667271) (lf 8191246156226359771144) (lf 16577667271) (lf 16577667271)) (node (lf 3260685) (lf 882795693897973796) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 8855355975473992138780) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 9150620994035402981440) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144036915530023070) (lf 7969759128750899150860) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211631) (lf 972891881070067792) (lf 3211631) (lf 3211631))) (node (node (lf 105563922071696) (lf 8412670155297269645356) (lf 105563922071696) (lf 105563922071696)) (node (lf 5973270597) (lf 1117012562409160794) (lf 5973270597) (lf 5973270597)) (node (lf 13282196226605860044900) (lf 792714905257377812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1035933474257109003))))))
set_option maxRecDepth 524288 in
private def p34332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd2009c6e900251b9e37380128dcb1b9400950eb81a20164875515380b206ac0698151005e0604875515185b618ec1be8294a23f017488f509381f2016c84951478356451a10ac6a90429400e07490029fd701947f5425380ca094a1fdc06707f5050e0318142a29f1a9c35e514d808e40327f1c0651fc5452e17190d286e70dcc13d50eba1d601b239cc6ef0f161ce412451498382421e0319086a28f01d407b818102c145162d480288493017412451438ac2025285ec0d32179450603181c10285426e16080d7072a0bb23a3d09b0e8d439e0da805d21cd01c6020806101ba01c289fc4c30ab1425631d86e08eb71dd43ad476f8eba1dba391c78b0e4541de83b8275212944f603980cd053e00dc040513b839644c289cc1c10189432e865827ca26f011c7fe507185ba198a057c0af0cd241c2125c05d04951c2638480aea26b03bc899c487018944c6077912f89120312859d0b3010944b624a80c4a2570bf4062512981ce031238ac7830e29449e03b86eaa24b038c04c512381c6024a890c5690a35440e1db91028eab1d54057511f858a41da88ec0ef22351d7e3af876b8f1a1daa88dc2d101890c2e18580c4a23303ac0fb5117809a025288ac06505a60312888c1b500ea4442889c04b0135444607c86ea8e931bcc3a4510f895a0312886c0e30571442e16e82948e1b1c3405751098d9615ca883c6cb06ed44160268092827701640a5813aa207180c21747038e0602ba838d07105e5440629d8572a0f741ec12550ff809e43f619c812aa1f3016487c50fb8de61d4287cc03100d943de0a580d1057e1d02850c05920dd42161ca82f28e83016485087750e82092400780052109428602c86f70e3e42823aac75504991d663c18758a1eb425c3934705802602bc38286e68e971dd43a550f385ae198a878c20b056943be07d90ce8ecf1d743b350b3a16602ba846c351015e42340b050ed85ae19da875d0c703d543a637986fca1cf03e409c427986a209e2872c07704f11c063a587750e0142e607082af2171438e10882d90529228687088a114de04544a150e1a1c2044c08b8988a1c323ac08c8876a1bf12ec86ec52909ad1c2e38580aea1b70c64196474581c619fa1b9c74506e60bb286cc31906b1435e1058292a1ab07241c847118e221e34378435586320d52869c48b0189434624b857ea157037485550cf80c607340a150cd81ca07d2865c0af0e0a1d1a864c78b0e891cf63c4873ca18f1cc4379c7890de542f602e90bca18b052c0f546eb80b61baa861c31906551c6e07681fc8e0f03041c846eb815e1c1c375871b027d43063a3909b05dd42fe021900ca17b00bc03646fb8f1a1bea839d07305dd42ee07190b98096024a85bc78d0e8d1d563aa873ca14f017485350b58356060c057808321671c0c3c586f8a163038c23390af809a025a856c0cd053e0bba855c041012524be4978941043e26a2854c707015d1d863c48760a14f081c1254b3b84ea2cea852c3b707e5428e16d8294a14301b40018138a13f0204176909d8df6426e3c6874ea133121406250978f121c6a3aac7890e0d1bb637687548e2f1e2c38b508b80b6422a837c06d015e41bc37747298f061ca284ac75705d9424e0d98138a1231e2c39c47258f1a1c92847c0af211b1c94382c78d0e091db639487830ed9422e07c9089815e1c1c375871b0275421e07d81428e3b1c743c1873ea10b04e403690838e2e1e2c377472f83d6046c39790818f1a1c4283fc6ed0e8141f62cb8604a0f71d0405786ed0e1541e616d8290a0ef081c1245075820605f2839c0af20e31d34837c78b0e0541b605a8390a0d71a7c36750698d461b3a833c23920590e2e34f86b487130e2c05f8388a0cb190436e50638bfa1aca10ac5330d81084e10982150d35418635085f50d65417e0af818aa0bb1a7c368505b81da07ea82cc20f0051415e25d853ea0ab07a41cc505383ca0e62828c4990ced413e35286dca09b042c825c1090d3541261b2836706420a3a823d0410d3541161d6904386260bfc0625041804600942d6503f84320b74147503d85b60a3225bc2d9051d12be25780b7096d40ee00b802507d140e6106820b06d140de1b28369041640d616d828ea0670df41b250318a161414086451987821462817c48d07821112816c34506752eae5d5902d0bd617dc5db502d977e17b45da4bab97622ebc2f88baaa05740ac685840719f940ae8128d0f081633ea814c2ef0eaf1ce41b9c78b0e990bc616082f106e61d343c58756a04f02dc06081f6a04b10742028d00a037406c28b502380ce1abc1fd50218ec6407e3c1871ca03b0c6c19d501b838a1ab42bf5019817a00a2107c20d041e1a6a80bc6a90d79405633b867f05ae404e24b80c4a0231a3c34a8514a01f1a9c361500d81ca1dc6030807083ff1e2c3b841f983fe02cc0fc4519891a10f2289c5190d22144a805c2390b8940260e281f69ff70eec7fd5007890e401603383b907f5400e24384b4a0030714244857e9fff018424383fa9ffb018407480709ff711647fcc48508793fde26284c70d320cec117c243045e00a27fac4270a793fce16e82909fe308441464fef884e18227f6c4270a853fae2ed8fe29fd3042c0bb44c1897e13040144fe78d6e1a141954fe585d619ca7f1c21105b2094a150c2eb05413f8625084a5174d) (ReplayFast.packedGroup 6 0x1112941c07908f61c0a940c2cb037a42a22b8c5810ae149fe07082ab012d49f60e4835f02e949ee0759242a4f303ac0e280c49ee33dc420a8f7ea4ef0b44154927584160a32939c1c305aa0e8c1c352718d421ad2937c5f10d69497e031925ea4db146c25c84d4a4d7165c2db52699fc609aa933c4bb09ad499622584491a55498e1758396a4c334cc0a78d18a4bf019c289525d892a1b6a92dc0ed01be34c292cc4f9078a1b6c2e883faa4af13e42ef470185361c0291ec0f7028e48f292ac04f02611c06040870121c9494e2ed8252a4a312ec7fa50e9a1d20202927c2db0189493630c902ea497034c036524982120d740be85770711491e07a80f91a354916084817ca487070c062508980b642223a4c74921c9490614d820721c948fe07a8185247b06cc8b1872702c148ee0298028a46302dc05a86d90cbd1d1e15e82ed0e8e43926e3c48d246137066e28dc709f2370291cc1c906be0b6c1c3523786be40f291ac07f08ad210e303836d04e60d8a41ac0e1012d1fc62ca85b48f7b0d2c36247ad84620cea09ac0fd02e904be09a8017025d063603987f10f7a01d40c6884303c21eb23f8c55f106a1fc4421523385b60e3a918c3c107f50fbe34485b687cf0f9c00d83eea45f1174257522d81c6025a915c3bb07d148a635e868f0b7d489e1eb845486af0dbc1ab522580e601dc8fa52238a561ada910c30f0cf1487e25e84f0a43b08e41a1521b8d2a16fc2de8053077a0fa290cc28706d1485e3128608a42b167430b52138a42481a908c317065921762d080288fe31fc442e920f80ea01e4906c56d0a81482e03a807923bd48263458358a40f1a7c35b5205861e0eba901c2db0719480626b86830d6d47fe0f48590a3fb1a042d951558b4245528fdc4990b110c2e17c830aa3f3192406251f7824e0d028fac2eb05451fc63f88842a3e304640c748578d5a1b7a405c23906751ffe14386188fe3202c42b86ad00ea01e403b86090c16188434386dd0a861fc441a87ff0abe47c28f9c59d0b7d47c68f287bca3df15dc36f47f180ea01dc1b6835706fa1fc2410c28706c5202e03a8079101620843de51eda0a2114a405c80b23ca1ffa42cc63b0ced202e35691ed0fe20df436f86dd0ad218ec42c880b00ea01e42a048218ac6157c41091df106947b6356807500f201dc1ab836d0dbe1b742b4863b0a822164405c83523ce157440551eb84160a3a8f3c07900e6479a8f4c3010751479e2518452a3cb01d403991e383ca06328f0c5970c15477e25d8542a1ab0b6c1af90d4a3bb1ab4371476580ba1d943b0907f2152002c12551db81be03121bbc35106ed40860e280ed225d1e2602d8789204204fa8ecc5a30c2d475e0208094a3ab0b5c33a848b0cb9474e0e3810302e947462a98fe8a39f1ab436e51cd82120c6c0ba51cb838e050a8e4c1b9027109ee14c820504f5471e33a84b4a28b16ac8a245d78ba2175c34d51c58b5a1a6a8e1c5612335470605f81fca37f0f141e1869aa11b01dc163908ca19701dc1638351219546f607390a4a1cf439c38e8248a23f03d488f871d027146ee8af83e8a373121c1fd51b78c8e1b6a8dac68f0d7d46ce03181cd018946c60e081fca1fb013c07d90fca35f073c0a151ad8ca21b6a8d5c59d0b7946a631d861aa2fb0b14103807700ba1c2c3a5917ca273018c89c51a78b2a16da8d2c0c30961468e29b8166a34307441c3519f86a206d40b0437b86f603128cec2d503a244c2809c1d12025466e096813501fe0cea8ccc6610cbe168c30e51978c7a03128cac05307d1452e0e680632295464e8af83eca3230afc2e586670c61404e1719012a31f167430e50c7a18e07b28bfd17f0235463607281fca31702d40598386a31336942e68db2a30f121c258518586320d4a8c1c3b907d1460601383eaa0530afc2e586672052092a8bfc7170e1d45de8bb8386a2fb09f41a78386a2f7083c1225005892a40128bcc0450ee145de17186daa2eb070c1d081fca2e71ab436d50c185c644b213dc2bd218209ea391c6d905c60e3a37cc36d073107ae07c81ab0df21bfc391873302c207ac8b8c34f07260e1a8b7c6f300d943ae0d58181005e43aa8b6c3b907d545ae1dc83eca2d301b48b3c6ef0e2e04ea8b2c74900d9458e84b8138a2c301dc14c820506e5457e1df83bd0d35420e0369083212545760e181fca2b70afc8acc0cd006e0a7c84f515781da12c28aac59f005144d625d911187a21352884d097027d440e39f901f027d43de07c813ea0ef017483b4373857a0dca84fc073213d42ce03990b2a0f7017483d475580ba1d5285ac0cb21694296021877084f301dc13c508585824212812c07922051e3624191088f170b2c888478988f642923c3c067226904ee0d6813a8f0b06b487b4783883e4092036c05900d9058603a8160810b01cc042427b80ee09ea0b1c07502c5059e03a8166810301cc040442b80f210aa1f9c05f07e5059603a8164849b0174126413f80b604fa09ec05b027904e602d8138885301e4214442d80f210b2041c07301051df6251845084fb01dc13e442f80f210ba009c78900251de63c487788e6f1e2439b47138f121c4a381c78b0e051b963c586e48ef71e2c3be47698f161da23aec75d0f0d1dde3ae877a8eeb1d743bb47738eea1e1239ac7830ee51cce3c187328dcf1e3437346e98f1a)) (q (ReplayFast.packedGroup 6 0x20f29a0c0612682102c640534180c231f49a0932918f520ae253882b0b114d0605e80b109624cfe2b085349057163c05e80b900ce018c28e852b0a3e20ac2898c950ab615fa3fec62100ce01942e485e30f5607a491087fc99ef345c2008cf6a6331ec435b90610d721a743d585fb26314cf62cd85bea6431a54347851698ff007400a8c7ea16b01d485a4fcf85961d0272bc6af1cad1f9605e80b100ce3f3c7e484b526421abc3f2533988ca12c23afc58f09d614d22f3c3b708f202f405c85c7264215fc29b875f07e5178e2f3868f0bc54cce05c80b103f939be737841b08063de2737cf6b081e3dca72ac4031edd129e03380612666129c66b84211ef120464088e6f030a357a408c1870302352a253c4a7082a107c999858f00ce018c4089339267639549978e4b02963b3a99dc0b9016206840fb53399022129c210933300ce018c99c81471cb14ce699984a70842019c70f533780ce018c71a81471bc14c4635793109023129c210841f0b1e1ae43d844a7893e163c253852b0a3e20442b0882a894f019c999806100ca32e40318c8b0936129c05c80b1266e32ac0fb81fd074233840dc82cb0f1632640ca819318ce31e403980f50dd54cde2c780672666018467e853500c6322c24f8d01082633ac9978c79028a1ec43cc85fb07be1ea299ac20326194cce2048407080a163c0308d130a6a018420384050812344c1fe84e919e94cc62b18534a65f13b429a53218d564c823afc75f0851422e0d9908aa65b02e400e856502ed4c8e25d84d4992b1ab472b4c6f98c631c462e818318dd318e9918c63030a3252991c187030231823cad10319ad163e75190170b1e1e5429980b9016207f400e801526464c7c9938145265204c41a4932b80ce018466b840719b94ca603380611902101c63c532780ce018c0308c93080e322a991c06700c610842048e5902963b7298fc06700c232cc2038caaa6270c241d75103881210547b54edb8812101c68a4ea38d524b42731c11709b939560338063081239540a58eda8b1f1aa42c786bc8fcb02f405c806700c61f942bf4e5780ce018c25e85168fcb130c28b47d599b60534643458f8b1e1e543f287d49bd305146434dbf9bd2052c0a88dbe9bd3376c0a38e329b83440c12547bb8aca1eea648cc8d028a31ea3f2c0bd017215fc29987e519221574010801507d23704991806700c6052c98f4dc180ce01846878cfb196310046774c91817a02c42ae84b08fcb02e427d80b125a207f23eec1471c851f5629986a90d7e1e5403080bd0162007400a87e50faa34343ee84b118ff159409647d5803a005464887d518fd324603380631cc6103c72b4c7f828e052c6f447dd80c6018464887dd19611f9605c80b1069607f23eec14518fd1f561a481308b1f1474989858f0d4a4b443ee81e90fa9163e2c780b901621a9496881fd017a019c0328061194232cc6568cab0b9a1f9499084b48b1f007400a9315069214cc09880b901621a9496881fd0a3a018c993858f1d464c4c0a581511b92103c6e04ea3803a005409880bd0162018c75184b1265238ec6f581470f294ca6033840f083611947674ea380ce01947518ed90b9a3ba2993c0bd0162018c010801526224c841f684b526264c8c992c14b02a2370a991ced108363ba22c7c8410f561ff40f4858ea643019c03286410bcd1c46388806ca63f394c98ec40f1cbd4c6e2b1856507d14c6698887a8a62f0df41d647f58f3a20640f487f4a62b1a9435f53138b121e92988c06700ca4c3e2cd85e4a61b0afc83d530b8d2a1a6410d530984064c1e166824aa60b006c0108027098213c2981d01907f54c0624a83fa9d473a842048ea2a5ff19342d185dea5fb1184380c3bb0879154e2a9817c84f30d4414d827902c2000c007870084f31cac394874b0dfe09e40028080a5f714ec0b35107837a0b3c8834701857a1c0287bc1b321ed4be602d81bb0e154bde26283c90d354bd60dc813ea5e71a6c978c4910c1e4bbe1e4843ea5db4bb49778873022e2612977c1130232239a976c89d127e045453552eb80fe0642974c6a50d794b9e32092e58d561b6a971c6a10d654b862fb838a89b30f5426c86870b6d4b7e1ea92dd8b2e16ca96dc68309ad4b661e985fb0b654b5e0e1924ea5ab4b1c3438604a5a71a7c35944d18d0e13442db52d186961afa967c59b0b794b362f792cb8b2a16ca915c5bf0b7a014c91552c9863e048c1a052c78ada14f2962c5990c094b0e11882b0a58308c41a152bf8ad2163295ecf311b2a0a6c7a350658d56419295dc36d0db934fe35486be9a774aec69f84491a754aee225844d1c9d4ae635386bea56f0edc38252b587ae16ca959c3d709a94ac6187867ea55f188436752ad879a17026e5cddb1b96060c69352ab82320cb2954c10f253d4a9e33792a58c421b72951c47d0c6a1dcc38552a18b2e16d294fc52124014a4e29192669cd7165c13a84270c15377625d8523022e135a6e6c4c30aee15626adcdcd252637740c28d5a9b9b3734735529d840e1b9294dc56d0a7d4a660c381811a9d4a5e2fb86b2a52b18ec33e4dcd9b9a061c6a352938302060c6944d65830a3592948c62b20d14a3e13a8352842f085c10c869aa51b1a6c10c8368a51701dc15e870aa51311e41db83f30ebe10ba259c0ef09654a1e23e83b70b9e0fca942c43f0aba) (q (ReplayFast.packedGroup 6 0x1d26068802f22d11cc60f581ed0bce054406880b90162019c0328063003a00540bf818703021cc478f8e531b4e3a4c0d6809302ea0a5c1a7879121720aac7808f3921f2080c16287488f23018c0338e5300ca3c7c3c887408e63179c0bf81ed08421cc40c380670f7236a263bd1672179210627483e88f7302c400a8095017200742ae81768f23019c00e82bf05960b147a5927d1e4d1cc60c080671d29129e0d690c686eb12743dc41eb83da179c0a880d1005e02f405c80b100ce0074258844706ea15942ae846502ee20440f5841b094e1bf43af8da8894f0544068849b805e45ba0f5c0bb0172019c0318d9d1c963a243af80f503d61bf47c4909723910dd605e80b108d212c20f6c06100ce018c64585e719ae0dd465581ad01ea051409c90970e621c7c376871918ee33ec06c849d03da05fc0c3849b18cd12762c284a689370364030806700c6322c0d680f5028a04e438f86ed203e019465c80b100ae005404982970936331442082ab094a12746678791057e1c2224dc0d900c2019c0318c8b035a03d40a28139212e1cc438c90b700ca32e405c801d00ee0b14103908921ca126c1a781ed02ea060464c4c7780c2019c65580bd016212c425a86650aca31dc01a803d18ce119c6754c77888e1bec030806700c6322c07a80651972015c3af8c6708ce33ac22e884119f233141da87fc908302c400a8093052e0194033806119720aac66782bf01ae0bba3afc1870ebd1ff603b82070dcd1d7e065808286eb019c0308063191603d405e80b10ebe0dd467d875b8aca12c21bad33307260184033806319160e8467081b900ca32e41d28ccf057e04fc38f875b06ea1b1c3af80db0ffa1bac3c580731932065463347fd80c2019c05e80b908ea11c467f8cf90a8e15fa3afc0b9016207da2f3c0bd0162019c03085e726c61d7c65e937909621ff463f8c788ffb02f405884b500ce0194031806108fe4dfc63b8cb7191233d499d81bb0b9a32a49c08ccd0cea178c67b87fd10814e062e682bf01ae1d941f9800d00224c329bfc0bd016212c4030840118fe32029bbc06700c24dda9bcc75f197a4de29bec06700c232a465683fd19554de6033806126f64de4675537b996233d41fe8d0ea6f333ec2098d00a6ef1f9466b537580ce019435785e499870afc661536980c6018464483fd191932c62038cb0a6970ff467a4cc3858a330a994cc890802324a65ed34b26d2106c65e936300ce4ca470f534ba6d2106c20a8cbd2695431e0a590c700d94dce377806ca6e30a7c0425369997a1d7c033936926d73ec42108fb4a6d3019c3af8cbd26c6383c994c0bd016212c463fc4eb18fd32f665e840f08061d7c0318e192652052c7285329a6763b5a65ec5e70ebe100c204840f265206ec23f93691f7e1e3c033806500ae3c749b08f530cea178c65e8fc4a6d31d7c2018409081e02f405884b51f7d4ca60318e508ebf4d8c05e80b1004200549b5875f07d213b49948409081e12c4713532980c2008400a83e909da02f40589329096231ea3afc75f26c64da49b8936b26e6103c2328e26a6e701842328c7aa6e34dac0308409080e32029b5c06700c220ac9b593439c364d0c63c536f8eea15ba9b6c20304914dae3af936326d3179c2b48021003a005427683ed02620ce42df8e0380ce018c34a868f0a3520ae05e80b126711d7e9b1806709d24da4415875f1c054da603084e90ebe31d2415c021002a4d8c27483e908ca102441553678d324d96349851aa6c7179c92fc56924bd4d8606982bf26bf1c0c84486ef000601b29aec40b082e33aa9adc4091c454d662048f7ea6af107c7ba4d0780ce01849a68d06a69f4d3c7d984231f694d3e20c934ea6ab100c207840d1f814d4e103907aa6a3087c198534d881a103c2048fd8a683172c98450a7858a429a72bcfcf1e4134460dc87409a0f40ac689806700c240ac2028d0e8ebf008400a875e997b173c3d54c6b9a020ffc67a484d997a33f2424cd05089a31aa415c40f1f05206675d84091d6d1d7e63f83e88bcf179c3af93408fcb33742008cd48bcf179c415858f1092395c42085f51099179e3f2882b0b1e212403088190a4a4d342f38cbd99e2100468945e79056163c42488190a4a01849a68d110fca019c010801507d2179c81586b88bcf111c03080bd016212d422c8d0700ca018465e8d130bce1734420534d9056163c42488190a4a1f9441ec40f0d711f96415858f1092019c03087e5107a2064292934d19fa3ecc9a7c41b1fa14d362c78534907b4d04275883ca697019c7e6483d8fca019c030883d19fa33ac20b884c907b1f9405e80b100ce20f47d984151f924d262b084b0907b108c42647e59056163c424934126921f9441e84990b1e2124033806110321494997934a8fcb20ac2c78849269a206429285350b1e21240338fd10fca17d4420534d90564d042c78849269220f627683df107a17ec4264c958d0a0cb2426c82b0b1e212464a838b10994d2605e80b100ce0184010801509620fa4276934d26924d1c67d534d817a02c42588021002a0fa4276806700c24d2e9a38cfca693019c0308782a68f4d1c20f84211fa14d1e7e484231f994d0e2108e1ea6834d0441580671c3e163c42485f526854d0605e80b126821024201840f1c4e4ce470c5345a2ce43e29a0c58f26814d0e2fd88412622) (ReplayFast.packedGroup 6 0x154e0e585529d43072c8e84e9d8c2240fa744c2d91fe139ce02582449cdf099433d4e618d0e150a728c07500ee4362727c2dd0189392e2cc860a9c83009c1294e358d260d8a6b2d2570d79357e2fb86b89aa30d2c98a4d118d4e4b42683c37d0db933de34b85e4998b06b465ec14b1f9d32de18d836499430a6484d4c8989220b74309865c990f125c0e886d90afd320e35684c30aee144263fc3d724d531de436852510f51e963d28d651ce531b62fc85f30bfa30e262fc40909352ede2cd85de907b20f4815484186d20aa481b4783907a343c3c18d12907b4d349a3482b97d20f5c5db4769805a1da22a9c10b0aa5207e38e813c8ffb080c3f2c2cb04911eee06e91d68f57249c49683d712511ea634d915f0f3b169c014479386d20e423c7c613250912de10884b68ed30324874806c8ebf042c2ab817c8eb7123c2aa857e8e6316a421a86168df700bc925465b8d5e177a32cc1cd071d179e1048252894f1964061865a86eb0a1c159411da1ea059a02bc5cf260d0056031811d00ae00541ba840d081e39821bac06300c2323c2058c92802b018c0308057023a00541ba8c830eb61d7a1bac40f00c61bec3ad8e3a802b015c08e801508061024207837500c6129c2328e50894f018c72f4375881e102403180bd016212c472f401580ae047405e80b1004200541ba84b11082129a1bac5e700ae018c030873118be061c08e856506ea323423293288e63018402b8063023a1d7c03080630e624ca23afd32719191d2637e873704451bee03184092639129e0319369080610247274057823a1bec2018409081e015c7df875b0bce1bec0a3878f023a103c20180570ebe03d405e80b100ca12d425885610a6a163c76b8f1d037611fc06884a721123d4c16686751f891bee02b875f0bce047437d8145017a02e405887490a6a158c2b081f709624df23a4c0bd01620184299858f26f615a424c84b11c064dd43a446fb80ae1d7c2f387690a6a163c37d85691c051da605c80b100c2007400a85630ac2156c0fb879302ee025463146fb80c214cc9ba879d0f5616f43d483d50bde33d224ec51d0d71015e24e875f023a179c37d8057028e13a4010801507da0fa4988874980ca01843a487690b9a32ec3ad8ca08ed3207c08a87ba8e930184687875b1965015e3af87490a66015c3af87490d760f3428e806700c61e742c7856924d91d263af851d26311bee3af851d0bce051498c85e7028a07543af805700ce018c01080150d76163c2b485330a360fa4261932d0df61d243b4449d8bce1f940a2849c8fcb1d7c08e84e90812008400a83e9017202c42b281f7263d1f762aa81768f6306b43f247498bce03d43a447a5830e06046a8475fa4be1e943af85e7028e163c3d847a5823a1d7c206883c8ebf179c3af814900ce018c28985690f4a163c29587b08ed3043c0308c63034e1e4a3afc76900c2179c3ee8caf023a02f405887fd1a261004678873118da1d7c22384b08ffb01846578d0b093b12743d247e581ae42223eec11d0eb6341a3b4c061023a179c0a28caf0ed233c41fe875b1a151da603085e7028a32bc05c80b10042005498d81f680af179c02b8061023a018c3b48c8708061024720882b0fb91da62f38057028e4ddc03080570bce051c41587e480af018402b87690fcb4cac66c476980c2015c08e882b0fc91d7e01a80f5035a1d7c8b186fc8e6302f4058873080af047405e80b100ce10242078057019239bc7c18d950e63119c25846fb80420054235884080af179c017806d023a103c20485e7005e02f405d80b100ce01940318057003e1bbc37887690df639bc7898e471f0603d4258844708b2119c7be8d9508f20edc21580850ffa180414b828f1e6107b607a813883d706ec09c411d80ce07b408e8e6f03da019c08e80bd01623de421093391ee904762f381ed023a1d6c0f58731028e31dc1d0933298ef1cc4033806518ee3c847e68f571f320afc06a8d1098ef019c03284211e3e3d547ca82bf01a63442398c06700c61cc23dcc2eb07391d6e05e80b901621b9e3ad81f689374dac20a841b1f990f3e12f85be83d70e94999411d83da179c03381eb1d6e1ee4758811d079e3b7403380bd016210842588ed8879f019c63b8edc823b019c0318e3501ea0194750810f266e00bc02b8021002a357c03980c918fe126c37e8083088e097c74e90f904061bc43739081079e047476784cd07d1126e0338d5f0192043c99b849a98ff019c6af80c900c638d40328ea1021e4cdc017817f102231fc76281b91f9d31fe00e80b902ea0d3c033927d1d5231fc14e825f1d3931fe03280671d42081c16280c922ca43923dcc5e700ce018c0f58e3501ea0194750810f03da4cdc05c801d217a0afc37790c90e2e472476287b902fe31fc6af881124fa05d4754834f248131fe2f381ed03d6019c3dc817f00c638d407a810f266e019475090bd0dde1c5c8e486f70dda0afc06980b1002a024c14b839905d931de210841b1db2119c76747b980ce018c71a80f5021e4cdc0328ea1217a1bc484086fb01a600bc08e84cd0f723b6463b8ecf08363b7263bc067004200541f4844708ce020c6af47b980ce108476e47319ca6108472c44a781ea31da0f5c1eb093a07b421087310bce034401784a700ce018c72c41eb83d607b42f3806300ce394c3c8c0f502a2)))) (q (q (ReplayFast.packedGroup 6 0x188c2c98c2d1662057c4d4460d97be26b43068b34964b09cc2128b2514824784603921718152c9671690e3205e09cc2128a4123c2301c304860b0c46164c6168c0286b3157409983591652256c1398a411cc22c9470b8b32965315740998b2906b139860af90d8978f38b433c867705a212141b84b29965226545e3811921b538b624882dd06e13136730860a86b315740998a4106b130b635585e89483290414a80c317071114548c3c91705290e16892709483086410585be86b309cc21291d7148647841ac8a4114f2057c49f4a43948629f44a1860d82be477a1b8c295004e1112099c27f270615740998371185a09cc2128c4d0c1a2a44716860b0d022fb2716cbf118af1a7c5f6c5fd0d692a465f7921717ed1836548902f04e610945f68bf50c1a3f745f34c4d9daa09fc9c1855d02660dc46168a9104e6109462b8eed189a182c2c986870a4a3b9a626ce2d205e418c7ee8c4ca0c71a849374eed9c5a2c7262bc273084a3bb458b92170c16270c2c986870d12046462b4fdd8b36196a776cc17138212ec08c84d70a4e247a76ac55d27060dc46168273084a3b545378a75242e29c276ac42504e64e0c099855d06e230b48b38ed51dda182c340852520c53bb67168aa09dcf13541e685bc9dab10941398c2d22ce38be54e8e2d8a4a481a6b3c1c7020605da62bc32f09b608749564c2d8d5a1b6c2488c89088a166c1e3938897070eec2de437182664e0c2ae8425170609cc1b84c05a3c2485c4d84a918922197a4cdd38509ad0dc65488371263a4d346028c2d13363fc48f089b09337485c4cd4c2d82324c9c9ba4c05a3c238b4622437186e22fb45f88bef25c22f721b8d34706e230144df89bd185a26aa602c11918ae14849338c1526d2301262bcc59270e304a1b8c37118ad2a465488a9d15362a3c54c8a8714de30b634f92969823325435a4bfba0a626125c1d26d22e6124436b8445078e0f249c449bb823226ca4c4c4c701f6146a411c59b26f918a60f28190895316542f585b286e34e1c608413382661244242846f018202dc2ae938b270640bc212844708c6117c616931f04e60dc498e934d23c24c6c7178c45170626c21b8c1fb04fe09cc14b8fdd248226ec5f68bd3178e26245ac88230ada07947738eed1daa359c25486290cd200e48598371073526ee13f82731fba49040fd89bb183a26845fd8e1787aa046425d84da937726ec70b938716c22e0e0f2851f24f926ee4dd8b83187a4e3c6085241982a26fc5f884bb0232135c28e93909fbb49048eb8fdd153930b609980c1016e30b29bbc30125f53f769c38a7c9c5f485c8f08e2da70e301a70bc995135615b425283d51f7930b6180834b03ee0eba612d3a117d92e1e7f18268826715742228025003604cc1dd83c927164e0c8b7902f04e61094231845b1d4616f49be8e2d1fba2e1c6128c1d17a626846188c2d0bf2189c08c8e2e970f34fc9bb81f921c22e1c70b939f094a389a9bec6a70bbd4dde1318265057138b6548937d269a478498e9217180e30dc4d6856d0c5604647164e17987a2fb460893771c2d4e8e354869aa743189c5f25377937604645f64b87a6ee2e1c4df81e51bc94e7e658849b18f14e76312862b17cd4e6e08c811710f94e661e380250d524e5e0a1851a9fbb2a6454e8a9714fa2a1c313856d094a3f729c5c6a50db6124422283c707924e2a9cac02906464e4e263869aa7231aa428886991fd24e4241ec6a5236d1e0e41e8782a7230e3c1b2538f8ada07941ea8ed4a71b046408b8868a7171a949c4c69b06b61b7a9c3c4bb258d4e1628e8510a7070c149c04f719ee2336a70bc56d07aa385a94dc4bb25354e0622d867ea6ff124433e4b31a3c2182459a862316612fae3118beaa6fb47846228c3b0c4618229bdc20b0b852a468f08a90a6f30c0415c5377894a315a9bad1e1188e485c62153718232135a548c609152a1894548536b87c609042e153698bee4b4a9b1c68906594d563139068a69f06fc062534da3c2307c90b8c22a68f30c460e8c2f25c230b299dd1e10c162f3c4ce868925554ce63108678a66f17d460d5333822e0464438532d846a170a306c62b0b321832995c1e526530dbc1cc53278a424c1e98384d6a63f08d42e2531da3c22f8c90b8bdea63747845be921716f14a5e2909296a6330f549355311846a16fa983c6870c154bee11a82b8a5ab078446552818232137293ec4a50b2149ee0f2818a90cb07a4432527185ba19e2936c6e10dbe1aac644525f8d4a1b7a92cc1e51711495e182867ea4a708cc15c524b890642ca924c3030571490654191e1150d475e53591e114dd474626b91cb8d160cb28b7c2dd0cbd0d6630586890b2e0d6452051698d3e28f28b3caa3153e485c54d516583ca164213cc2c104f1458e29786b8a23f13fc92c508d836a4232865c1b52195427e066909e86e701dc1b9478f89221e3a87ac5ed24e143ae1e992cca1d30174940457188ea15c2873c1d124911e260dd878886ef0b1c1bb50c78372447a842c2cb21cd40fe07490a498bf126462f502b806e4dc2658c40f196140969aa934e9fe3189496a4fcf836e4bea7e2c2d524f53df60a890ea9e97035c8424f3988f240923c6c1bd0f191d6e0e5875a8fbb072c3ee4f278bd61fc2789c2e124a51c8e0e887229d8b040c8e54eb1868a4872754c31b06c5) (ReplayFast.packedGroup 6 0x4e16212926f0a954846187860894874cf42f182550cf5206e521881b0232153c9088368a6770f247174a43948649be5489384a0a3166431586049487206c9a384250a9e0da434986971466290c71ac3d7190741f4310905108a12e8e35f8ba184b619e2521ca65271241f431085de84431cdc110481b83ae4e0c21f80270e8b290c147455780fe0a922a5c9d1151e297c1eb807f08a9078e025809483af15742af854b275e075c2a7836703c6155c41e843f00420c2c06287450569155e9d7938f071d078e05980c1087e006c04a926e83af2e842ae855f0a964d1c0eb92e725c244441b681e314e62e8c4c641e38aae320c0f1881b130d320e5ab881b8d42320c35b41e383c62b6a2abca491276414c53441d7974215742af854b275e155c9a3938f03ae2fc440d8bee83af15742af8ba10a964e3c9d78557268e075c4c7881b1319075e2ae855f1742152c9c78a2d03ae2e8e5ad81e317ad075e2af93af0aae4d1c0eb8b5d10371a7c71a86b6902f0b9433c41d78abe19942128c1d03ad078e0f28ba3073a0c5c17293910655075e0eb83170656087415982e5073a079456d41d7852e0d8c1b6839717460e645ec881710364cec5e7905d03ae078c15e907d090641ca197d39f065d47c618282b2974315742af9347174247c451b938b12b704644ad53a585ca0aca9c5cb1725ab320c90051f18abe2e8488892e723e24b544b9896912da148483052e38c4245ca96ac54b0abe2e8497091f106da4b9c60e92d512be0e5c17282b3043a3f9c2908954a5ab4e2c4a351f19742152c2ae911125ce109460e92d523e24e9457f51f182324a7c8f852d5a7564eb42908a33146a17b49714e358a3a38d25d0c55d0abe152c9c78ba09c6b4b54288838f1c692e8660e8ba0a75f02d406182f9087e0ad400d8094a71f0c249d445578d32155c1b44c1d860a4c9a5d1c1e506d20d8c0ae836d23c60e6c03d82e505692e862a5855d268e157c212938f174230744d08ba3150e0f5c8e5539f8d16136a5d0cba118424e7c5d34ba1a3e2267449e93a10a3a43d45d0899ea3e34eb408c8331065a087418b82b706d201ec0ae91f0a75b2a0c9cf8a58a71f157c9c78b170a424eb49d08942a75b14849b2920715394e3e2a5855d0abe10949c793a5135e4e7c4c053a5a74a2dec9cf8b4ea74b07949d5811924f606440ae807b06ce0ad41b693a4a7572a4c531939f87ae11549cf926aa7530acc15a867f04664e9e0718094a74b0b941cd538f8a42157c9c7936527431adc341869f0d723f9c26a85b113614e7e10e807b056d4e4610e82b2a71f1484730538b927e43d44a0538994b62974315907c8a9715742a583050c1210fc1e4922aa70b10fc9c1c48526ff124433b537586da0e5a9b2c119253d4ce610e832aa65b09c4983c7bb05712d2e548843e8c1312149bf454b8a9618245708273084a47822a5c6090a960c24139855d084a47845a58ad08c132c142a582730c114bce28e8ba08c130c242128608a2230df436f854f1c971a4c8194e2f890a10fa5d0c4c316612d2e1eb84511377126433f4609a67218222a5c2730aba4d1c2af84251696152c9738ba11c5e47844dd8bef21ea2f924ddd1e1162e4b9c64191e1240243d44dd4c838a3a320a717d2e7174238bc5ee84c30d5a4e148884e2f9c962c0a5d0d32d1742478454bd0f5152d152e352925f0db60d6c2a592f297432a3c7258a8c969709cc2ae9347084a130c5a58ba123c22e445e983d326c92e865ee8e4b17b6182c30486af0b261a04310851126fa147435b8be09697130c717827f04e615749a3855f084a2e849838b4aa3970464870d1cb09b52d2e8f083e7025e07e48708b4b07ae13725a5c97d16962e8c1ea93749743130c13f82730aba4d1c2af842517424c1e28e85110a261a4c32c854f06c92e861f3812f03f24bb45d0930716ee26ac60e83d126eb07946ef4ba183f225e45a48ba103ca475e6ef8de1080237aa888d375222230fc8eb89aaa223182c3439110a6eb2ec44bc91d782324802717c2730aba4d1c2af84251c5e152c35485110a3a475a9b2c49f08a1475e8eb9365150e250c5288a5f26d3079424f8590a6cb478452d92ed07a213729a6c5fb25a538be212855d04e64cb48eb93471c5e182430591e10c42164c2cc865b15194d1e1e0848d087d4cb654991e115354c9e11a82b288c70eec99641338266118c93752e19c6a1b7a96ad2e125a94c760ae8540a637188483e52e1839207349b28368a5ab0d8c1b38693038e146a956c369252f0d8c0e48176a4e30e3c1b1526f860a0ad2936ce510fd920de03a807323e1209e41b91df104d4906920882e904701cc03a8d571a96208c0c685c91aa94906905883a9dab02cc76a52178d5a1a6a1b8c0b5016e0dc28b4c1e503be24028b3c1e10b2142ce96a896a9fbb14ac29889009ddb03041c74ee783ca21da76ac177016e00942224e61a2d21ada70bc0c1028504ce2b28132985b008c012829501861112602c0bf01820dc25e3c1c907192ce6012801b026102f601080bc966713140144b298a221a5432d4b2582ba477a520c305057118369c38a88817b02f42224359a70e2a0a099c55d026609cc2128bc706b22c945948a410c192cc635785108c1b47843068c05242e31340af8b3896532c9471690e3205e09cc2128a4123c2183462686090c16)) (q (ReplayFast.packedGroup 6 0x4460eb84410222256e06086c9888640bc9cc453d8d920a3a088c11124de04440eb912a82672b7496a89d88223044405e8ab48223075c53c8111017a075c4ca8133132a109429e8621092219242228027051e1594970907d06da2fec5e7453da7062c92088c1d714f202f408881d7084a256c2cb853d16ba2d6c34f905116ae181431081d7205e2a3a29ecae51422109481789ab0b2e182c83e8273059214f45ec8a5d071514f6332834f0a7a15b4906905d02ba1dfe1b683668a7b18842e38a8f0d061dfc29e856b0c692a3e35786b70a3a2ca23bfc7810eb21dfc39286830d0a14f42a1832d220e451c1cc4a11978a2a4c5e649aba1ea2b7a4adc0bd15b91cae1e985b2822328b405ec1d714f204440eb80bd0e56497c41e8383070a110460580c48e57284458b81d7022228444d592e7151e40bc3958445078e159435685110a3a256c9004a8f951e2a5c54d4a119422075c53c4a1182224b9c2128a110d4a1b6c3108bf898170c449c04bf9a0fa18142cc8b02942328440eb8111135604cc39592e7084a2c94310856520fa43b44938b08964b111401380bd0dc21b6c1c183850d260a3c06285651daa0da2508c111084a43cc51949ab8222075c4cac4410e571ab48db468d833a0ada1acc3d7264504460eb811106b210944ca872b0d1926564df872b8aca47b2364c5a126f50fbe1f7832a8d1b26849c38994822304440eb91ed08b640bc33b867f1402124433184450d4e0f2435f825b0bc9183602983ec8223075c53c811089b7414454244cf8d422c4a194c3d10a3e4c8a0b0c56517390446962835903ae10940888161099e12ec19489ab0b2e41f48f082730a7a477c364815d234e1a32194c4bb0d3e4e1c57b859709b60ca490344cf95e61a7c306859709b6481c26783298d1a134c194926a8c1b484c5fc416182c2183425d869f270e2a0c2cb860b0d1a09cc18b8b2482c329dc9098a808223109451e8a11163e12ec332834f161641f48f084db0592044429e91df090606dc0b0872b0ee643d431a4a11980230646058a110a422a7610f8fe69447045c900435983ae29e4962835903ae109454e811914462bec9c38aee944731049a88a22953b109453e8a9d270e2a1a962c1d7026647b2937c30f270128560ae83669337008c1474931851e0d8a1acc1d714f24b14937813306b2075c498899a9417499c604493182321094977907d0c4218ac9a8902f084a24c49c1844507924df450a938714154bbe817842513564e0c22283c920a24bbc31093630c094bbe9be8c03270e306a4d5cc21270e30224cdd2c524de04cc1ac811903ae266c21289ab25c7087c98c52d5843e4a824cdd02f188e302c9c184bb088a0f1c354899aa58b0d6408c81d709b64b1424884451522249a962d21124df075c8f65223822a229a1acc1d723da0d64212907d0c42484622d867686b3075c2128358a3db4e0c2204b25964a0da28d3c31706d144ae9088440a2231a4c34b85de86b30d6453cca91270611121acca7906b22a52879d2e320f9075e2ae81d6a1db4b144d44e358a3a4ba25c7c3110cfd21762e285bf07c62172549c69f244526ce24c89b2951b0c3c1d44a5d8bf62f3a521c1e507392806876867e93ff43cc33f49e38d2e40da4e7c311018926ce1ce82e50cfd26ae08c893113d241441ea89e119061372498c3d509ba147c50c44db86620cb4345868509b616c435a4927823248042908af6902f14949a647ab862244aa2a5c1e503be226a0ebc55f24de152c0eb895088ab1a9436d41d783ae1154937854b15c2444421287ab16aa27b48f68b428f57109456e907d0c421b841b68817072d152e0eb84550abe4b9c2a587ab124e25f449889b313560f5c4a1c21f234d249e212855f12ae38d44a747ab8abe109449c89431c6a24fa2a5c45503ae152c4f181d708aa152c9a384250f56249c71a907d0c421b6c3528ad4924f2b349c489de8f57046496a454b884a152c97384250f564b9c4938e35151a2a4c2cc89cd8d4a1b6c3108604924f298c52d86a526361b6a3d5c7ab2712297487a8a5a8f57273487a89ce88ab157c3d5895124de075c3d5892714062e4403f842517ba0f4c22a4927a4de1eac0eb8425124e4e2c979842520a227fc56e821f20fa1884500807f08a6290c1534a01a68e2e3c5ca937d27064bba4ffd347084a27fc5028a0120fa1a9c31086772676177a9c5c9c914aa29ac8f6c07f20fa18848f64927924e4bcc34f89d9158e01fc22a86b7082e1ad2979cb97140e2f8c03f821f20fa114c153862114871264172867a924f2954535881b8b2e4b623d5c55f268e075c40d8a430f5625f4498892724de26aa493c21f07ae249c4de85b70d0e165426a89b3190714748a749278b7217b42db89b30d0e4bcc26a47aba4de075c2af881b14864d1c212938b0f561094493938512ad249e9a38425130225e44c1938320fa414421f862112f60f249be47ab884a249c49687ab19054e2e2af938b273e4e144d8905127424bcc4d4539f92f2087c9a893a12723134c935538b8abe249c71a892c94874d1c21289491246250c9c58a91087e12142488a4320a225029c5c4252716250a9c7c69325a14e2e49c893f270b0f5c8f08455053a31fa40dd26f03ae206c9c289e3884a278a9c4c07f07a211524f1c11913c64e2403f845507ae2c129c4d3511759) (q (ReplayFast.packedGroup 6 0xd1e05d856310be3054725834702ba4f5a60ac85f0636158c60a8c3314322dc4175933927ad217e18d906710be158c7018b9d1796305c5b284a3252623f22c1c3c30b054a4e29191fe90bf0c6c833885e868f0d1c98a485f8636158c949885f182a281242fd2930ac6217c70188ee90bf4a4c42f831b0ac630545ad82eb27c14a4e9498e0306522382949c31b04720d04087929290bf0c6c2b1885f182a2fca5cfc4c5242d217e18d8a8b1c06217c48f93c10a462e7c991533982ba4dd465b4451872e0db422893d2a633148c59251218a3a4fb2701c31b1829320e2478440982b0d244054b9f879a2d9e11c85c096a302cc919445182ba32da05dc4510aca2d441978a2b1d4602ea5a8cea3065e158c22384db01770c6c545856327aa05a40b58e0316a22d9c00f80ba96cf0fa411785c096a313145a840bb80524e2c05d838f1d512d463548e030d352a2e092824306811e661a486be89b71e645458a8714d229dc1e884272646320c26d47998f321e86223832926c629ba3ccca4b093e469c44c432fa7663a8c2af93b3065e159498c856325d21e643d0851d16a22b2424f85910b1207a42b4925f06da0e5c47d82eb11111e862b287a10aca4ba45cf815d10062acc28e8b670976415c26b8569022e497c1b68397110a0bac46f4b9fa77a4ce49ea4b67972612948d388d68f434ba428e8b6727ee14743d0932307a22d9a3d0cb91093e469c4754799982a4ecc1978563263215949f9816902d61e64974851d0f422d465a893cb09ba045c46347a1a4362b24974851d0d4a050c47183d109aa1374345811706561e8410e849f173e171499e8589200e4482471c8e3139b127c8d34799a7e605742b288030f322aca401c4271fda1504343856913991e669f9816925d214742b2880309764c8c26b83cd022e4f0c2de87992781200e40188d7173e12648d34c15a7660cbc98c856525d2147460a8b611736127c2c881e911f1305619793b30ac64c642b292e927e605a45b392e90a3a30549fbd13516b1305600a92e90a3a2e7c24c859103d244d44754b9f8cee19fc5008647139d2d9e28e8b910976135c08b88dc865f157c9d985630aca0cbc3bfc6a7259e4cf435f80530b360fa41dc82570bc90cbe2b28c152632158c9f9815d065e1dfc5cf8b67093e469c47f477f95ce4f4c56b432f8efe2b64197869710862bb2197c5bf0b7a08741e6832f022e22c29fac6930d7d1dfe3bf929b084e2b1a60ad3190ac615949f9815d27ea2fc45de832918294fd6570929b15dd48ce1b4923306c919be175866ea63315942b1855f27e6057457d8adb263212ec57453df843a4f7a9c7d38f278d4fce9de93c7267316fc18b9338a767157c2284b8d891e10fa5a9c9fd171a2d4c5ea84a10bfa0bac9d953f184e6181a9f7c5690b11278e8ef815d13c64fb61e69322a7d7188436d536394aa4b1c53a4e4b9c964d8a9f4c24f0bc94dee105937a944714a451153e78a7e4f962b486dea7c7235c9f0c1e907394f669ec8a58a7bb1ab498d53d9a26a29da228c56508a141160b481972089114622893d927ba4f8429083d127914f86564852126460f3483092cf159d11462b18adb15ca2b1c56c852b08a14f7e1e685c488a32b84213849f20c2114456f83cd259d4f76579832915a94f6e2098588a7b32bfc2928acb226a2ba29ebcba727722ffc7f68c2ea7ab4ef481b8a9b0032009c1f485c0a7a712ec7f653d18032009c1f453cf808e09aa9e6c42718994f2e1e88b44a7931adc34184d4a78f4ef481b85bea78b109c22853c3847617129e0c5a10b3e160a5e8c52b17a14efe3508ade97b314ac5ec50198a3e2bfa701c16b02d205bc2d0859f2032380c2c153bd8d2e168454d53bb8a562d4a9dccbff09762f5a9dbc52515b54ed69c38362a7174e2c2c153b38ce62f52267c69f099d4ec60b59036a75f01ec22b53ad88824eae247849108a94e8611c8340a73f16643118606a73317942ef82510cbd380e2bf8e02a71702ec14753898756097c1d64fa38a664ba2765d38706c93b1e25e92168b074e1c014816b153516062c08fa30b0e3b2a2c0c5830b023b1a7d3cec91f4216147d3538786420c8c0144e17a05e110470b851aa707392c98d538186fa0eaa9bdc2d1051d4d8e1be904906ce4d3616e86dca6770d8c74e869aa6370df436f531995d23fb456552f387be4bbe1dd843ea58f109c3bf52c58642168434d526f84ae1afa8f6c5fd0d71469e29691fe90871664315884320d128561398a14a28f07cc1d65051884e41427c2c4a71f0944ae2d0859b2605278e2de89e30b891dfe2b6920d258e057434386830c161b44139877ea20f1a2419550f386ca0da416d8658a1db0bac25285fd0ce5417603f862894870bac521503585d619c25f2ca0316b22e445f282eb094617c43394ed58b36170264ac53318b1310614f8330987b0eec2214c0b8bfa17ec61e4bfb8ada1b425fcc49f24692d2e2428b4a979b0f7c2de47a98d5e1ea25e2c5a10b792d5e2d3869a965301240708092964b07a42c54a9b86d240d41b24a79893e162205eca7923da158405e4a97883a105c2058fb0951f1a5c1b14a798ab602f252ec5fb0d6928462d0822b0b7d26ae64a86b6845b168411685be932b044c0c541d78d5e1a6a088c05107d502f605e8ae103ae29e408880bd084a4844310907d15b9) (ReplayFast.packedGroup 6 0x1b1c51987e10fc61adc7f386b90d021a8458181db06da4194173c5fd160d076e1cb839924c60ba4173829903b6181c951860a88a302ec582852101760c6c2af8aeb0976135c0878341206e05749e985651599058609980bb09b22c22099c13313ba04cc442845102c22bec518821f26a24e447f3488582c204cc442855f141211442b289f706b214a4445488588a20584099855f15f60c6c2b288e30a522212471c8e3159522164798a5f11b111460998ada82c304cc26c8bd70abe13642b288848267157c099816108a2292c4e289db0a423f9c99185b10d71292e09984510a4205842af8a4b0a421f2a525ca9d145d114626c89e709b204cc22884d90abe2bca506c64125ce19e48ce867688a32c5c52f856515a9058618d8451065e0582503c6b70d0216d2471c3d714ad0cbe2fd832e91930c6c46e83690d2a12dc2f0480f8ad2415a1ecc62110bd05860b08ea904e632dc0ae84d90abe1ab44718c1309764f9a0b0c55f09b20584507856513f2285444842a58af61b6a0b0c4d906da0a940b092de854b2e141cc81e9123505861b6855f0d5a165c2fc88c9072e0e6450382e505ce07a4305885f0c4211f448f85650cf61b6c24c856902c216c414f845711c1058663f926b054a058440783d9216a415a503c39707320a640f48c7f0aca2382464cb650aca297c5a74133817622244648ae1145a17ec09948c986362324228c37d08a123264648ea904e6157c5708ad923c2109c4e5c565158d238e35692a510bd23261b68ab5073207a4457488989b22b92228cea908a2082c8164885985e2ffc50c8a5f174d136644284d901762bda442c88509b22bea442c5650abe13642b18885141227dc44589fd0a4e0d62442cae915b6297c46c83d50f43149c99144d99d46136226dc21f1e4d136626c80bb0abe159426d87a11192221456692c7160922165d983290ac62f8a3d0cb7716fa2d249638b5e89b7159426c8a5109b622243d08885258e1aa447c88e315c12216568856d1396283444249cb8ada1aa44f789cb043e4b5493586bd0a3a4f6a4e5c8f926c51e8626c8b1909b2159452884db13961e844f78329140d1e8626d84d90aca29444e589ef0f42087c4fdc3d324d5272e5328bbd13f6087c93589ef07aa2e5a444c4d90aca136c44489cb258e23e42b18b58939727bc47c8b42911327bc47c8b5c89b729442b2855f13962b2426d89cd1111136e2af8aef0abe13642b28a5113962b2426d89ef8d52238e29986bc89b7238c63f821f09b5272e5258b4516c227bc10f8c7f1395297e213938494b3049c19e4a5789ba31fc087821d0681294635487988a7f1a0c29f4a498946164250ac52306b128360f4852d0b15280e29189f5822e4742369c56d0da64a6c303836d142927b608b8330938f189442f48dda51a2a6a26cc56509b1226625291a690bf165c303480380ce44b226cc6a501761364725931b02ba05bc2b485631006217c46e889911d5237642f851f14f1217e5d68b9b11ba2e4425d885e913314b453c480391322b1c4018ad89133147c82b8a791591136644c84d9017626ce2b18adc8fe317bc3f8489991322afc568849f234e22e244cc4d90b06271c4d989f5093e0f4c44c91a724d6087c2af88889133127c8d3855f113126ce4d98ab313970f4c935821f0ac627b24e3c9cb138e27d645689e38a5a07a44e8c58b0ad21be492f49cb9566271e24f83d3278913662c184d89367157c52548f98a3e1f2e1ea932289b302ec2af84d90f962adc464c8f5139a2e623e5c32914b6377446d44d991922adc3e58a7d0a3e23e45068117043e13623e5cac9093e469c44c87cb1111232625d88c907ae147c26a48c9897622b442fc52307aa13523e5c21f18fd160e1a493148a730f5c96e43478a2a145c249857e8177157c2b280ba865f148435c40bb81760d1c9d986a5065e4e3c1be931b209e125c00a9044865f02ec29c93b325d2147419785630f962a1c53b8a590b0629a23e5c0bb0a724ecc974851d065e158c3e58a5f14de44d453e47cb8a724ecc05d8347065e158c3e5885e912b0304258485f94aa292424f91a7112d1f2e974851d0f96292c44c91ff03d226ca3e5d2e910be14743e59323079a16f49e193c090bf4ba428e8583884e278a29cc31b278e066c9d0445186fa3aa43fa828e868f158c05d832f068e4ecc2288a691136149c9ec44519d46114452f89d11532294425190350c424ba422a851d27dd11462288a6714e22954251842714922724175877d0b0619cc20b88030a721622228c6a508a2295c4e58a7f1496128c81a86210c46115453d88258b363592228c4510652291c4e382eb073a07a444a4583a06a3fd4310856908a911461948a60868f0c6c833858315f6160c1a3856316a6160c5748583068e0c6c25d845104720d0408790dd11b111461a38583104a0c6c11c8341021e217c22890df1115217e86f88c888a30bac228482586362e949e9815d206e0d0408790df120d160e18d90670b051fd616e91ce8b070d1c18d8a8b0ac602ec3fa8b1510be280c4128b9116b24f04251903517ca188435585e10bbe1a6c12785828feb0d1c2b187f510be2b623face030ac630543fa89f516860bac9f147f586362a2c2b1842704722ad44ec856305d61df41e6839d0b821fd49e04e038ac62b8c60ac34710bf0c6c11c92a90681))))) (q (q (q (ReplayFast.packedGroup 6 0x4fbe0a3814519654fb631d9214a7d70c2433c50778ffe0a1c5474377836a0dda716c6131c5940ae066902a84ef09dc83b48258d4e20929f4c73f0dea01b4002824aa7cf01d484553e3808a4162620cc4107394f86182823104e10bde18382f701894f6e0388c74a7b3014481d812ca7af1a9436d82e324bd4f5611a933ca78f1aac32b86dc941b283483253c380a20fa29e0c31f06793b962248ee4a77b03b486953b78dba0b740998367021205da1cdc2eb073547e632391f8897712ec08a84d6a71f0b5c93c538987020dfc06249ff93fe19da5e9c5250a562f4a997c04d00a2069a96ac0b5016e197a895c6191d1217a2010c021201608e42df86950d2e1a3c2cf8a8b06824cbc090912b0a2100862b28020909b409442652a384ca1e0a93fc3f90c86196a91ec3e3278500860108235060a17142df82b90d2e1a3c026856323753a1606e80969c0f167c1ee85bc84f3033413c4c858b8a16fc2cf83e8978305440a28c848da30f949e140218ac6381c9c78021259e1b449db47a98e4a1bc2368c0210b8a0c3c10e8e07271e4b3c5cd855f0f524a8c26786d096bf176434d4a8986de22a23d4cbc11fce28f2304c48509610086703855f2076486c01086091c064edc058933d047608ac19287a88043381c742855f2076486c91e83e9004e167c54883250b7e2a248dd821d0d3a2e6c5af903b07d2009c19280210f5249fa951d27f16bf1adc5af527fa40e1b4291ec2fd1c0e3a1400c823b008e4cf4129834d04d93a161878e03016a02cc0f983910759381e2b180bb0b3a16fc11d85bd2456187470390b124fe19fa703c0bb0b3a48ac90a863d0b7a16fc11d92a3017618749c483e90772008481d93610a6a3f8c1a68e071c0619fc074826e9c0f0d3c0bf831104c2446c0b481a7038a070496a8e451c0e336c91e8e8497374d345cd5389a0760c3c70181f3271243549b081a698270f9460951c1816a47029c9c1bf02f94d8602881309e8b070c0d34f2fa4ee0a5405a80c305ba3ca6258867a9deb00a40b58eca9bd313141e54dbf912a15fa121c2b705720be414a422f848608ba63acdbf194a37a463a4ef18c7218625a1c6af27252cb67448a7c95134b1c8f946d196862cb49b08a8906de1b426c9cf2f1e8a0a6c6c94d898afe1d6c6bfc1d106c935ae6b58f291b120a7477a4d6b9ad60a6414f8d7e9ad735ac14d8ef093ab0dbc4ea53bb85a20b5c30c538fa71e47ca71cc2d10519182630491f297832f0471c4895816622529dbce0317c7385c33c4b2d964e2f8c9918b2ca767014c2de4e3997ee4c8c60c4609a58e182471c539186360cf2304c63d0c1248529c7c59d24564b1a9c5c1c902f94e1613a90d8a6c70eec0144dc58776182421e4b5f97ee2d7c61a4c8f991e379c63e814b1b8938e6548843c995f0c2415c4bc197822f0a647ccaf191e054471c4caf828a051c6574e8d9da633c47a88e1522a63a325afcbc306523062368d3630ada2d7c36886850d464a3c6255375895619f29b1c9f9141e0ca45024a899512430c59743c7878e10f29b0ca8121862cb29a6c52b276d299e34c869714cd4ce61718662a5c7124c1fd52d58a3a144a963c59d242a187410590dc9033206465252a9a3724c0433d52a58c121102951c6392429380e33f8e030cf108be117904525452d865b08ac2a547048419e529387724112946c36f06324a3a909c0b501660e32902cfd31db63f6a89ac4070842335a27dc4f309f6083a896c5bf0d2e0cea86ec61d0c7e0a32865c5bf0d2e167c2d08341216b04840145045863a0c7c0144c1387ba304a816c4cf0d6d406650c851f14093fd606083fa89ef140c27b869a9c2f02d405b86629c07122c2584d65891212c260ac05d26c1304e0938c01a5920d0418e802897cb2ea42138c0097b3049c1a14b4396862dc25c8cb910a4a2f625f1cb2707a22c8a5e0c3d117ed2e6e80c8ae4973314949dd4b9197ee147c61a4b81971641845c04b779ec63d141ca8ebc96c30dbc5584b5f964e2cb45918329165d2d7624f8bc096b303fc080869a96a702dc06081fc968b16749884b43969e2d941948b5a9633041428b4ad1840e432a54ec4a10ce52a6624f83d10a3e3eea543c0890569118e36b869a86f7157c2b282870b3a187430c849108c610f21bcc37906f529f635785e094f70ee4288c517235e144253bc69f163929be05a80b3071d299e1e5938694c309bc8bc826894bf17bc6274a5d899e1aca52bc3452409294616a838e94971b4c19d4a09870a05a41b244518706192436e413387064d341b140bb88a202ec0998af682c3166430341338ac604cc0b0845101762a4c5f1852113ef481c58549c59906385a471d043075d23261fb85de91131abc34d879d8b4a1e72442c5a727d11f860b7836488a30584228869f14b911462b1845102662c0226cc56927d505862b1816088a3158c0b0845124261362369c229046e00a226cc16108a2481c29788ae88a30584099832f15cd0ba62fd86b883b70e3c17182df0bc5058605d84d9161213644f3888902c2136458b92e309b228ea0b0c4d915fe136409988890abe2c7c58b8af30b2e1b4c310862b25362c440ae86af119104ce09980bb15ee04cc05d81611c9605740b781db0d5a4c6c2b4905715d5076e05d813315b9058609980bb13be058405d813315ba114455d8b050a42) (ReplayFast.packedGroup 6 0x15946df4a01843a0dd24a1c5891462277457c8af707aa250a4e7ca3126660cc23b6c36f155105d608481748e4318fc33c416583d24ca2016c67f18ce00b4073941e805b19dc500867f0c720594016876d18ce323472c840f080e273c0e881cb19c6327429994b51976173416590f70e3e1c8483f8767214e092c66480110c260fcc23c8d04939f19dc33f863d140200544e74c8d9e3e05940168e57081e101c6464e579e3e05940168e570812324a78fc67f02ca13f43b64e59802a19dc33f8165005a395c2048e5919ce0c448094e5982ca00b472b840919ba005433b863d140219fc0b2802d24f2395c2048cb301b211cc188825b202a32fc0e5878b193d395e00a86770c7a280433f92791a1e3ba40688f83171e40540e781cb1cbe3a640a5825f1e0a00c48414c6782ca00b46338cb11ca63efc2018d0e9ca710249a54c678cfe0594016826518ce3e0c1fe8f7298cf10042038f6e8edb4a8c362416589f2142435e402d802a19dc31e8a010cfe273c0168fcd02ca340406a867f0352073c0e881c51cb23e6476e814b1ef2096c72b4165805a19fc1328f78805b19fc0b2802c8937104c7e4416581ce1dc413280471ed6104c7ba402d8f0600b467d841319d6163c33f8677140218f431c8cfb002a49e40b28caa87d348ac1f3416581b21804274943f296a33e465c8471093614dc2af855d0a920f9c64c91f3231e06ac02990b924ee0fa4633834f0762060c217876d02c9126e2bf8c87039e072c6708c8b0f163262016c0150cee18f4500867f24f218e42c7849b08423b6406884e9296a3c7c016857f190e06a40e78f95197a394a016d43f01a214dc2af855d0a9240ec1f38e9323e6463c0d58053217249dc6d3834f005a060c0b287270de601b40a8812d1c3550fe22f8547287d52d612a91f304a652ce00c802707d951b6686840f1f95163e31d946d08aa15a42c754b1897a075a6f3d33d04a609aa3d2c7a51bcd26ae08989aa9bdf0a7414d8deea95f0c1433c54ad843a0ac295bc40f0935374623c92b69a071734681481190223742937c59b0d4e1794937933c99ef1a4c67b54ab853234922d8cd1f0b6234aa2efc6ab0b46177a361c6a90d8552a6013802506492d5e3558b56a94f0aac16a836903920312a52d4a505064ed2a52c02902e63b2aa51c59d004a0a1c19187ff231e0da42488173087952861438375293f0adca4ec0e10129526e11882b2a93315dc8b9549781ca45e2a4ac893115e046443354938bda245aa48c203057e092a233c467222d523e1298266a91b133c35a548b8416505aa44c57b236d521e4d2811917ad52165f0851f18412f3e292852b179d520e48685f1122152062908529120551fe4c68117128d51f62908529120d51ee5f08bf30bd62fa2a3cc6490cf151de2f885f717b52f9e5ef85ed17cd51d69c78676a8e70fe428940af81b602baa38d3010a3551be2d18618a8db18ec33b8e850cf12a361a28a8ca70707140df9382a8d7168c3258618a74b09cc9d2546981120ae2a33c2db234151965ac8028a8c70df41d45461842e0a3a95dc6212575177e32585dea30300648c0545f8092026aa2ec21f2185283600a8a0ca8b703940fb4825904a11529c7c497271d5166356857d0dbd35fe0e58d7ea8af1aac32585e0a2b30e541609158803f009c00f8019276943ee87d90f8a8a317dc4d44e8588aa4674827404180823a12916c04b24593bc629093228fbb0a1c1b383630d2e04243ee861c9ceb168c7784d45a8a239d46a254558c724762a29c2dd277951460c38d449e1f3d742e68f0ea89f0b2c12648858d5e2214a158028a89b184c147544b894e197424b86dea89315b429f86cc9cdb4e2436f4d5d9cda06140c08d5c9cdb35240c38e6c9ba337446964de79a6637540c18de6a88f373c0c18dde9ba337840c18dd09a8b35640c08d449ceb06147344dd79bd634dc0c18dd69c8b061c0c28e748e9300dc14f874920551f563ea815702963912a22cb590255510e10b828ca883389c2048e1ea87f123c38054378a6e05da977c217207943ee87d82ec9b7b12149774c73802e50da5e0cdbd178231caa1ec05300520f74a18543b80ee01d46a140af858602ba3a3c20505321d1aa1ccd251a3e45846915437804a0faaa1ac027004a0c948af4fa7828a349a5b9c2bd05e5267e4cf887503d225b24d3c5f9136916062c08fa692eb010c098400d801a2356008907a90fb21f45b988d503c225d243ec87d134e077c485487d83d2079443e543385c2179aa18c05304894fd61a4823927ea0ceaa17c251018950b611c933ca85716941fb85e4940f17dc50354298d5a1b6c2bb9427891e10f2a12c6990d2614524fec9fd1116148444349fd8a5e14a44fe54238b461782a10c30f267a19fc33c85bf0b8a122c2ce86631c2e0b84135941f808e1dc2a0ec4c70a2d506e1b383ad037e4ef2a0cc3090759505e029936293a34ba428e89d0a82b018c765810300510a26144827f0175504e0df8174823f1c64840811ea25f03a403081d1225d504616c80c4a81f03dc0d58162a81b0a4414682190c2d502e0dd813ea81303a46b2540781c6121422e8095003610f26dec151029636f2a02c59d0c31500e31d8678a803128c2c653ff8c7618629f2c36d27c94ff62d187fea7f7087413553f98c2610fa9fbc4031f7d4fce26185770a35)) (q (ReplayFast.packedGroup 6 0x34c87c8423081e347c6998d2d0bce176c69c8501059e3462a75c06d01aa106c2078d311a56401c69654bd838206fc68c90931a3552ae0e881c50de634723b1c7350ec54dce699926102ae070468e424da6e6093469b5373890653a469a81cf24c109369b98d21059a172ca558d19029634740df81c5248e34d4126873f203e502aa55c1c11a3a055ca718d32a6e7016403481a9059e4dcca558d191a52071c0e08d1b1a3a01d406887031a4e1d34a5e54e98902120c69694e589f234d2a71c40f0a0234b2167c2cf03863474a71814b2613403462e42cfa01a317416780751a3606fc68e814b29c90b3e62e8d29059e4c240a58d271a3a096c0e28d251a6e34d4069866709061b2c97c8773081e106c21086351a5a34ac69885c7200d4c2662e8d29059e539468e81bf038a346c69a848329d200c468f82552612034c69254e9838a34d424182cf00b606a483780d329cf531469254e58de634daa71d00d03a234d424181c91a363174068937327cd1bcea6286f31a72349487dcc5d1a520e5416080d12846347c87d82991a463faca70c40f1a591bce62e80d11a52531469286671e961d44a1186f321f2347aa62c25b1a4d52f612d8d25072a52ee33382f2a61301d40d490a1a6124282a55c1c3039a072468e8d191a3603440a593e6a6e7030405980b918ba028416482cf0586348c6948d2525ae07340e48d1d1a32491c0a58255268a347a8c8c059059a172c83d8703000a4dca2a3c067018a493c15d82df05aa348c6908d25040e151c12580d30e861d7421091911a62180ca5e8d2ea61300c41b8514d81d644e23c0c781201b097469347819a6e03946909309229a52ec6968781201a45e4691801b0056347c2d88207295552ee8a68d2b080234daa55d3010b8e429c39d86e91a4e088c13294aaa613453469b8d2b26124db620b8d32a61334e49b68d2b1a6e34842e580e5292e347c2d893090802104c3a18d2d1a621ddc24385ff09621ac499f536d9a6e199ca6850f7a37e0fea860c41b07f60ee46954781892a039403092d705ba34a40629139059606fc68c8d1b21ee1c7c83f936d29b5151e2e685cb1a5a430469c40db9a7219a423b80db0b8e0aec06187811a32016c0dc8dc11a420b642ea8d2325161dcc31886350c061b2c6978d350a8e49326e0c1b900b630bc85486eb0e7a5362617c009001637023abc66901b60aec16f82db1a42348ca5d8d1f214e1d5ca62478187ee1e025e9c2bb05a634841038b9184961c7487b462d9a721204241847d1a5a34d469784f91a6651bc27c9347205e15842bb914f172218b45e98c2f0a3e2fbaa5fc0770bb634b402f8d37018e02dc05980b529c2317407480e5225234c468e8d2508e619ac15e829920e606c469a94bf080a34caa70c5db209545c60a581431a31439615e829921f645c4872504b9a5a14262078d3683df019c0f743719a4e095c68f41ef86be154c24981d1249e07bc697855506e214240be8615209507be24981d1249e07bc2c3c4f91a6511c6300829483df031c02d847100f21c24399814d0b0e07bc1c99238a9bb207ca6e94df8b9634daa6ed30929b752e468f54d9801e092a894c0612251447615f82c51a4a4474691523ba2be48eaa5fc1ad297d535e27e8d32a9ab173469b54d3a992496a897c47f225e34d2a68cd25299f099469354cd8b9a092aa65c4071a6d532620483fd18ba453469554c78922184c2a78440a98b0a6417754c3880234aa9a9c07726a5530669192391a3552fe27e8d18a9771024a5d4dbd88b236f2897c473225e34c2148c6670b960afc91b807700ea002c6918d1b2052092c1af82db052e1d0c148875d0c0218c291bc2bf00ba41ec38590730402081c3b982971a4618c491b903d0c020d6c54d54bd891a019c33385cb057e493c6918207214e40a43a182990eba347c3188601268e1164695841b29773174a5cc2631a4d52de68c94b58a1634d23a0cd1924c21d02a38d1751a4d508e12b8d26a73713f4699840b1a6d45d69cd8d1d228204140818d1b036e06d469a8d29206213f48ba8d2d1a66101492d539b83563b1468d534b80ae34b23c0c2cf08ee0fec28585010b8e34d469986cb037a18d42b887350f014a8e2e783b309020fca8dbc0c523f246dc244867ca4f30c4433f80e904e149969328cf108123eea932c3fd0806342a720c5db05c2125472083faa44712f4a384dcb860a526a6a2cd451b95431655d836f15552ab655e836f1559420e27f84f50d3527564eb89d513d14066282850904253dae2f38270939f273c45f414f9d7a32940a78e329e3f006412949fd96c22c7a4e4c0d12189248e4fe901891e3395c47848878a1e1a6a43fc87f110e24a408b8922910f044c08a89c890ff221c431811910fd32369328e1298cf319c710844d1a61319e22784491a5d30e608b8a5a905720ac61c4a898d4e18e4a11494186d207241b1487590ea261c08b8940939f2a2445549438d521afc1a4858f005a1aa44a186bd18ce0874646851d093215a44e74e57a736488c4a449cf8b12273a4a1c02d0d52395c33c86bd1cb20ae48f98639191a1afc28e84990ad20d244a14e5981c611a46b24e578b1e00b4244867501de35942ae845b0afe185c30d86970b5635fc1828e389b7f1a5c3088792991b00b44f786a9093215a435e851d0b122b6a633c4890abe) (q (ReplayFast.packedGroup 6 0xd449a990a702ce11e439d85371a5e42dc222860104f91d663bb861103ad0dde012876321a63ffc0818d1b015a34840828107003a0014062909b0ea61d641b6802315a21ddc3318d230d8e0dda568c05d0c02143434d861115a1434e3b18fff0206346c03a80a1036a02b4690805d004a0414083801d000a031484d870d0ede1d4c394836d01e6008c69a90d31a5e14ec7e783511a461ddc30886010d3610bc1db850f1a59434e68d928500ba18043098ad195a2348a84dd09b1a6a11fc23d8d2d1a5e09361268886a137142c69684731a62426c23c8d2ea137434c25692f10a1a1a6a3a9c7631ffe040c68d81b5015a348402e8075020e041405080250e12426c69a875308e642162858d2c8ea7009408281070ec6040c68d81b500ea02840568d2100ba3ffc384801d000a11bc062909b1a6a1d4c39f836d004634c492d91311a3a34941ca82f30cca421469684791a5e434c2e390a71a46184c3bb50d38cba198430786d50d35426e23f8d2d210b175c9804fff803a001406380b9018a122c69847638206346c0568d21003a001469c8fff018e02e40628d31090e12242428d2d1a6a34bc29d87628f1b18043bb8d228ec74a1c3b1878c9fff34e40818d1b036a02b4690805d00ea02847ff8b5f0e1242a439a8761210a34b42e788d591aa0fca842c1031a3606d4012850b0a0234d469986cb0ae246e46984fff8d5e171c69c81031a3606d41b680ad1a42041c08280a100461a6c2d187771a464d4c5afc1050206120c2408d35206234b23bbc365052902b608381050046094c0568d2d0de717542ee869a8a1310bc238c34f08e102b6806850918b9028615d801d000a02b43798d3900460284129864d018a34dc3bb8d2d080e34c4074881f881e31723bbc0a10eee1bcc69c477780463c4a379c6f3014102b605080ad1a721bce16194e6815b02b424a82cd9a5a122c01f40ad81420aec00e8023000a031405682951a460af469282cd297e0dc2166c3110cb902b615d801d0142009400b8023270e131c12980a98ba62d7a050c0a1057603cc0128017003a008c0028d21059a0b2c15f82c51a7234a46928d230ba234c43798fc5018a44a468e8c5d0eee0d3c9c3835f1a3602a414788410616347c918865d1a6a02b408384cb1a3211140a58d2f21f21ea47e740ad8bae07ba054cd21058a348c1658d290eee0d7c012801d002e4e1c1668d39004618440548d35098e4e54286810c815334841628d23059a34e43098d2f059634a43bb835f1a360d3c15f8d250de600747e28d1d0ba234c405680a901e6161429d8fcf26de1cb23bbcd21057e349400282bb0de60b2c694801d018a0b146918023207a0c1c1c346f39a420b3469c84951a5a007401f85d1859a34e4002848b223916c636b86110d3515be36d868f0c2d093624882258c1e4a120f7c4091a5904e63c08d1d092a035c2e383fb077204e206bc2bf01ae06b4101824b0e7e41fc39a84f91a6a11d497c858526a601e46918d2f0c2640bc29b856e83d70b5c869413d9a4601dc14c907281b334dc06c83b91a5613e49b640d98926018400292e309f234cc06c8d211a6e107469880e9285d03660f580d91a62124c3c08d1d000a04f415d82bf2252349209ed2e30b8e142c68c81ad027a34a405c935327ce348c0f78d1a83d7036469887811a3a142c68c81ad0a0a4b8c2e38061000a11dc69c85d7027a34a480986d905c60e440379386827b207ca2740d98f023474249850b1a3206b497185c700c2001407480d91a72031409e82dd0e3e348c0d4d07f214d03663c08d1d1a3206b4a6e400581b231740028d3101661dc402381399a56104c69b40d9800a34c406ac4211a6d02e606a80d903d500fea658d30800b00fc6928005299e317201fc0c1016612d40028c5d297219940028c5d226e34dc2d881391a42347c10182e504d2001462e87811a3a035c15f8d37016634ac01f84011a5a1dc400d8fff0b8e092c39d87430e7a1ba43bb8751044a17fc17983270d620e4c1a640a3a03e04ea002cd370272348405180d11a3a07040df81c31a32346c69480b9297a421438f901f000a41fc37a94eb0b8e513a05cc0a301a6349406080b3049a471c69c40a3a9c204e469086f31a6a028c0d4909b1a5e01e405c93730ba234a4874873d2322140468c51918596092400786ea8ba3070c0e68d1d0296346205cd09b1a5e01e409c8d210de634d405181a90172464469c84231a66513420d90f900da34ac68f802b000a0ee480386af09ea171c2e8869b20f64c349c382c51a4a49dc691544d8272348402e81a9018202cc3779283057e471c6925309883634aa8d1c2170529028e05186f31a6a11ec697909b883634ac22c88948de704e469081a9039e07440e28d190de634a265ec295088a0d3c8d146f3997a347209cc1390de634743c08c5d049a34e469b84211a62106c2078d2b1a5a176c80346f3a61204e40a593731a32538c69b4139a9ce04e4167c0d701a607ae68e878118b904e6a7681a9017e349c12e825718ba34dc68f8059059e52ac37b8d350dda04e469482c1250634bc0f58d19038234741ca8ca1213652ec69182971a720844a2641eb9a4e097409c8d37295634d4a7687170de634740df924703d504e6a768717035207340e48d19248e04e2a76c6ef059e4c22a5dc2c329750b3e69b94e7017e) (ReplayFast.packedGroup 6 0x2b600b80d91a6202b47fe8c5c815b02b469280d91a62009426383fb002234640798005020e13e469a81bb027e407c0a6814b1a3a496c373414d859e171c0088d1901424fa469086f30bb6042469c8d1b09064f9a083cd33084634da06cc0111a32041c69a84f91a66036420f8c5c81b31e0406c814d1a390dde69a824d89f2077620f8d32820f02e401283fb0b8e131c0088d19014203cc0dd84750dd601d46178d1b1a42042437940ad802234640798025015a0b4c16a82d11a4234a469183fb0b8e4bd4081c71d214d02b60028787225234c406a8c5c80af5314690403f8e4e1cf41038248802302840798025020604140838d1b00ea00fc0ee80111a720b5c17182dd05c234946948d231a420b3c1a8805d00ae34b42858d35049a34bc7e7847b211d015e01f80111a720b8469082dd1a46081c050805729aa092a02bc03f002234e41708d2100ba040c68d82e31a520b746918351040e0b5c69282cf03ba030c03a80a101e6009439d873d216e1c94854827d02ce11e43008056802300fc0088d2505a20b4c6918d21015a1cec1bb85c7214d0dde056873b007e004469282d31a420b446918207269600fc0088d2505a634840818d1b05aa34a41688d2306a204141b586212062477469a8d370d96172c59f40ad8206346c01f80111a4a0b5469482d11a460d441698d21040e077406180a101e6009485b872504fa059c300860300af14dc2228d2e8023015c69680111a4200fc061802504a20fea02bc0111a42015c62e80590206346c01f82df1a520b6469182cf03ba02d403a80a101e60014240870b211a1bb40bf80ad07260e540fa8d1c815b0b3ca5d8d3680af040c68d803f0022348416f8d2905b2348c1a88d290f0234741ca82cf0e8e096468f4011859e07740818d1b00ea02b469a848300223174a6f82cf266a536a008c1dd00ba040c68d8075014242a43b0870b20fe089469685cf0022015a112cd370a02108c69940ad96be017416781dd007e040c68d807501421c2c376907f044a34a40568c5d0f0234747a586671a6d089616d8d23040e015c84241dd8206346c0db81ab1a6a34743c08c5d015b142c696840d29ad00fe0818d1b076a34b401f81b7296900fe00e8005007e03141128d1d24b6077469c914d1a4a19a423b80c706ee34a40568d210206346c03a842b246d08960ee8d3916be040c68d81ab0856089469781dd1a720074002803f018a031c0568d2100ba01d405080f3004a008c384870b0e521dcc1db93530c6e348c3008cbc8857077469c80ad29be34821dbc1031a3606ac0568d2103ba34e436394df015a348402e81031a3601d4050801d000a00fc06280c70e121ca41da8d2d044a34bc1bb8d29020e0414079802526a6348c1c8834f02ce14dc2228615110d0ed60ee8d39003a001401f80c5018e02b469081031a3601d405085cf0902534c68e81ab0eca2352008c01107e508960ee8d39003a001401f80c5018e02b4690805d0206346c03a80a101e6008c23e82250d8e0ed469685cf29a634740d587090e164e6c9a987290ee634d46918fcf08e218da1dac2250d8e077469c847d003a001401f80c5018e02b4690805d0206346c03a8105014240c469a81b7076908960ee8d3908fa0074002803f018a031c1bb8d29015a348402e81031a3601d408280a101e60edc6969031072234d41a781b7211e3f3a0eec00506ee34a40818107020a089421581dd1b7e1a6a0eec225007e10b43308665000a040c082810706ee34a421581dd1a5e007406280c71a3602840798391071e0d3c1c990431a4a0bcc3a787251f9e143469a442d800a040c082810706ee34a421581dd1a5e08942eb83b71a590776307861303ba1a6a215c225007e0ddc6948107020a009499c85d71a5a0edc9428d2e876f0074002803f018a031c1bb8d29015a34840818d1b014203cc23c83b7273634d21dbc05d00ea06dc384872907220d3c7e74225803a001401f80c5018e0ddc69480ad1a4201740818d1b00ea041c08280a1004a1b1c36b86d90d3634d40db82251a5e11ec1dac53b0e121cd42b941dd8dae1e4a01fc0ad1a4207741da8d23040e11bc0818d1b00ea028401f8d2d0926125469a8d39036e537c83d403f807e07741da8d2308de02dc1bb8d29015a34840818d1b0142121c8a584891a5a34e469a85cf036e4d4a0eec3771a5202b40818107000a02e47ff8d31091212142ac81dd18ba034c0688d251a3a0e8c38d41dd9a3602e469884851a5e122469a853b090e34e43c081a70bc61e0468e8d21017234c42438d2d0b9e264c0ee88f6876b51c400b83b5091a12146968d31016e10243b88c5c876b040c68d8075014211bc0568d2100ba1c24394870d0ede142407980231a5e0ed414a834f1f9e34d4249939b1a590ed66978d3908de01d4050805d0e1a1dbc38587730c0248541da853b1a6a124c2448d2d1a62173c1db8631094210aa1dac46f004a005c217842d076a111c1f58d2a8a1311bc0798023092a125c2488d2d1a6a34bc29d8fcf076e14221bbc0ad1a4201740818d1b00ea041405080f300460db40da87631ffe1d4c394837708de125424b84910e1a34b469a8d2f0ede14ec7e783b706a21e3421743778ea61ca43b18fff0206346c1b680ad1a42041c082802306ee171c2eb8d2d0eee1d646914777836a02840798025040e)))) (q (q (ReplayFast.packedGroup 6 0x34e20a6c00501b234b4033813f08de00740818d21057e0b3c05c8c5d013e02b40558d29249e18b209fc1391a6a00740818d21057e0b3c05c8c5d013e02b40558d2901b234b40339012827300740818d21057e0b3c05c8c5d013e02b40558d2901b234b4033800508ea120c23d8d311a7234bc1719098815b11bc06c8d2d00ce0014a748d39015a34d423a847b1a6234bc84c8dc70c8a12d2056c0d90159040e081811d81ae34c2081c10305b2348c1708d39003a0b3c05c8c5d1a6e199ca118d1f04f618043018d2f1b7a4c22083d33f1ac9040e08180d91a59040e06b8d3100ca001489940d99a6e02e440f405780ae349a06bcd370172108462e4057a2ea06ec68c401d9a4a007469b403fa2e2347200ec057003a00142e585cd1a7234b416b8802803b02e462e801d00ce538200ec01d1a7202e400280d9020634842f180d722360314691803f05aa01dc8538d290e7a02e462e84231a6613e4a7490e91a69040e06c80b918ba001488a83f929c1036605c8c5d01ae538405c90c118b9035e05c8c5d000a030c2078d2d0f0e035a00ec0b918ba001400e80d7884234c205cd4d12972040c69c8061017234c4074800501ae121c0628d1f01b234dc33382bb059e1e0468e85cb0406092c814873d05321d446918f4b05b634a2081c061017234c4074800501ae121c06282cf05ca1e0468e82e105ba0b8c6908d231a520e54a5c8d1f287209dc3a340d79a5a02e46988d37226e530a05cc0d91a6e02e468c84071a5a140406b40b99a6e02e42038d2c81731e0468e81ad057e017469b866b059e02e40818d33020e1c2c3768f4b1a52349c14882631a7204e468f410788ea5392081c41d1a6d02e669b80b901af107469940b980f234bc24683c100ea346c03b8d23014e1e0468e82bf059e018400684f91b8e408c27a85c727c6370468f8d2901ae041a056c4f91a5902ae68c81b90e8102862ce85c2807f00fc62e409f801a00140a1403f81a234741678d25017234c40028d27074a1c6a00ec0ef03d5004600a800500220b5c89840119a3a317469287851a42004462e814b21f634da008cd1d18ba1e1469080110db200743ad8d2f08f234b42ed901904a5007600286d90022491c68d801d069e0e4200ec0ab190e14dc08e813a80230b843c28d20801b00940568d2d007e346c084810b001a11bc240847f08f234e469a8d2f0aaa1114307869b0daa1d6a006c03f1a36004468c80a101e6007400281031a6a027c0068d39029a125c062813f1a62496c89d80e91a3a349462e814b0f6104fe04f81031a6a06cc0b68d21015a34b40088d19014204fc68e81ad02cd04fe05694c91a5900360568d2d02da34842e781031a6a027c0d980111a32028400e800d035a34743c0902118ba1024698409f82da34840568d2d0022346405082cd013e0b4c69c85cf1b8234a416a82db1a4a348c3ab90a71a621d0c3b39287254634bc7fd8d2a813f05b469080ad1a5a004468c80f3013e0b3c69282d705a204fc69c8d230e3e173c0d442d38022346405080f305c60b746948d230372449a166c1031a6a00fc68d80111a32028407985551a5e01e416682d31a720b8c69481b90dd50b4e166803f1a36040c69a85551a5e14dc0b68d21015a34b40088d190142173c6e092891a52180c16d8d22859b040c69a80111a3203cc04f82cf1a4a0b5c168813f1a72348c38c876b06a105b616682d91a4601dc05082d31a4a0b3c0088d1900b60b7c69481b92152425c079816d1a3a422409d8fa704ba31721a8c03f1a3602b469685370aaa3ce4697416d8f02317416682df05c202d40818d35007e346c0568d2d201210240b68d31239e4002166c3b5020634d40d980111a3200740028d312042122468e80c5035a03a462e814b020634d401f8d1b015a34b40088d19014203cc8448079080634bc69585551ff506ce00e8005018e02e406284891a61041e97290d48207040c0838d2082070b3469280ad1a5a0d4469c85cf0366004468c80f305a2348c081940a836710ac0d94351859a34940088d190376028407982d71ffe1bac0a6c03f1a360094011807700f2348c0a68d2e859b0b3c0d9c0111a3206ec0568d2d0142059ea6a800c829b1244309829502e61112006c765001a0fca01fc03f085a34e40088d1900ea02b469680a1003a001416b8fff029a031489480eb01de317468e8d31029611cc845414d885a34e405682cc807f349401f81071a4202b469680111a32007400281b31a5205342378473225e059c062414d9a4a0b3c0a641b3807e0b3c0838d21002234643c580ad1a5a004468c801d000a11bc23980c51a6203a40b3d25b18ba1e1468e403f859e10b469c81071a42004468c81b3015a34b405080f3004a001406182e305ba34a46918351007e05340b3847f08f214dc69a8d2f088a194c868442d885e3494167842c885f10bc0568d2d020e34842e780111a320b445e98d22885f02b469681071a42173c215842d815a34b424080111a3206cc0508075020e34842e78754885702b469680111a3203cc00e8005018e02e40628d310912121469a87891a5d0ede1698252876b02b4a658d2c820f041c69b414d8022346403a81b301e602843754107815a34b4693825d103d03668068d20815b004468c80a101e602b42378493091a121c69a8d2f1a6206ec03c80b90dd5) (ReplayFast.packedGroup 6 0x18fc8cb413ba08a0d0209cc5c1023b1a5c1a041038b4a232206dc5250d710366012801b0255035606a8115022e251206ac98b022629c205cd48117a1003e0078d8b1ada0a646c140b19382044c54f40af9c8638140a38cd88147499420a8cfc813f1f540a7408387ba0f942778c0080af0a1c30e403f886e1872019c23d02520d0200ec2e3248500462308c3c800f11d4067844b0a76058c39687290ede1bfc21480070105003e0078f2b053a3bda007c29f05363bca006c1c91e89002616b86750629001622e80988007000c69094c50172317469280052095000e001801d0162174408e400580060af469182c31a720afc7f58d208007007400480030022496a001c0090172015c00e80f1001a34bc68e800f1a5a027c68c8c5d000a348400186ef0e2e42446e385c729b204ea006c09f1a3202e423e847b0019000e68e80051a42027c68c80b918ba052c02b801d01e200240078d2d018e01b401980031a56401c2e380a327d100161b8809f1a3202e462e814b00ae349400e80c7016a001487c86ef0dee432437680af1a46328401f8d28815f1bdc37686ef0ef6015c6928009001e34b400e80c71fc63fac2e38d391a6e199ca5d82ef1e960e4c14b8d2914de12dc36386010c5d015e004801d01de34c4008c00f1a5a02e462e847506ed003e04f8d19003a02e4239848108fe34c492d800d9a72004469a4009801e3484004809f1a32007405a80b918ba0014006814b1a4e347412b83a1070e02b402b94d31a5902b618d834080af02b4004800f1a42003402b801d013e346405c8c5d029634740758d251a4e0e8453782571a3e496c0638059069a115469b8feb0cd604f2056c00d003a027c68c80b918ba052c68e925b015e498202bc0b918ba027c68c801d0296347492d81ef003a496c04f80ad1a31003602b800c807f0814872400d8012003c690800d003a031c05c90a118b90036006800500ee01e403a8d231a5e346c1af854f02f9003e0078d1f04061ce40078d1f01723174018809f1a320074063806d0296347406a925a801f027c68c801d016202e462e800d001e052c68e925b082a34ac01f907f01b201dc03c8d23291634ba06cc0b918ba007404f8d190296347492d9261018e4be469a80af89f207ba01fc01d013e346405c8c5d001e052c68e925b082a34ac02982490172317420a8d2b003a02c40068201005210241dc8d2c801f002404f8d19003a031c05c8c5d00b200fc1c9800f0dde1bd405787331a3a06b44e4870301af01d40c7400f803a031c05c8c5d00da015c000800e815f0e84693403f801200fc02b800e815b06ec69a80b9049a317202bc01d013e34640d68d1d24b606ec69a80b918ba532420f85871a59003e0078d25013e346405c8c1518b9003e0048d27073e003c01fc07700ea5302007c09f1a3200740758d1d035a031c05c8c5d00b24d7a004c01d018e02e462e8059013e346469481b9001242a439e9097007e3484124800f25e900fe04f8d191a5206e405c8c5d00b2007406380090e061bbc0198d2b007e00ac0188d1f0412007405880b918ba003401483b9209500fe04f8d191a5206e405c8c5d00b200740638009001a0014837917100ad00ce05c8c5d006600fa004c01d0162003403b80790002002c6918d2f0012347c10594171a5600fc37790910492508c690403f803a031c05c8c5d001a001420a806d24b600fa055c73f203e4bd2004c01d0012015e68e80d724b5002605c8c5d0012027c68c801d018e052c9a2401d81b234b400e80ab0926015c69a40ab815e34a400e80ab01b234b403380b918ba001406d8d19037634d480980ad1a71036e09c8d3101b234b405c8c5d0a020772057c01d01b204fc696401d827234c405c8c5d003a1054695401d81b234b41dc80af1a4604e469880d91a5a019c00e800502060fec92780c51a520b7406d41038172317402c801d059e040c69082bf01b234b42468d2f092634d4941874d027234c424a8d390cd20bcc1c980c3000a053469481670d8e0e3a0b3c01d0206348415f82cf0172317402c80ab01b234b42468d2f00f21c343ae8775027234c424a8d390cd241cc14b84931a6a030c0578d230ae218cc699860109ea13fca30414d803a040c69082bf059e02e462e805901b234b42468d2f092634d4941874d027234c424a8d390cd20bcc1c98f4b16a63472057c1391a6202ac06c8d2d003a040c69082bf017231741678059000a01dc10393532516171c3a58773082a34ac1dc8dc726020fec6978d390186180c33480af04fa18cc1c9836f22fa34a209cc0ab01b234b4033801d0206348415f80b918ba0b3c0028487027234dc06282dd1a4605349a985c70836401c695414d827203646968067090e001406282e3029904e669b81391a5e01e469c80d91a5a121c055801d0206348415f80b918ba0b3c00285cb0a8e1d540a6cd29027f06e40de94b6827303646968dc70b8e040c06c8d2d003a34e409c8d290156348415f80b918ba0b3c6e082251a3104e606c8d2d090e02ac05c8c5d000a02b62a38d36815703646968067003a040c69082bf01723174167800508de027c05680ab24c234a49278d23027234c409f814d1a72401c695803300da1bbc69b90910b96429a09cc1391a6a00740818d21057e0b3c05c8c5d013e02b40558d2901b234b403384772026)) (q (ReplayFast.packedGroup 6 0xafc36981b31d060ec47968075040e1b94a66803d1191032619e831f068605fc9c88e05064e336402c802f0192390c05780f502361c3c38a86f500da1bec04e80151e8649dc12a8f2d1e2223c436940c99d8a0cf418f8e05114a4e440318e051d0603dc03a802f00b20cf418f8343041a05fc193811b0e1e1c4406480d31b223d0c025825524ee00a47888f2d11e30ec494e47119c0a0c9c017817f1d0603dc388811a91a3364419e831f0d261a641a1817f2722381419388f111a2069c8a08e4291e336449c88e05064e05fc1a1833d0d321a4c4688e4311ab157c0e348d184c23d0c4678145292e3aea467c0f5019a00d408d870f0e261c5c37e808105363cb497791c91ec123267ba80671edd22960a8814303823aea2b8c0ef096915ae2b8856a913701dc0398d7a912f0a1ca0248878d462fea43ac32910d5216e28e926690a7148c25d481f903e14b42938a68903f226c28f889690370f549654803839605e23fac6ad07721c941fd47d580f652b23e2d02b213a42b23d8c1c328b118c62fd86308f2b39146b481811aa91e360f4905527ca162a37cc6f90dbd1e2e248843c8f1308d418285c50cfe119c15c478185c60e32158c7bb05611dee72b88f1131e044c53a4777a5c64c823bac75d12951dce113823300511d763ae894c8edf084c19286f28ed3060c3b4476b82be26523b3c9af0bf227023b2d05f17951d8e3b1947f022a044c539476391de21ec08c88a4816302c448f47618d2e29f23aec36f12c1115e1e8849f0a3e13742c8818708ad1d666f593ef1c751d5e619852317e51d565d4898326ca2e5a3a9cb79166a0594622474f8c2a1a6a3a5ca63022626023a3c63316da26840ef89048e87241c46881e510f11d06619925913811cfe7f1825305c2501239cc18126511cd68628b0a8e6718eca4c472d86de0d52394c6930d32468a392c57b24b91c7e34b86930d32085c871910b0bc11c76084817a8ba303b42e8407d8ac601f213cc4071ca507f60e281fc836b06d413c455581de155215ec0610579040e3578102801303bc00447198b46515a386c6af2855067e0c0940e80cb0194a084095833e02520dfc193037d1c2e35694888e1301cca1d41c7838e41d2233c0e308cd1c0e1c193b68dff082c79746f7891e3622376c37f0fe91bae30b861d092a393a373cf6b04dd1b5602790588d030afca66466b803600940a180b30ee1118602683bb08c20faa334c1c9249d18de16e861323d5028e0519265081a10141ff8cee8147028c31b8419082233ea31bcfb1083e33aa051c0a31f6518d63ca8f748c6718cc0f081e912dd18ce77388ce8c631acc34092d88c5f14ac93e44d9894a19b426c85888c5b078493e46278d4e4cf412b930e8c1717e47f2422184421bf22e8c48b0039028e0518fc88b0f0c04993457385be3f8c1b1402d805a27fa2b8c571189e18ac62a45718c4a189c625456b98a6316c3118c588aab122c8e345478c964762286c5a30b4e0a52285c1050649142630e861705ba198224ed4750cfd0dc62768370890352a48df447d8a2e03ec28844798516086a23bc05109da40ec098426784ce0b7e16f825288eb07241c7447383be417a238c59525690eae1d586de88bb0df41d5931a885f188433492bf0dc510b688385b488570f5426e442987aa0f4c5c943f38226045c4b2412b81b216b4820801902550ed69c4945923f10eae1d583a9271e1b72033c06725250e7e677844b19d90dde69d8e4c86e3014459c83ec86a30064011812c85b30b7c8d042d38046009c9e8885d07d90b3e09281210f390b360289192859321d416481150232227a164c8e9022629b215ec0e525ad0aee35586de853b45dc36f4291839a0b7c1c3427d80f23742080c101166509ee14394a306f64ab213bd07126720d8a126c23f1801092e07e817683b301249d341bf81fa06fc0bb409581be012404a407d8ab6158403e81d9049a092c21385331831092e2b0807d049a092c27484eb0ab614742998c351242127c13b827b204e11048ab8e211f6e044c1e98aa31d62311a13dcc351242078413e827b088109f661a892103c2378c76f8113095e295c551427b818202dc8178443090a009400d8de51da23b640bb80950ee2100c6314277986a45945c5424d8a662f0a0eccc9500fb092c2b0807d18622ef4126891c80fb092c274856100fa09dc24e85fb03b22eca13bc55b084e23fc2ad856117ca093628e849f22cd01f6125807d0ac22b5a0ecc5f50b7a166c5dc407d8ab613a428e81d9093e01f42c881e111fd07660ec82e9184507669679061185501f62ad84e90ac2147424f916504ee17f42fa807d0bf6164c34385bd049a2df46228c3b24420c3c48a86430cfe380c95281e122ae038c6b0407d893e09dc2fa85fd25b2114c039807f00fa164430581d90b1218142b582c90c6a1d7438687c510b64f54429427788a6093434186b2849b16440c18fec849726fc12585331385092e2b089830496206c4d8424b89d2171410e851d047225242998fe71385020e0418138849321f40fc8ebc847b18ec8e742258c3a0adc24892fc83df31b40ee81eb8bf617d461b41dd98da310c2d78c6d14bd06ce013828d05260b7439841a9850e0ada0c7c4a30cd905b68f980532355059e1198a4082c70494056414f8c761b720a6c2fd28f104fe184867e827b) (q (ReplayFast.packedGroup 6 0x378ea2586dc9ba314bc6af4dbf824636f625e88889b1f0bd418180c49b1b1dc413541f5816e03040fa4c698af603121d1c48b08d9032e1d180ca90933b4c7728ee0889f36f4227844b08923632227cf6d089e363a1cfc39f109211242278c689b7b36447bd844d1edd362e9c5945902f93626093939092930c6c4a44d7ba86a0faa6b6c24f26151b8e7f990790dc535a67fa90869ac7073428d4d3b84da34ec1344d4d8cba1b8a69dc0e70ee134e61a883409a6f0df48a381858e16061269acea102ee0c8c99d4d3381c20262273c7330acd005600a84e69a6300549a744ab802a12aa265c0150995132600a84c8876b00541da46d5802a1b52065c01501951dce00a877280b7005402d46eb802a1baa2e8c0150ba119a600a8668875700541d5445d802a117224ec01509391eae00a87aa849b0054126413b802a04ea169c01505a5040600a81008f3b00543ce4889802a2222167c015059d020e00a8082827b005409e4185802a0612697c015213134b600a923a9a570054a0b401d802a0072694c015236d349e00a94a69a4b0054a524d23802a4552690c0152729347e00a8e6c9a3b00547424d1b802a50f2442c0151109346600a945299fb00549da42f7802a0bda65ec0152711328600a93bc992b00548fc4c6d802a506a62fc0151de9299e00a8a6698bb00548654c5b802a4d8a117c015045d0de600a8378987b00548224c13802a304a471c01511c51b4e00a86d2986f00549c34c31802a3b2a42ec01510b930be00a911a985700549274c23802a3f12185c0150615306600a91da982b00548104c0b802a404a600c01523392f9600a913a97a700548984bd1802a410a5dec01520292ee600a8ff6818b00540624029802a00a2260c01509812ece31d828717651be62b486f897671a4436d4ba98b522e7a5cbca410ffd2e4e16d814e97174d1c2ac4b7d8226436a294c5290d712de6282944296db0a5488582db0db92d7e31d92110add2cfe2d1912a9673087c2164b3381220ada568d1fd0d69264e16d940d078e4bba348d1a913264ffa2b7c0150c7619dca01856f0c2e4674347814e8aa3177c28c8546878f1a441e3855123592a7e0e6829c951f14749914a738ca21152536c3d7095129a67e18fb90a763a3a52fc6970e461862525c287151e015a520c0152289272632593fc937f005452549b1802a08a436985a9099526561c186530db9264e2d49426931f18ec91049838c964b92344c5770a290d4e35582bb0db60db431083530d12181a4b2c015024a42d21cfc39f18c9252e29b843c929308c48fb4945847247ca48ec11721c1241604882b88fc30c6c3f048ff8d320cf247bc69b06c2510a478c30f03dd23562fc8c3284f309e468793f71f9923462b58fac919f185c30e82dd2885232616d872884f3317c13c8d00895712ac88748258c962092148c623052219b2301cfad1f3e180c79a46d5a58a4e52273cb5909ce1b52452c6ad0fea145a451c5a1041216fa1dac6ad08a2473c33b86790db60e148984185876a4e248e74181830206140c18de48303000c0c08d628f53438c1594791981630fc2fc8c548eef4cf41f6449b8802126a397cfc11fa20ff47ec472780e601e46a645518aa2123c1e347159842311c6218c3f1fe23022265c69b0993132c264802886ef34ec1bb8d3d089e396a389ceef1dba173c75246e580ae12443ff419f833e1ea437247118b560a1430c470f850e0ad237dc49127f11bd60b984cb02191bc68088a7c8c0b07241ae8174876302cc06084b48523112430241b58eee4042030c061008651920d6c4c30a2906ae0f78f86832b4e441c4411b819a458206ec0d510f2046445140c99bde000a040cf411b6e0a6c7ac406398a6316c2f58c4680b70e249c392328027381402d93910102474c741806306860cf418f80c91e8642e493b82551b223cb47888035030a081c02e801307621b4a009c0f700ea004c393919f01b9032619e831f0102032406ed0cf1ec1032619e831f0686381402d93910102474c74192c1019236440c281b51e5a49d405f8142810302041a182310191032e36e938f0dbd02061a182311c0a032c721939101023d0c93b82551e5a3c4406e9273218e3d8206ec261015d02067028d91006a032c721805b27220c9c1728081041649d481e80bf02363a0c0c28195075203720cac0f522fe424a08dc05b239a0cf2040cd911c0a032c02d9391064e3cb404081851d06504c084833c81bb433405740818536033470280351c8603d404086fd0e26046ca4b80ae8193016c02580c90125032e7028e431d76016c9c8832706860cf434c86930196364402580c90462024a065c1ad028a03d401a81870196046c39780dd0e261bf40408297119e0e5a06ec0f502361c3c38b91c88193016c06f8ebb1c0a037466c8151005e03847a180c727220c9c0648e4323a63a0c07b81810356046c397871507260e5437a8f61217a0a4478840c981be037475d8e050f22336202dc34300b6525c064405b80b61bbc1a182311c0a3aec372819519b11b9601780d102a201b202dc17f27223814193805b1d761b9466c802f01a2054403686f12102046c07a80f71c86235474146e5868608c40cac8d10aca010202dd091068608dc118833d063e4e4470280c900c2450412c826111a2390c7888f831e8601040ca805b01ea) (ReplayFast.packedGroup 6 0x41ee8258cbc9def1e7477b4dbf863636fc9c850758b4a2e7a2f4c3f70bd141c62618888a0df01f41c5506d846e01441a150618cae1b4c1a1505b87ee32c282cc7232675412e29590458a6222ca821c38507060312736ce6d20390aee1c28d7f057540c69a68cbd80fa1ae2628d1cf0af632f2622c24f206124b63dc892c906b31142f68c50855f0abc41a503da92624424dac9b50be25142818c283043535b66b684c0a05f0df415d502b8f7649a24dac9b50bda26b2810caf715ba28cc9b289568c4b189461d4d6d850635b280fcae30bee2b72600cc010db50bc61ca82f0996f0e240fc81d2851332dc7548169051203120ebc2cf03ad3f3e02781a69ecb073436f4f5f8afa45ca290ca830a4229aa740c6a1160538067408f5f19a63d947598e011f7314ec0cf4f9f811a059a589c3051b963f8c11890008f531ea413541718646131c0a0817102192ab65568b1291c71c2c0c280b303e6238a7b5cf2d02ed3b9ea2c8c95239d2b3e35b86830d424efc7738ace9e5b0e14a2c4ee7a5662c0a758ca8b04723172753c0b90bda2f3a69ccb0b0bda2c4a47ac55b11e91bd619186f49a6f0c3c69ac27104de179c1708678826b18140e4813506792fe6609823704522fe2675c025098a1442658c699063e1442609c33b0686049461e4bf992ca30f419e4bcd83a207342894ba584ea3a9a23ac31b203a2e9423a9036974b0c6c80e91eb06c52c3618e8d38955f19e41d48f2d0cfd28d644a8ca093c331742df8697151525666e58231060a089e7f18227057101f603e895913c208e49648f6a80fb27842fa895900fa1ac45cd8adf202a402a4f0c5f50bf601f4581495980fa17d42fe8b0f146a158c4ac807d0f122aba4acca3500fa17d44ac8af9161a27842b08acf093e01fc22984270ab62bb2598c3091a6d2c567cf82b295a7241415c808d190928d603e85f5017217d403e8aaf146a17d403e8adf1fce4f7c9e44aaf8bea17ec5814a77829a094a4f2c0df056925865308e0286a7072c69a407d92c24f544b08fb90b362f3403e85fd17f201f42fe8afd00fa27944b08fb90b362f342fe8353017629da53cc23918263f3a53bcac115a64da44ae49e592c23ee42cd8bcd00fa17f44f280bb14ee105c20e852b142e2cc45d24a7780fa17f44f280bb14ee1aac1be931b1c961b740e585771a6927964b08fb914f23f3c758906707ba0c7432b43539f7217f403e89610b362f3453b8b1513ca2b4c1a98aae94ef29dc35b4bf9882e10742958a17174a158c598d235134529e603e8fb90bfa158c598435394f209d42b4835296632c544f28a3912ba2abc9c2815f0ab62bc24b0c07d0bf60b9a205c40b19c101f64b093d500f9298607182b480fb258403e823112c201f47dc92c914c20c6c0198dbc94c3258403e83051b960ae4871822780e209aa0b2d2b7196233ac2098cfa80fb05944b0807d1f722cc4a5789610466089c7dc84bd0d5e0c1450686b1069a298401285a507ee14442b08bf89a4b44d466c840f1ee92fe62ad92a509d20f2a530c4bd0d5e30dc05485d714c202cc5378d25282a43447954b31860a0ae42b08ee70cfd078e07181e282cb17ec506816500fb258409f93eb0c860c247dc855b141a2fe480f85611c0622548ab80e30afe50641138233056a0d6c26085d716621474903807ca03f25847dc8bf90ac625849f58645027e0c247dc822704660a5415a80e322852fe69f58643027e32bc071934895af109c13a807f1af9258680f933d0472407c7dc8961083a108c28e92cf07ca381c2cd8bcd267a283435784bd0daa156ca58820f064a04141a380b3112a380c130825f19b1258680f8fb9259e0f342cd8bcd0d622834010920715ae2c044b08bf913d1059655d8af7161622d40b28aaaa03f28342fd901395ee2a4c5854fb9a03e3ee42fe8ae29f734d34809933d0472404c506933d203e08747dc501f8a4a404c9679015879a4f22809c5fb179e17f42fd8b07202617ec385864125ce15a42be87ab0cf612642c48af6975f0f445d75013a026405280cc6d3015940562fd8b0aa02717ec5e79206a01b190c1fc85e2a0034c1c1354fff8f563f927fec2d704dd3fdea02918f1fdb194421e4feb96b204b27f2c4ab0cfd2a869038aa09f9f08e47e74bd5a8fa2f5429788ec9fa3284411d80289f9f170409c859f0b42195a126c6570499318e408840f080e318c63d4fc9881e101c63d4fc59a4616f27dcd2071fce29d2481c99f03be0794481478183921e027d3c89520b53e7e0f182b49edb119c33d4f6b8b8a16fc1f28d229e9700a46918f4587b616f242ec5c507b621727a1c59f03693d068208b589e7317ec99b4f358afe434424486769e5f1eac1354f2d8ba20eba795c4bd0a353c46a06861a9def130434d4ef58abe474c89f4ef3816602dc2bf4ee781c6380a772c6390ced3b8614182b29dbf300433b46578252195a769c6950baa146a765c053279d195e09180288cab195c32a80c4975729245d54a13a4c6284a752c5fd183d2a569038a9483af04040eb4e85898a2222736c237206e4e4472dc0fd0259395e0f08a489ca7168ca584e4f8c724882726c1c320da07da326c3452581123632692ff091a4762722c2170525264e31d8993029d38ee352814d1c7619fa348c2db0d2138ee2568d289c431ab48f74def8d5a1e324c9c9930d21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ec19e501b8a6a464c8a48101190e4dd480d517f874e34941a2913b20ce3e1e0f7853517363e1a89dc31f0d261a648594d258d5e0e9c1a2913b045208dc8bf8d25067945fe35781010a6a11f289dc6af068a0cec692c699063e42ca326c34506760c7413c82fb11090e9e2b08255868a34fc8bf84af074e0bec12a8d250c9a44ea8cec4571865466629a919b00364b8c1fd9145a28a1452692cd25068a4664114823716760ee48bf8cdaa33309541d382fb22770d14442486b82ca21ac3c14d25868a45fc2578d24910b0cec136831d04a509568bf84af068a09541fb88850c9a0d141a193c322ed221687c94b1063e0c748304255a2fe12bc12a942d07ce059212ac3a7068a43e4a58831f063a418400d913b04aa221289dc34521f252c43578cb122fe12bc1a1902789da18d2326c23907ce45da1d3c3a722fe1932726c3f70c6919361d582390bd314d45cd8de087570d1413843a7a2fe12bc1a2919d068608a41d583a704f10eae81383ae874f0d0c11b833d187a0fdc18f8693045219349c883a71d12094408181651a56156c2f483ab233117a664390cf1e550e9e19e8c3d063e1a5c3499391068612f42f48e4d1a56156c89d83ab074e233c887865ea27730f418f90cf227539361fb855b1bd20ea422083af0c9639328ced19d068a0cdc138519d824604a41a2833b1b7a465e1148278a2ff0c3c8bf5193a29214d4289506da0da019a8c8d3471cea371a8bfc345075e409c8ab867ea2fb45249e08142a23f447c1f651778a6a105a4e2c9c5004a110a435c4ed27b103de43588d91b6e3ba40c38e26800f03dc0034d698b7e4cf46b451758a5a14c44d251719f4210547c750258772408a684c53b1a11372677484091db91d663ac815102963722635d08302c910663c19183082f10647e08423082e1074677484d909a40949ae8c6aa25f45c48978403082a3e528b8cf8d19be10247c4516187f6059263bcc770a4e14c44c651558b463232708c379214537862578e109b9f204463784031aba000c6f081831b9d38461f38fc0991b2d0c742802883db371c9809214823f051c07a811f03d9319e6338c8d1c2137866ef84031bc14536278841fa2da1e0a20ccfc1083e10642088d0e883f33d420f8fbe9ad31a5434b868f0b3e3b4c1a08d6908f945160609086a28700941f6513b8d2617a41fb8c871e55449ea4b9126a26b0edc1384ea981760a2c75441398b8204e42d0859f12c93f067e091350826105468951359a16106c7ec51338ac644c62b283e699274fbc64944bf8d3212fc32b8340a25f33841fe8ce2a25741b41dd8b3a99b712bc66a4cd792be2bfc3168b1a91bf335c66d48d991be241c25088d89eef247c2fc89129a0712bc3c14b3b987a2cea46fc49f094a237a47fc8ff09e133061f383ed07761cc401285a90c3a0b74146812d272115561d885551a5e476265ccd03197217246604a999fc22efc5f98a99186521ae43c8a9d10d5336e7bb935919b544a65208618a24f42fc1a14fc19f823eec2108cf08c1301441f6445b88b61822681c5cb1a053c862018f20a1ab0cec18e82669e1b435475d4e2f88b638ba785cf0b08063c3288fc3b90f054476012801b0259446e8cd8342a21f02d405f81f6a1b70c6c2654f7985524dea7b9c4870ae109e613782df075105960b2827884cf099c1d44f6f8be617e45814c6ba04a31aa66acf6f1ee610842098cd49ee7337420a8f729cab45e43b88129068534966928f788c6b18d486d8e5519b1335e8878cd9080a335a887c40d26ad441e619852d123d440e1ef84ae9ef333747c184091ef1138618d939121f2138287dc697079543e634b85a50b4e2cee32b833c943f2cec50f50e9931a23bc3168bd6986b248461a81e11385439613a8a04a1c7127c5df50dba2060ff466a470781861c1a86ac4151d69434e16b865c9edf3e0c66c841b1edd1386270869aa137426c1a1468787aa135434385b28f331a9c3cc4739935a057c603472da5b61aca217c72d0e72436a170c2e10db9063e0f29053031e0e741b6842ea19b2e6c35c468989861ab434450cb861651a406248c98d26442c46486dca1931eac33e50c783b20ae2862c321050643061b4894104953b8601383050ee63b8249ec1df127927c60f089f0a17b166ca5850b783be25c285ac3f7216714d428850a987ba30f21f9d38d07e623125c3d3d5046a2e1c1594f458d4222da476d041242d03767a0812c81ab037406a88ec98d315f46344c5d81120312545ce2b1a2605447754865951631722a5c54b10c925361ef85c4927b24f44a6497192e207a44d140338d2e00ca126ce07045a17141f2824c92d725ac8b490b316d13d0e392911e9da7166c7a14dc18d1e3b4a392c6ad0e4907f607681fc9827167c7a2472780ea1c9a464c35b11910896112861884fb017c13e4703817e1c0a169c01905a506de1658dc0800f06dc003422f845e304a4b5c96b10e607a44ce493d92aa07a4433486590ca24f2850c8b50226255a84ecf731ef20ff47c1509b80a2466a84cc08b2491425e29a9010a11f04a46de4fd3928249c27e1cfc31fa6100c68a508b9f32339c2018f908bd31abc34b85e91879421611892c10f5a0c74482919b011e2cce15c9085056d24165998905210b0bd414a48d787aa0f4c46b5081a1c6096c1594ef78d563bda83fc87d1d99) (ReplayFast.packedGroup 6 0x234c0f2839a8aab421c23e80bf01660fdc66e42818676016c18e92c920c20d0c09482810aaa07c22b8c9d516c222122aad2d5063a040c05a851184a634ea140c33b063a4b241409060886302d4129428186860cec138869909da0c7434b812908620a042644431895e3dcc2188570850313b4726405b8342016c3d6823125821a64349831f06362f349f08a572336426c00d8049056e0ae414083030a1e32c40fc809f139e0e2434986990aaa144497194248aab403c2aa8b9b165932c6843847d01820ec41fd900f17363dc2596d17119c9295e02d87ad0d320c74960812916761a4c34b8a5716592f360f8807101cf039c15c4b2d88fa0f041fa8abd87ee142252bc05b13af13ac960450f9a7e14d21d3c6a908f9016e69f805a825b2ab42f7873481ff0fec9808dc701863c42049ce750b4618e4596405b81fe08e411b80930a6a0e9c5cd8229198206840fc812d187a00a419e915501fa143c02d8ff51799143e287903f23722132287ca5704c24aa45bb872f157617bc55e412d804a16a4096833d27221a4c70083c119610e9e07f8239012608dc1148b9b0a6a0e9c0d54195973614d49c881950a1e273c692450f867a1a4c34c939118ea07c413080b516ee510c6c989d6874f0e9c61e9154874f2e6c29a84c5074e06aa049c0ff0a1e024c0f882610cc303a433f40a3922614ac480409381fe08dc1148b3b012615842ad93910342009418d88690b52225405190830772105a21acf0d1949028e0128869112a35fc30790270a25024e28780ff045208dc59d85a9004a06840fc855b02f6024c700912b087210d41e0809b01460cf43308693112a30ea051c2290b5238041e08435034208dc260833722aa028c05a83110dcd028e1c480a3139e36fa700d0dd0c2d36fe2d483cb225e10e425840a38b52027c84184ed079618d421c84350961024e2d4802503f2050c05f80b301820a340498bb90c3a4644258912b0146198419b84f68a1f068407f8229046e2cec01282390a1e0c6c6df81f11b8302cc6314dbf834203fc1148239046e143c18d8dbf167615cc012826f062a318e2ad8868862b02fc059831490d305dc919460f9d8a43bc1b2450f9676009410e81f90a1e0cf42b0809b18aa156c3058c7503e202d405980b7051a183a305c9cf071207e40bd88811ab621a443c887311b2182a62acb3b0ac2026c257833d004a13040a18ec5235e02cc72a8baf00ce14042784baf871207e43308c5b1c0219841e687350eea318c2dc46618712373c3ba912e8a1f2cec2d48025098207e419b855b22aa1a6c35481ef0a1e31542ea81f101d202d405b828d0cc22ebc926912b213931561c481f9139e3b3443e874326aa187e48188cc8a1f050c281850f01660ec472a878281ff0d0c19d901d01fe1a64349831d0c3e315435f919b008642cc8cc82711c7239d262ac61f21360d0c8cd80430036068480e833b063a1a5c349869901fe315405a80b3016e0a340a18dc10aba391c1fd84af0c69391e0d0901d071207e472389cf0f323492723c09f0f3214d26e0c57f0c32146c789826c9a4b12bc29a8b9b11b23e8266ec315291d315666e8d2501863152692c0c5277609c266ec0bf18ab0c54138461f86760d0c80e831d0cae156c34b86930d32233c21c843506761a6434b8693203a233c28c834301fe30ec059861e9877050c2bf8f2a8c3f0cec18e86990d2e1a4c80e88cf2256395425886348c1f15fc34b86931e560f041fb86610c3d132689a8d3a854b1ab432882a4887715dca4c84c9227e10ec3078c3d242d30d67938c2097bb31549508c42906b20d42f885f718752f6e5e1855713852eee349869903a2358a5dcc4350c392eb65d68c32975f16a430f4345868a2eea312c6230c492eb65eb8ba7184229b46144b299e4e244a546c885144d243648c8be90a4630a23abc757123d238e5df8c43189e11c45f94885938630d49758bc28e2b370464647078bee17c44868bdb21be300a2eaccdd1d82052c723451793822fcc60b891f10a630ca218c43107950d165f78c4b14da30fa17dcb1720fa1c52133c58b185107c68bc877100860d0a0d0c34503e206841309127075d09568df851683e306841a190bf075e06848de8342834306849fa8255068a068411780271772158c2ea83a703e208e413341f184aa0d140d085630a6a07c48be81f305f6419c0628693284a124c65845d5868a0ebc12a8345034208bc5dc8255068a158c1d382fb047222121d3c0250d5e42d20d0c255068a0e9c2ea88e307520ebc0f981a10e0e007433c41a183424e4252bd11f082d175612a83450baa34fc3c3cb9b0a6a15946f043a7861e17541d38255068a0cf4092812117f23a1469f8f86874f17541d3464d975e2f7a1d3c31f0d260d141d345d58ac609521d5cbdd07a22eb21d3c6bf0d261a645cd853521663dcc8368fc084ab0d1469f834504aa2abc187825584aa0e9c1a2919707550e9e52b834507ee0e9c1a1833d063e1b4a1d3ca5704aa0d14138804f066e08a464685d504dd095652b8255068a3dcc1d38343067a42e418f906d08da0f0436943a784aa0e9c52b8a8d1b8e0bec1808b290c9a08e411b916b08da0ec43c34a8d94ae0fe42b886af074e50b454682cd22ed2a3652b83a7068a41b48bb4a5784aa0e9c692917f0aba0d1452b830f151a435411482372036)) (q (ReplayFast.packedGroup 6 0x1cd41db8aad07aa04b609692ca85370f242dc8687043a147414d444f97de439459343ff8c4a2c121e4c72f273a30921d5c23112090c5604b810280c70f2403183c507722d9c02d856303421384013809707fe0c541d584298462113a1d5c38905260eac2148f6f160d10a625785f90bde2ed42148c27093e3e321d5cf911f5a180c1d583d5184a1cba18ac1a106290ffe03183c500b6138404b861687930fdc03141958b96172478a406383420e2402d819520f6025c03183ff099229e49fa89fd0ad60f22264c05b2266018a1ffd111101644ca031c063012e016c0d0856309920cec11c83ff0b4a196a264c69921f50f2629a8b9b1f55018e04b83c900c64df49fa805b0776158c0d083fe889f2f3413643ff895e0ffa031c05b0776158c1e481a1032a025c5b380630792196a031d07b00c62c220cac0970b52185c04b85a9032a4df402d83bb0ac612bc20881a107ff0e2418a83a7874e113c7c484131f290e9e7cc84c91f490a6e1d38342832b0eec02d8563095e14d41ff409780b6159402d8bf900b613542708495004e0f147898563032a19ac04b86bf0d261a9c19e8e170cc642947fe4097804e442c6e581a120f627f4013910b0772006c24a8389004222147c58f3307ee385c3319187012e0b5c7c68d971e92112c14d89f88cd73804118830504d1065626a805b032a19ac3cc84a68cd70f1427084951579065626a819507ee129a0cac4d507720654208c23901410cde34988ce832b13540138f13003606541188d3a832b016c26a8563004e3c4c1e1801b0342125429a8b9b1a761044020866b224e06ac0ca83370bad13861e08bf889ab016c2b284e089a3137426884d496c316a40d98bb889c334fc02d8b6109c22e2a5d7c5a91c0113862b1802107ce213427083fe9717016c5b08563095e0ffc3c183e703e208e48f992d496c34cc402d4a97979e5212397cbf517d62fc2259d46d08423b6c67f44198d9a2bcc2b68afe88231064259826e87ff104454b83ff1f7e10147da449b97361046208872e88eb18e432284748823126c7dd84071f650ffe20883ff1f992cbe5eb8bf309462e52596cce71f4a10247cc47699d0e3b3467387691b3523ae1e0911091a3527c159452583de2342215c735076e14942154885910a23ac5f04539a0f62c22031d07b0ad627f452b906918b22fdc0318539178529ee5f38bf294bb0c74136452593fa14941db47918b7249ac3c843b795ce2ad41b78aa484db09c41db826c862b1cd4556812d0629295e83d8b1093af221447fc7f124d6312a475c3d107aa2ec2442c3d307aa2e52284c4f917150fd61fa8508906b2f6c5134063906a018a361c5591c5e4dfc94246c183c2077c5b8460b8bee40f22eac1f920d641fa2b8c51d14b9155648481e511a513261fe8f90889f101c2008f8c85f70bec7bb439b9f1e339420d8fa8862b16542d990eb07aa2b1a17dc5fd0bf62442140c44f042b0c544c0409f88063ada02dc09f046208543d6831b179a4f8402d90852136336a10ac09f0f5a08c45e6831d258204a432b8215063a1324124c69320b508564eb809f80b6027c10a831b1cd9085604f805b042a068483d86c517360e247b18b610491096634392a111d50856287809f8342016c83d81f90502085418d901d272240dc23a810f0c1e057405a8e5504b21b1404f887b121249ec469425983420c6c23a901d016a395417e822905f615cc137421584b208541a1833d11fe08dc34c8693063e29ec61e421582460964362805b034207e410a903f0ac20e6c44a8143013d08560948123021e068414082590d8a0e2402d907b03f215541148337098215841cd82150ae2027c7b081f104c219ec7b38e17083a101c2eb8f968aab096402d833b0aaa07c4059812302861a4c34c855b068d0e6e83d88bc842b0e240fc91af042a156c2b88581165e0e6c48445558246043c0d0838920f607e419d83170d261afc2b085110ae2027c8d7855b0b022cbc1cdcbff16e211cc4d2425983420a0402d81f9073608a411b8b3b004a13ac19e8561062e1a4c04d86bf0a22096444a814318ea138607481f084b3068411b8239045209640fc84e118e9144683d89cf11222304947891a89c3009410e8ec509fa14045d7425983e2098412c867b0e1a385a1cdc4eb06850c565918b9d08e62d3a140c05b03420a0418d939108ea048c05f8c6285f71abc270428180b60a0410e8229047208dc59d8025062a07c412c80e925aa0bec2b0839b0ec236f21cdc6c307350bee18a81f1050208a411b8b3b00b64b5407482590472087417d833d0ac21d84299839ba0f607bc7c18fe117b90bee05980b720f60cdc276839b0d5e1a3c29984ff1bd215ac2ad842505f50e6e01291bf0ab630ea18ac281045208dc59d80250982016c2888315067a13c43498a7a862b08dc0d081f9066e0c5404f86c10d520e6a18ac0250342050c05f83151d0a1b9a288c281045208dc59d8025047206840fc85110aaa158463a809b0ab6182a2aac1a1050208e411482370a22016c2aa86af0ba915561408337034208e411482370a22130402d85550bab14cc0fc839b03de17522aad0f90d35144610e84eb18a90a060d0805b03f20d0c19d92c902521a64349831d20c20a04360855503e202d496a81030a2115562aa809e8d831b041cdc9cf20f6224443d891f1212) (q (ReplayFast.packedGroup 6 0x18c18d80ad2592010c6e0877080cf07bc35a406385120c6c05680430ee2396c5a8403380b60d2401985630f0d00ce02d834900aa07bc0d0806302820e2418a8067006614742b084af023e40b44fe411f965a140408f4033862a1584257839b0f06138c6e3900501fe4534019861680cf0cd4094812300ce158427684af02ca13fc84191bf0b564c0a0a0c0630342016c0fc834900aa07bc18d81b9015a08c411b83c30296107c45e83771d8a13dc91981411481107e02d83490342018c02a81ef037202b42b883c2829741ec81b8ec502950f0e11b822909821584257914c83730c6c0f781290c1e048c03384ed0372052c2b08a41095e31aa0a5c1f9094e15ac7778d171cca052c1cfc55510f509660f28908837341ec2b08a41095e420c435406782521584257841f0735018e0d0805b03f20d2402a81ef173614d40318eeb1a260c6c4b5866b015a38ac10e8151117a281c3a1405580b60d240d0805504ca098c12e80670ac609641c48071173614d41cf834119ee400c2b283e70c7a06e41e18f071eb636e415c829f13a90e7e29a8b9b02fe0e2403890bf207e15941f3863d03720f0c7838eeb1eb645646dc40678342016c1a4805504ca098c12e8259051207e41c48071259210c41a086990d261a5c18e876119ee019c27c85010e1a4cfc1cf89fd005201bc2ad871d0a322c246ad8cb70572270437585f90c490e7e310838920f606e432785d505720e7c4ea40678d3213c402380668863096414492c900860cd46de428983f20e245cd853505123b247d4896b037210c212cc31b015a010c81f8771016648cc07e879d04b2159409383e7173614d431e907b08f2455212cc0fd016641c40bb405584b2158c02a439fa886003a1bbc759192632020dcc2fb0bfa17ec3a98c1e823f3e946738e0d1c92051c46c405584b2156c0d0805b0692096408f81b9073e015426684af06ee1c7c38e84e90342059427c850107f2526c65b8d8e899b0e2483d89fd03f214e431284e909aa10c62fc874086ef016c1a494b10b26169c2d286570682087429c84310b69015625786af1ca60cd419984e91ca6168c25e855b02ca1c7428c84f90a020fdc4678cb7187a1bac04380548373068402d81f90692047c1c4825906ee41ec4fe839f095e0e6c3c1918118e60ee401486570da6156c02683410e3a0c5c0dc8d5b166645d4288439f8ac209621bbc1f90712168c2b084af073646046398783077200a435784bd2962195c026855b0e3a1464467829703720ddc8ba853113fa356a1bbc389139e0bec3b441b987121e943ba8fa119ca10847d4411f84b20c6c08f89491ca602ea08fc31b04b2133402d834903420c9c37b851d0d5e12f4a588e530b4e169483d86570de602b400b821d046240dc76281731016158425783eb2226271456a83d318ce0ddc1cf872f005e06e408f480b988625ac93e8c208e5f41ec3c8896b07322dea37bc31b04b215841cd918118e61bcc00d8e848de7195c80c439b895e105a12cc05b069206845cd85351bc209642b28063973614d4031838903f20a241cd8ce51d92143c0a88e0a84b3016c1a48b9b0a6a37840d0831b0aca1bcc19c8229046208dc8aa821d03f214d45cd907b206e3b1464782fb04b2244a379c05b069206845cd85351bc2159418d80ad223a143c307884d1f823dcc1d8848704d648cc81186f301fa05dc75081ac8cd72e6c29a8de10aca143c2ae8fc10762092c919463d953222147dd4625a0f62c5c1fa92dd0c130f4c56a46038c06422a19fca5d067d180e3018cdf081e3e22301c41b08023382292ca1124f21dc4136450fa23a182226acec30836329a264c047226e2e3c3b8449b96d2284c60f4475a0f62c7a18ac4a720f60e2418a442b87ca42a2144c775076e0a24215444f8e6a0f541db44318bf617e458d43f59762310c50e8b7b05d62a721e4cb3704ea28721e1c53517363ea218ac9fd0a490a6e2fc8b9b0d0e43a2144c115139d03fe6e380ff078a0fd20f8cfe1220d027e652809f1d69025e18e826d1a7610c40f840638712273c17d8fa880b7018c18d805b1b122fe49c8860f0f5a02ec2d480970c2e157c37b83c10a1e144a0d5c0c31dd904b626293a2812f016c0318d890792016c2b2806300b60c6c3d680bb0342362480e8bf9047214d45cd80970c7a11d41f3812d14de07c42588416825b018c80e831b00b636245cd853503424e4411c83650512064c1888b7717022ad456188171575025e2b283e7095e126c1e185d70355018e02d8bf900c6025c096829b0f5a372c38f89588537016c03183150042025c096907b05360f340818b09259a2c421ffcfad1f36103c67443158d7e0f243498a588537009c14981a120f60e242b1900b079227f4584829b02060c541ea8b110bde3e421e4c50f0d8904b62d4812d0c2e1eb44758958862b2fbc5f4862b17ed0a6e7c98f3707aa113a0d9d2dd189504b600d8025004e1cc45d7912908720a3471c80b51e51018e04b81a10712018c398907b062a304c0d983cd0ac20ee41de812d0a4a13541e4829b0bf217bc587412d955a04b439a43c987fe2c1a0d9c09700c6016c264831503420e24609873103662c1c1ff8f688367158c0138731075606cc0d083890c060f241ea8f911e6617bc2fc8a1f1891180e0d084d587123da2264c05b0ac6018c60983150342) (ReplayFast.packedGroup 6 0x4945208617078e485a18ac03303162d7c273418b8066062c18a843917f10c560c5856300660c5405680a9046e08a410e81a10636062c1cd8bd50aca2b3a1cdc39b083243d405c8a06883310641b6849a87372e645038aba862b0c6c0198ba9031600cc18d84a7021e049c18a819902de04940908a41067200a407f84790516096c260839b001e458c50b44c1911e40f400744a783160494093831b034200cc25384cd09a2130493144d19246357a266c4a70636049420c84c186da3aa424dcba918bd106620c90550935129e093810f1732357c5b4929f16a90c5618d836905162ea44b2418b80660c6c0c5831506da0d949c880fd137e10e618d8ba883170c6c18a836d06ca3b140d081f906c60a2c0198439094e2c1c0c580ad04c602a426081eb06ed130687a891683170c6c1b6836502ba043c26090b703162572260c87924f6241a253c1a106360c541b6836506c60a2c76281f904e600cc26085f7094e02b413180a921ea0ddc45b44a786360db41b1828b094e4d346af44c188723b140d081f9006625ac26080ad043a098c05482a1111a286c2f883768983043c0ae818b125910e60d08ac103423b1455d81f9006617dc21c80ad04c60ddc4554439957610e418d84a79752195a21ccb991abd0c560d0843903420c5221cc4a7087112fe0ef892a894f24f41cc443987321d0c931888088332444931888c862b22ac5608ab91ba22aea054c2570e3100ce0548315006650b44ac40a9862a08e42df86971d62016c1a481a1062a2844054823923e60a4c83d89fd0712106421c839908eb07a40ef89a4887307e44f98b851642075c5d24419a0f6230449088d30832242218ac05b06920684054831513fa273c39a828f0a5e0ba218ac05b06920c5457f831516020c548229206862b016c1a4831503422b0c82a88bc88334cac43d4315834214ac18a920720aa22fa18ad20715890a3e580876d157104e62ad8534823f1b040eb81e9134902a608f80330152256208fc31b023e3ac408f856302710946a208c808273016c1a48b9b027106e693384dd07ae2e7209cc28f00b60d245728b0907aa137408780ad043a134208fc0a9034204e408f89450371047e18d82770186030408f82510046318c58641b9815206e4147852b1e7214c41c5890a814714c405141b9806606e409c81a1063618fc7e98611051609cc310805b06920c5421c821d046e130434d869d0ab6106441a4439863602b425f810f0d362a3434e855b08310c562b081b8851f02a481641f1991e07c447741b98152068418d805b062a0d240fc8b9b0a6a06e40568263191e0a3c45e41b980b60d245cd80a9021e0a3c5728b0907aa06e2147cb9b205904e602d803308ea016c0d0813900660a3c054831b015a10e458684eb004e008c2ad831510d203046bf83fb0a2510e62b9811f08623cba09cc05b006604e4147c2631cde40fc05641398066016c23a8033015202b409c92c9025244a45208fe30516185c1358657078210e41888731096221aa09cc0ad00b60d240d080a9063604e210cd0c10432088654d84310495075e46986c112e504e618a911d0a6a06d430b8dc70a2635fc3ad923281530c6c01980a9027208c47cf853903ae02b209cc0a9027202ea054c033063608841478231060a0ae40568071009209ac2ec80a90ba635b47f5428f83420c6c01982210c8a3f4c09c91eb051e3a74a588b0c84430684019831b062a088411883051b9614e405682b90cf609fc038804903b209ac2558d7f0e2910c605f828f12810886218805b034200cc18d813904421c3453e85a70cae02b423ac25f0cf110c60d0805b069200cc18d813904420c5429a831b0d5e40343868a7d0de21a542d38d7f11ba1eac2bf81730da600a4056804304d504e602d80330c72168c5d08a7c8067016c1a484a720f62c6c0d0805b0692129c01984cd20f627f42878474806713fc27184a720f6016c1a484d50ad600cc6298c590272289c2188273273d04e62f9866e8067016c1a480330472129c27f8a7909aa04e41e6907b14ae4d541b687e1117a2b943d08af289ab00cc11c80ad024229e40b1831b09aa3b5227fc4e300b60d24253907b09fe24844e181df18b213342b58c530b321ee451393f1086113fe2718033047202b418d84a720f6016c1a484cd09fe014428883dd25921bcc29c841f883e257a29cc2830861144672d836506da143e9aa8a568787246451083c3136d13fe805803289c70684253907b00b60d2456144d59d0a1dda266d42d0065129e4a28032886308c418d81a11fa60bd4159441f917a279c1e1c1df0f710e9e50e866f16f50e6e383903d14f6437c60685ed180d0c5676290f28563099415842898b4e3112128d1eb1fa5093e0ef89328443094425b8fd283e3134448940ff92ca168c07f41b989ba2b920a5c4ed0a1d05066e390050c2d047e06181ab126103fe127847880c7244c5f08c09097626ba02ac91307aa23ba019c05b0692068402a81ef006601c4132826304ba018c998817f064e158c5cd8f071b723d6c7928037227a0a7c101822080c7047c0a080630a3a0c541c480710ac212bc274902d13fa0ae407f83a68283047c18a806300e205041a092c90d321a4c34b831d09e2011c62d82b9119d050608f838900c607bc81f8561028227f47d481f11f4905062678066823f)))) (q (q (ReplayFast.packedGroup 6 0x194395855b094e03dc0d0834900c2156c58486ad00ce0264136921f0a3a099c5bf85ef0951099e30586ad08ea1be4133433b8bde30a2136c6ad097a1fd44528f2b0a3a15a43058b091586099e23a82670bde18fa032c34900c2156c0d08065021e09b420f833a80cb0d24030872b00662c2425e8065043a0ccc90b859303de16d20bdc1ef0c7d01961a480610342156c964817b00ca487c28e8cd70c1501961a480610e5600cc2ad81a11612026435683cd03de12a49658065189d1cae11c85c50e564f6411c811d823a16fa395c2390b7e1a5c34a85c500661ab43fa93a109da11f238fc71f0e53107c58d471f92e62d6c08a833a8e3b13f414e47159aba511c0014707931a26644d78c770f950a4618282908def2ac458489e715e639ac58b46f5860a372ca01814d0e5119b69928c9085c30cd41189311049a402c347805123750b7e46482b0857b094c16f82e0837f43040fa81bf06ca308c15e826a899b19b446944a78ade129c26686f18d1e4ffa375c91f11c224644778a6d122519b644888e110f641744844623815a1bd43694099a22634cc8558099013609ac05a8f1e895327cc4b98b4f16ca2c840af807f1aa90196032848d06da0e5495344498c4612a4336907d165e112498c8ba68d3b19bc34e4291834a0ae20d9c3450b2e06cc41581b905222e5234eca0b17c119be5f08523184119ae12a81b48c9f06cc42f8623105506ce25481b28c7f2b5439590eb0b2e312a312d08721de03ec8d780bf0182353207bc6ad01ee02e418f88ec817346bc05c460b91a6242443d936911c117c68c0915f0b5917667f990790db9169e29a8b9b191d141e14e81c30dbd09664af819108ea0962271c97316422d940eb905e89c314d426844cb92e6234c5b28b5b10a62dc21e1c63b0cfa501c30b433b867627ca1d3c8e3074e2dec5bf8b4f08e22d6a1d3c06506da0d9407e81771afe1b8431083c3074e19bc96589f907ae2812032d26300ca0e62136c9c11682247c1368b88849f093c5bd448d8f72279a19dc973169e075c97542cd93e627ac448893308e6283a136c473182d093e5bf8b4f14da2d6a0cfc2db0277186430d85a9087903de26385070173433c36f406782f207240e586de80cb093c4484061817208c4019907b00ce192c35585a30a8e2834388806506764b0407b90990e6210cc2b08c3d00c2014435884b522ed03de05c823100ca41ec01980670a8e1aac32587190bbe12342a884e1265a0c0c07b911480cb02e483d803300ce192c38885a30d5608c403287310e32096c15c808f02762d640144065817241ec01980670a8e1aac11887190bbe12342a883c100ca096c15c40658c961c442d186ab00ca0cd402484ca80cb192ca37813b010e019407bc57925c9019e05c823101ee0cec18e92c100ce15941368043238503de033819f0aca03da0cfd07b16be00ca07bc0b9034200cc03386b10462426427181f90d5a15742b080f704ca0bd4634819f066a0b32272d3bf0d6d0b363588b9b0a6a0b347e08f731099067e05683410d320c7c38e81ef173614d48598eeb1a2638ac74d8fdf1b8e067c29d8fd681ef02e4118806721320ae4a4d808f01ed019e05c823100ce0cec27292c1024a025a272c0b90462019c96084e505ea0cec18e82530b4e175688d85d3808609b22d3c0b904624b040948d3a8a1f48640cc81a880cf019c05c907b006608c42878335024a04845d48a4112ca485c142930b0ae3096ca4d450f80ce158c05c803320f608c435883410d321a5c18f850f0abe14e63568539055618742aac519216514e61528d8f001a5162287c0b904620ae4a4d8089011a03de7f18d8c80cf02e483d8033046203dc033863b060a431c33e4315a94201240d4406789c6019c07b907b078e00ca07bc1a1017241ec0198231015a0d0434986970a1e03dc27186b117360c52288c8d10c3a186400d8fec81ef02e411883410d2e1a4c05681a120f600cc07b850f8c76053c9ff94670db513fe8d086da89cf2f046ec8ca3028e38c207bc1a1017241ec27381f904620d0418f84e300661ac40f784af054a13946c782e504ca51640b290cf07f60ddc00d949d01ed139e05c823106821a5c83d803309ce18ec182855b1b8a185a273c0b904620d0483d86970282139413284e91a05139605c8231057240aca4d40b98172138e11c84d5a3e641ea215c3dd0cad0eee2158ec6866f03246f6422f8b3a08bc19d83bb077a0cda05cc0b9087200ca25fc4190065062e0f484be817302e401986ab20f6192c2d186b103161784260ce8928d502e626080678172019a269cb070be22c0a05cc55d062a02e435a8bcf0bee17b45f38c27181a3bc4269929e80cf1ac42608acf00ce02e635080b889a315dc35686891eca0a72260c56120f6156c0198551062a134426a84c12905135630590f50bee14bc61344d18d6a1a8457c852f116d133631d94030cee38e40138ff8898314bc57b43c7897a0cd409183c6893718ec35687330935129e31d849b93261b6a21cd07b083318ec3858f5f0f56500a18ac6b70d422c0c3508d5f161d062e18d803303160c5480e8229046e10645d48b3a883300cc11e8385070618ec33b84ab0636139c5d48bf8862b00cc0c5839b015a0c6c18a92c909ca0f1e0948a41242d0e6e12f9402862b00cc0c583150abe2d7c31d831b0242) (ReplayFast.packedGroup 6 0x44b204bc04300b6010c04b81350935025e0418043035a08c43d692c1024a010c04b41ad80864c5403081990086020c0d681b387ce12bc5cd85350c7906b611c822f082106662b18082826b1bd43d640838086016c0218083203a08dc09a82392722066435680dd0d5a08dc114831b136205cc21d41998ab604d6021805b0086020c80e8229272208dc18d87ad04422ea459d85668107010c041805a82034b043d682310201020e02180830f5a0c7421441018252025a041c6ad00860684041849b020215dc26186df026a44fc9a38a9f0a3505ee06e8351046e174a080c1a100c2066404185830936043c266817b020208540d690eb16fd06b631f89cd0675066604180610936160c0bd80430202066410e83428333182447f417b8d5a010c11c921d201616fc0288a110d2e10ac8dd408380864c540418061035a020c0d084e102f606840308199010606cc257810f03f214d45cd911d27b213342218475109208520d9c973169e2dc422b8b5a82f7010c90e4083895e156c03081990086020c0bd81008107018425e81a10472020c09181291a460eeca2f810f0d5a271414084cc835b0f9c25781ef110a3efc7f08b2f138246745df41998086251403081a1262a07bc1fa819916fe43ac5a74199962243ac5df8ba7113223820c9c885161218fc26e85ef17d1058e31d84ff029d04065d88c3f166e26bc604810102be4f32080c3c9187d03de25284a112ed019630e86170ca649d2021c34900661ab4032823103260c6c056860f0086058c4a480f712ca040425440f785060da40cc82b68087064c032831b046202b430780f700661ab4021857709860b8428d92170ab646fc58685ac808701945898193046202b407b80330d5a0d240d681b301ba010c2f441b3a7b2402a0d6c34900c206840328231032602b418d90c50ae606fc860827f01ee2c4c30780330d5a093425e81230de609548df851d1e5607bc2bd857d0cba092c1b2836d035a2dfc0eb8712835b0e643a084751fc221ec8b28908832706b40198349032506b607b806500661ab40d9831d035a09945b68071258506b61a48065035a00cc0d985630dea08c44f085e8836706840d6834900c200cc03280f7046227841a091f7024a0a440dc810f0d5a189410c8227049e06cc10d921704e60404840930a849f238448c8a6d11dd089e5df8bf30eae0d6460b41b384320d140d9851d121a40442f585690891086e10c8345036624342f5864e83672eb40d981e91755086634e8912835b01841a48065046206840d68341021e0864172812109c50866032823101ee4c1c3d441ad80c203dc1a48065162608c401986ad03421a6434b831d05be271498881f90f520b940908b8916f62dfc5a78b65170a075c2f584271dc503de032823101ee0c6c056850f062903de1a4803301ee064e0d081398ab61382090c8bd08ea0e7207bc065006603dc19a8ba902720cd411881250242259452082850ae2086a09cc06100ca08c48f98349006603dc1e3810f034206e4078c25901e201ee03d82e5057103de032823100660d2403081a106821a6434b831f0dea04e407b85390462089ca4d40f78d2e03da09cc03300ca08c41a086f50d2e0d2403081a10ac603de8f985111fc6400417280f117122dec5bf8b4f16e2128c2f5867281e3257c45e86c10739019601986ad0692019418d80f10aee130c07b88dd1d8a04e40d640f780ca0c6c0788033069215dc35680f70c1e0f1c29a81ac81ef0c6c01984c3242e16ac5d480ad0c4608dc762843a81e3019418d803301ee03c405d817184323b1c1a8822081e3019418d8033175203c4385843d0add03c60d08061069200cc032831b01ee0ce41e38ba923e605c45048125024225945208ea9051611e41c1836904b609740cc8193054a093c062861901e2188424c83330eae40d44914333975a47fc3754171834201841a4803300ca0c6c07b8339078e47cc0f783a681ef019418d8033015a08a411c817101ee01940568263047200cc1a4839b0bd103de03280ad047208a418d803302e20e6c07b4171886202ec81b849d02ed03de01981a100ca0c6c25e9217015a097c13182370ac6290404c81f902e203dc136c4af01e103de3568703054a0312032c0650abe03da0dccb7b11a62d3c5ad8b65142a2dc207bc0f7083e09b4087834900c22e6c57281b9141503de032855f083e09b401986ad069211cc24d80f7091a0ccc24e86d3098a12a629a8254893b131c476448d806611cc24d841f01ee01941a4806104da068435683410d320c7418f82bd1b161234020826b05ca0bf41888c691dce14541b6851d072e2dec5a78b5b06b22d92246c1a70a0e07f424e447386920184136841f0342093c24684a9043a11cc37b8ad4895312a40f48c29186a30ca239c34904da00cc2398340891b123458d424f849e2e22254c91f16522462239c6ad0d321a5c18f8555119d107e0328239023a0cd4432426d8ac6019601981a10e560194136849b01ee159c35685770986134414e86df0a36072428442cd973614d43d2870684db0d24395806500c2068438f86ea84cf107c28b40658e5602640d0834900c200cc35684bd0ab601942538e4501ee099c0878339066a0b3425e921716121ab4335855b0e161ab428e8f430c163cac2be87ab001e17bc59e8b7f136e11cc60742678066)) (q (ReplayFast.packedGroup 6 0x892133c6b90bee481c58e807d09aa393c69c40998066135404c826704ee17dc5e792ed051109de5ea80d50511099e14080990066135413b82670bee148454a426797aa2a8204cc03309aa0a6c157807d244218e413380991d4e0aec976920115b90aee09785ed0592481c001875513d201fc4dc42af85360a06019838b05010a6e01984d504ee01f491086391d4e398213bc033071609da148c8db07a2239a144d201203d0a063bd8c1084ef229c2948a7484cf0c049bc902b056508fe11f89e084b316a45dc405b80b61dba12ac03322f5093e1c98902849b0d6c52f424b81c2349a124cbcf0d7108e62b794030c760c2417f83130cee34bc1c086dd212a1a4c5f285792066129a11bc2870fba4b82118c2872942005c00d855b04621a5c94b92188463015c372843c845f03a47014229a9524bda113c57b1b1d08962958531121508862bb93dc843718eca02421982321cb20ccc5c5267a5084187814d1422094c0cc421586fa16749c083cf075907c6143822483af3d747b0840919a506b626381ac837f528402681a8835b1ab458c921683271abc690417b84061d220b9c277061619ea0b8d1f300f9059e2eb816482c70a1411241398c965012094c8fd084e2382093cdc72602186a091c48b09121b8208ec2870de22eca07fc20f238903c63298651018902b613a928f2576181a025c04b055d02a631d86ad047a058c34886da812f085c5b6408386fe4f1a031c0b505f20b6c58a82b508d219f2030c0ef096101568d5807c80871bb493a40338066160c019805b0636010c83a806100aa018c118828912ca02b2031c04300b60c6c019907500c2015403180ad01fe02ea031c05b17f20c6c02186d301524ec2030c04300b60c6c01990750aee01841b4913f0f1e1574a1440618066016c18d84c3242e15dc02186ab1d8a05cc031908f212d0156021805b063600cc83a806100aa183c860808304620a2413f8657012e425c63490990acd03765eb83d7174d025e860827f051241d43558d210092059c9ea853503664264634947305760312041c05b0636010c35581710b46192c34d865b0a0a260a02ac04300b60c6c01990750d5601840d09391015a098c12b821d045208c411c82370da602a481b8c8d098e3b1404181f9212e41642f184f91736169c02a81f08107010c02d831b015a08dc1148c8d0b2608c403082392722068410e825f04c607e406e8083012e16d41e6921f0a3a235420982fb22ce1d9a06ec05b2722010c056825f0c8219e204bc5b70107310c50e891316f60bac273406380b602b411b82290086436c2d2862280b7010c3cc8033034204e4031803300861abc0d080970f5a4f5434c8697063a016c04180f117f203741fb83ab138a0f9c1e540f1812e018c3d680830342010c019869700b60472041c1a1012e08c4078810f00c2049c041409781e2043c03080630066010c091809717f241d4124851d15ca499c579409780c2025c091c1a1008600cc506806101e2049c0c940f180c6010c078812317f20cf429a8248824703c403080632582025e0d080430066283404b40f180c64b04019804300c20684506817a80c7018c01981a109c2156c031c0330086018450680f1066a048c09493d500c615940d94063a7aa2834031412980c2048c0218033021e06845068097059e485c25c8b9b09ae2b92091c033008612f4091812916ae3bda08ed3d500c2018e28b829b00c503c60308043006628340d6811d043a08e40548b0901e22b9208ec061008600cc50681ad023a2c245728b1b173606e62fc8686835b018402181ad27aa06e40198b09163617e41188341063a010c35780610ac23f8433982e516da526a0dcc033008615842a841ad80c206840bdc563032503c61ea879081bb010c03089450c961cc40d9405b8d564b9c832864105b21782028c4c10e31010e019858300b6010c01980510d5a3cb438584511ffd0146021856500661ab4078805b0636010c0dc8231213202b4307817b035a0374047805105720adc17a8c691bc61b6c1c280c519120e8a0d6c17b0d5a12f42ad9217218a43042d6827f237e31a4795417b8aba0a1c86041018986485a078c0430472158429a8d6880b7010c2b280330086016c078810104621eb46e583050aba1a4c34b831d16da0f0c15c41218c7612ac864410180b603c4021855d024212fc0d686ad020205ea090c1a100c203c402d921d035a07e43568067059a42ac0a6833f21721b9a080c043047248f429240f180b606e408087ad063a4b0411885d480c7244c337806280b7010c2ae81a100b608c403081ad010622f44af811515c9020e07884e280b7010c03081a100b60ce411c823704be1ab42ae80830ac219fc03381f922460b32041c561012d016e021855d034206b403084cb034201840d681b900b614d43568121117a11d45cd81f901063a7c14c8eac824317645c9816281070484041405b9246016a0dcc1ad008601840d0855d012d06b62b080428333132413541938e5225cc4698b71171204d6296862c812f2e6c133808392e6234c5ad84bb16c9016e4998a05112212ec50740438086016c0418043012e0c6c3d68bf9175202ea04bc04300b6010c98a8096824b4f5c32e409780c2025c092821d047206644eb8b08824b025c041804300c20d0c5ec810f024a2e6c0c941258086) (q (ReplayFast.packedGroup 6 0xac2150d40504e60a822d3ca11046a4c7c60e83051666442c7b6446988d20ae2231c789046a158c2d342598b3a015c1bd8d2b04b2528a1bcd3d5045a118c9f5813f09160d0c44a91570b5250648a88379072117ae27483e68bd3051c72f45e38d4e2e8c54445d789ba135e20d8dea85d7192c3558d0709ad0a9e8a383ad038a19520c3c21f05d60a9c19881870f71175635692230ba752a45d445b58e820e745c4445787f61fd422b45a98612258409f45a78f120c1456945a5992e100464c45838b06269c4d445838bde17cc4d6429b853636ea01ec035007a31922bcc76303224bb22b8cedd1dae100c659455594020caa078c0f1172d0eee1dd89e68aa3044c4d245398066224a298c55f0f1114be3ea91e28a5344dc8bc85c48a4b17142de859f1fa114860a28c8a8a2f103c20d8fae8a23103c707450f937a26642138980825304a448d450ba76616fa205cd5b081626f44cc8981084e3e72206c59f0b85102e2058423081a3e62205c40b19cd1426105874487770eec5844507806628e2282c115022628b227fc071214a069a1bacb2d06ea3e542078ce289af192c04189830d56135a271c235007d13861e6805489bf015435c44d782722de459f44d18f5638ea266c02700360912265c08d0569070e0e1945a899331448b944c1962227f47878f66897f072c21880288977125c36c933889730d7c85144b38a6e1112254c67f04c216fa253c497018910ae07d842a893b14dc380449b91ca0794436448d8d4a11548d086dc88f3462c6154475806629aa239c55b0879118e11a85c508c60f8c4a691f30aca1e249ea909908ca11ac15b8771006604bc0fc847908e6035423a83c7878e1d0a23cc12f03f20b2423a824f849e187a23acde518e210846f5447384e64e7c09781f911421d1c2f98dea88c70c0423143c9879231f2231c46b0571115e2cf85bc80f707941ce807b0c511126861821d072e4e948c2437986fa0c2409f93eb09160de499c80e30e1d10ee12f86c488631a5434b810c885713b49b043e9874e07e405d8386866f293c44f81e9150907c626f83ec8193032419b41bf87d206fc2078407195906fe76c8421195502868d582d0807f16741bd8287014207c401f81be882313e431342dd86fa104436e931b0852434c05a82dd075a0ad40d19008885310446f1441f8a461e32208c37b046d0fd611a84d487af0c3c55743c9a6b6387209ec3c915220f5c221843d016e030409e43d78a9e0f5a1f4cdc919650f5e1eb8a910d2a16745c686c280ff255403f89dc87af156c91543cb986e0daa106c20d0a150f265a5859d23561214380855b07d1093e4cf824f03c22daa1e3c97103c242dc5b743b58d4a13f41da925e87874c048dc8676851b082c14692770e42435a1d1c3a30802106c65542d1841600cc122414f8c7615bca01885901de12141e182d127fe1a3c600814e85a30b446178579212a157c1c2927501310f0e2b78859090a500c077863b1ff204ec01382d1185e0a341c2823c85c7486434b8056850312f41ee83e50da909662ae859d112e0a1c9b5825919fa30dc171921912820a047f484628777087c0198a3a876b073438e43ab86ba49121d3c1c3038a497a1d1cecf081e32a21bac421080e33821b2c5ef001d0d4633a8d1c8693005c8a14345a5ee10f21a1c0b523490b5616a904e8683379465681471c6d060663781810812204219fc5ef133d0cf601180170489049609284548303060473881812532374a07bc0f713450cee06c9304866b279458a43338e722cd2196ca11247a3d2a18fc4b324090c7652681e91139032600180c9053e37e20d4c5a902d629043b9808d03510c6e15f909e862b24cc089889082bf057c54042ff943222440f0893280df01bc06242f597860f5c5fb42e99fc2438c6194217842e2342173c04f04890b8613a8a3e803b44a430e849100390a0e24b867a803f0a0c00f42df817e030433142d9808e0fb209ec13d0ced0b3e2b2819082c716ac0b142cd82d60da213bc27718bd0aee2b18190853735d42e78da8811f3e642e78f1681170a1c0d4808f0116096461b8cfd1282410c07884330c35092e1438375035209640478c3719fa06ac12540638c7608f47af8063070d0a061438fd2824318ec11e870b1ebe0e0c0904277851633f20c8c5fb03221ac4866423186fa08da0c8c56104ed063e012817681534604a18409989aa09dc566803320f60a6c167828104ee135404c819104620aec05489570d5a2bdc58382e7031d0aee118827709aa02644ab873520a62bda0c8c28104ee135480982bb059a06444ef42cd857609dc26a9168832301fc0c88113059a1ee448842cf84ee135451942cd8c760ed424d429b89aa09dc15d829b14650aee26a827712ad0abe74086b48537249c56e428189aa09dc04c8aba84ef17ec13b80331456253c6088113115902a639980a884ef17ec1e98ad0814714ac318409989aa089404c828100661ac40518b070d6e1a1413b90a106590a0682582810d710a2674086b284ef09dc52d4281847201f2112d04b05d1026626a82251616481c29582250502026426a8ea48133481c34f828100fa135411280991c9e48843108f390a5e1b342b688f4850308941c584d5161509de49f82771cae227213bc901133a26ac54142258bf60892133c3d3275e4de2112c2670716) (ReplayFast.packedGroup 6 0x39a40038eb8812b144c8128514810f015c2b18039010e073c0e281cb03a20d346a281671bb63af46ac8e691d6638cc0a4875d247d021e01c855b1de6359425e921f287e460463980570ac605dc0fd857f21a206ac2498095068e4c843498617246641ec59989fd010e098c2054095a43e31cc8d740879a8a143c4c089a5093e3dea02bc5630f76015c04a81d9069a021c0b38434810f13b408883b911bd015e1a6856300721eec0fc805702ce10d404f80e3230d015e0fc87bb18e64604233804d222e118401480b314de0efc1dc814318ea075c40c89cf1166047c43e805703e218ca031c66d068100e62b1803900c6192c2ad85df23b2158428c4063830600e4043804900c63e8c1a68b8703c5021e0c180390092018c7d186ad006612f40fb80870ab6039c0b18ec702520c920b1c59d03c504a601c8ec702820414094936681cf083c0b14087810e012401c818303863e8c356864b28d6394c2d1871105520aac014863f02122d641a681f901ce31d46a2886683ef021c0c180390092018c0e18fa30d5a07dc76381ff0c9651ac38882a9055600a4073863f02122d641a681f918ea15846a2809910f507fe01c8fa30306070c024806303ee021c2ad834d0ac212bc2fb82a9054a039c1fd863483ef16742d181e383de063e1a681f91d82059e08f819112d5021e2b08fa30072060c0198019002e0c94729804900c612f490b859d03de021c172816705d216d2043c1830072012403184af010e011498340879f46494c026834d19a9012601c83a9060e01240439252809300e40c181c30c12156c2b0843d0a8e0fec01983a9060e1ab40c78049056a3fdc3dd8d7b02c9070e01985d2831f063c01c83a90ac2156c142860903061ab421e80290a8e0fec0e18033097a321c2d881050ba9070e2a38307006648546bd81c30572039c071816483870c1c15681c304f20e6c1d0826c8387098c0e1418f807200cc2b0860903061ab411e91cf28b21b7c25786530c960bdc1d683350c82306430882b91d8e4ddc11994a91af645820c1c0390306158c11841838ac2158c01c828713923e8c1a6855b023a12bc0c1818f1752250413d812702ee07bc639909c831f00e43028236830700e42ad8183050e1ab490c82e306ce14641268f2a83070a1c6b3921906ce0c8c1c2814280733e8c83d803882cf08cc04c412b9fba32f201cc563007104a62be8226809312bc1848a61030900e625e86ad007204a402480970ac218640438301162904a602480390d5a4f742bb857d0af608cc38180c5010e4de2024c0390ac21ab401984bd0602012498b93dd06fa17b49c181f728b6037c2bb8c83239e4ddc07e8129206630c409583b909d233aa095ca6709f20cea094c6ad02ee0d84012863d18e6059a07eccfd031e0d9a024c03900920c042b083930d5a00cc36384bd052e025c2ad82b10b0e019c4e28d7b11a203f458a82b503c6095c05b80c70b52059420b82e909020fec27c850109d6171c094812b02be0b141768f5909ce0bea0afcf3f1d5637ec73d8cc91f723cea095c7510e9a1cf40ff90a71e7e3aac73d8f3b036211ec88041299e463c6420d8cba809300e42b086ad097a117404b855b00ce271402480fd05d212bc1d7949d1d063dec32e81831b2103f63d89119066901261848335262500e635684bd069a07e408f80391d8a158432e870b0092156c07e8067138a3cb42288129061634a43308c748093156c7b58d8a8073047c0fc834d0d5a00cc25e855b1cd200e40248ddb0ac2057c4e281291d72143c089812a8093006402780490ac219741218f2d0e160c2c15c415f8072156c08f81f9069a1ab425e8561138a197475c870b1e5a1144287830b1a52021c6a240398ab6047c0fc834d0d5a00cc25e80390d2e51140af83230ac227140948eb91e5a143c0a193db1a89057e019834d0ab6047c0fc8e691bb6257c0958113117904ae0af8a44807312f490b855b0d5a00cc3358561023e07e41a689c50cba3ae428787890be204ac10b8d45237e00e2335ca0d069a07e408f85610cbb12bc1748eba8cb743c415c4129869a07e483d8129023e3ae22dac6730b690a16013828483d73a040f586b4850b16ac14285f68c1717bc30542178b5a03fc00c82168307060c287461986020ad22fbc6190f161872073c07101ce1dc21cfc5f7130100e6038809e805f00e40178002823f047c1cf44c98aee3bd49f9401f803e02ea1d4c6090d5a347c264865318d1070e1d481c3075d0c5618a89d2894f07142534641838a516a23ec64108f919561f6804d05711416a4a850512a2045c49a46518d2e210a327c4c31fd1190606c812f07f64b8c25e914488fb11f4097463f820a2d0a31ec023002e410469045f791c2298c5ce876b1645134e64d8e9708123a420f5c1eb0bee134a16bca7b28ee51ea16ac2d705a918c61d3871a88fb12f423e462d874e46320cfd04f033e1232312c72521ed062e0c5886311060794445418b831627c4492449b89362312311c05304a9187e7858cb4817b02f42af8c828c1f4b2c305cbb1181230fc8288c468c1302dc32884c88bc74eac21f434d80660d322b8c52d0a4e2b6a1d1c3a30ae10ef631c85e283e31804837403d877a07c2017c02f0079001607180048bdb03b46b245dd80463b821d5c1c907550d4e1a9880280b7177402d42b184c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2442af800b0002007439381c7001a01e40398db10f023664354809d0a36131c0be9393112a35846d6858502cd027603c80730e4e071c69e8db1013a066c0cb83fb00063584012814502fa22546d685850f4d027604e80a700f201cc2e385db036e35ca048c55f0016000400e8727001a01e403980771afa030c060817d00460a54539856500e601e403b8d7d01861c9c060817d00460a540859245178e366404886112745024603c80731b6236d4365884f1002204c4e687b2803b0034005855f003a030c06093ab09220e34052809101ce10cc07a401d801a002c2af8001003a159407a8708814b003400584550712000400684550016157c05e884f025220ea00ec6a9001a002c2af8e2d08aa00749018091248a1d7c3a780e68123003422a800100ea01cc6a98d571a8e1b2c3f5401d8016157c7168565001a002c2af85190e020d1407a800d08aa002c000807500e6208c6a4807500e6158c5dd844f1a8d00362af800100ea01cc00680b3039607143938565034e14646a590a508b631842048d4e801b157c00580010aca00342478c83284e070c2bf400d8d5201e403980771afa1c9c0be92450aa6008c34d800d0afe2db4308819e801b01cc03c80771afa030c24b84930a1a36d46d2818d0b9236ca005c5650abe0004048800d0d4a4eac9d68345050e002c1ae8708801b024400e855f0002029400681ab0882294438740a58002157c04880a50016047205ec07300ee36146c086cb1af1002e387828720ee1c24248800a814b01d4039807719061d6c1438d4281230004039801d0006157c03a807900ee35f4393835f050e366405e809116a635842b1924101b636c405287a320ae1e7a06dc07500f201cc03b86cb1b6a122c6d68585106231344224091800201cc03c872700ee35f41af8d9902d20a1c2af857f012236c42b1830b2482065c6c38d61072a1fe42b687fa817b1c9c03c807300ee497c8278621032e358405287a30f363fbc3d740a580f201cc0a281531a7a13f46d7401d800200740cd8726812301cc03c80771afa45bc2bf8db51b621b2c0a48860803b157c000801d0182123c36482870dca06a4384401d88821c3c1438709001705a46c740018abe0004019856300ea01dc005920b0fde43643e7400b80ea01dc06d87ec800300740ce8089011a024414b809d00160004052807500f201dc0a5855f275a39e415682ab017a39dc99e8e7f0b5e063411187370ea20bbc9cf880d23ce211205ec19d003a157c0468089029601d403c8077017a20cc6268850817b0234044814b0ac602f20a5d219050e0c8c1b3838501e102f603a807900ee4784413401d833a024403a8079003a158c2af814b248202f40c18809241a201a0c1c1c1030502f62b1808d012201d403c807706f608fc05e8e79055a32120e0c07500f2070441891df15b5070603c8073241e489c40a418380ea20fc419929b1039058e8ef882e8297157c0a5813b8276213a0a5c55f0276058a00ec09100ea01dc2af81830292007409d814b0ff505260a4884e803b06742af81830112023404887df00ea01dc0e0921905c60a1c34b8323245e44a473d8367003a302c73385851cf9070603c91e7100e3fc4406418380ea01e44238861241a20e20b3c84f02c71fec03a807702970d5c5544149a3ce204a09dc07500ee04a43fc883b06ae1fba094c07500f201dc906854324121fca08ec95b088103d60e385190d524d9c28d834501821d7a073cc05185a05f204ac0f5012a1fa401987db2416039c03c80750a8248342b487bd0a661aa4417931b24d903d604a884b10621ef4299920b15b50256751809481cf1ef429987cc81b743643e640a3831a01d4039807701b6028c6a08d6f1ae2531c2e48d7681b7063404f807500e601dc6aa8d83298e0a6a051c0730b9617346d586131135027e03c8073231235ca04ac0950abe1efa04ac09500661f4204ac8370ab620b2043c08715b617ec06d4087865e028c1678ac6810b18ec3858733047a3d7c09d811d08f1015e3b2898c80a747943da4007800e158c0fc4007869a001c2b18166806b26045a781e5174d001e0038563006a3aec0298eb7080a0ff475e814b1d69014e75d80531d6a104c76040538772044201ac057000e00d475b918701de03a415c8ca5009e45b475a841b1d8100d6003903f07e213bc04f40078ab6158c003834d03f2059c6ed80571ab200d475b80531d72021404384e91d69021e6ac844d07fa3aec44a81771a8a2b340c88980810b059c1a681f90046005c0128c7316763ad42268acd03221d2c47040538ac6001c0b381f9069a015c01a8eb70ab6014c0128c731ff23ad41fe8eba80a7158c003855b02ce07e41a68057006a3adc0298eb507fa3aec22d80e9013d014e8c08c5b1ff6011c40c40358ac607e401c82970a0213e401a855b0a3100d67198ebf0376376c07a8d5900e63ae423d8035230e031c0778a6f01d23abc7598c750582422201aceb91c663afc0dd8ddb01ea356401a8ebb019e112c04291090df9001e02b8563007212f490f855b18e6021c003817701ce144c029809481cf487c63985630ab612f402b8087000e050a029c1ab03ea0f341dc83f90a32121c1f5805301322c4407389fd1496182c30740e79ab616044d240078182225438080951d8a059c0e0834d1a8a376c75d8ebf1ab2) (ReplayFast.packedGroup 6 0x181c4f682e0818b3b1485d90fd06d20ed48a586031b9e1dd203fc5bd0b3e46ac34a926f1a6a405c35d851b1d8a1b0c29986790cfe0d2c0cd84630066171428e849909160d0c44a922d0cc60a7484380bb02ae05b403f819f1b9e031449b419f9b9e25a203fc46323fe28c49998acb00fe000a0b6cab523fe2b6a0abc3a31b9e126c437887510e104b680b867f1422118c69a81570b3a47cc0b692c70d7634840128c13025a22540a1c14326cd066e38d863105bd055e80b867f142219e4245846302ae0d0c1298de70cc63b2c2dd86a524be00048dd809526cd055e232867e81eb2a2c0ab80f4832b05cc0c6c305046a169c2b18ad282e706540c4818d1afe4f5498f8c1d060a08d413f82b903360a0c0b9419b8912432c23341958d2e4c420c6c189045a0de49ea931f060a4c4411a86950d1e167c15982b9255209fc026851b0cb250520c4c53126221a5c347859f291206140c486df070a410c185867f01c64bea0c4c0a1045a35fc643830b0cfe3f9401c8e590ace0ae41208c5e830b19e436e8edf0db5060e710810106ba37320bcc52b0a3e2f2a0b8c13f112a04ea0b3c5630f11058e2ce82872456463a047c195011d053e1829257221a380a05ec70b017905063528a0d065a115c26384d101c315f46b19458818b045c6ee93cb09b9026e56d8ab513c622ba00ec14920f600045888b170b3241ec57f8b170066279c51d8ae50d5a028c55880bb003a257a02ecadb1cc628c2000c0010d5a28340a68e0713de0174188867f01d20d34373405d8e163b9c63480c5039a488c36d404b8096038485785c4805f018c1bb81bf0842101c2908c788047103c2008cf2800b16fc130822f09510006356800107be158c1f2809b029200cc25e870b00e627bc97985d90ab605045068185005e1fd4189867f01d234dc5088de71a3608742dd81ad0d36147418b820d000a008c03e83771e8a1aca011c32b004500be06586790cfe192451a40018ab64b3c2b1814900e6053c0c283130ac200042e2867f01d2058a000d2210c8e158400091572561000690f85330ac605040a492210c8e2e0c29e8073030a158418980c7029e019c9678393075a0ebc25d86d108ae1714292826304ae026c07983a31b9e000403e82ff12c6143c4de82750a2e331a000cfc30362059c02e80011d1e33d47a991531c310006017800080bb387c6808f7d1d29000602e840308fe0ecc6658cc3040e00020b3cf1d1e4232fa0b1d2d1000a34da0a7c68f0b7905262ce85bd131e4fb4548863b04361674356823d1ebe50a416d838707c60a2c690414186fe19248e7413b827e32849f54129841e188c17384f080e71ab49ee8e4b06fa088405d87030afa05dc4cd8072823b289426c8a1880030004382410b800241ca07ecc75117903d60aa8dea81cf128c81a91f30c42087415040db8d4a189206bc1c90396497a05ec30b1c7502ce2588d65107902b657a88fb0d4a2ff40568b6325d2107c2998bc8815b354457a40a787aa4382052d383262d028e18c80ac8143192417c8678813f128c2c681d50ce20b9498b409d803e317a03cc0790772408c6904095a19e041427b4091820a4502045c5011ee901e605091ea80ef32fc68085cf1a2d01d60f48ada80e705e40bb801701f90076955868b0a3e4dc2002c22b046a0a4c19c9113021e087406c8005003a110c28e84df0662008e51b8a63128e2a045228ad713a5007619c80d921fa00142de859b0369001619c84ef025d00060118091003a001400087e309c648943e04001844a0002011c00100461f9c00e80010fbe01cc1b6823d15261faa039c0010fce1f7c00e80050d620e5c82982e50f6e500c0104055a8060c140a740538116092a002c05300ea1f9c00287d700024ac491083f5013a01cc03e80551c9e3fec80390b1031a50cc04f40738fae4ac400083f5013a488403c807300ee02549168d830c6e36ca04ac7d724424ac42458a1100020fd4002807900ee304c04a84450e8a3cf204ec4d5000101d60008bed00ea00cc3e3407580021a840c6869f0d0600143eb807500f239443ed87eb0fa640bc2b48544800b00143f38001013a418c0c6409d800202443eb822500ee088426186af013a4f5499e859b043a08ec36a8c130f821f642ab855f0f6d02760008c5710a9024601987c700ea01dc86c87d2800b1f5c029855f000201e4039807707ea4ac45088091012a1d146c180051e79025600087d7061e393ca01948c81234884958800107ea01f40b880550b3a393ca1981412162063404f84370145014e0008023844a1f8a00ed07b0003000404a879700661f24039801d0226035a000c01d000247943d340018066000401180531461008e00e81df00ea01cc0898188803b00043db400b850e4864410854f06da4abc30d40018fd20254005855f003a1a9400088310ac6205420f87a28003000400585650ac601e4039807724161f0c40282a323ea114c17289bb105100762af87db003a482c2b18ada803b157c3ed807500f2158c9078162801b045c56d400b8016157c3fc400b8ac6482c3fb400180f201cc03b80010abe002c006801d1afa1c9c048925f08aa4f5c9c583ab0046042c2d8829481230244000801d0e4e01cc03c80771afa002c04e8d99242619a204ec079003a01cc000809d1b6a157c005800d1b621b2c09d409d8aca)) (q (ReplayFast.packedGroup 6 0x41ec3258139242a2edc1e0808f0516064c11d84d4811f41ec02893d5011302040198191204102062b284390066020410e934d00e747b4039408189aa157c21c8081010e17f46038c1f17be19347784083850e022415b870f060608cc041408981120234041c14b02d605a40784081810e092203fc63b030901ce7f38a3880cb0c1402bca871a5101160c882ae80830104022803900e501166a8804306fa07540198e2127ba15a40228b9b0b1628c44d28adb27724dc2022d3dd00820df48e786ad019601fc0398d5100862cc415382dd036501060208d11008622f402086ab0c961b741be80cb1306020c60a856900860ea40f9803303aa0114a4c839e808b4a5458d803303aa5264a008056808301041a58043074a0e8435683a9047a473c71086df016a07cc06f80ed0c4215a40228ad500862bfc04f8b1a80bb15445184045917a0754019804500af2ffc5548a310ed62692022c03303aa0e7c45e805d00ca1d8c022852300ae2c9a032c03303aa0e7c35688bd007212f40e194431fee04a42968d6b1492289202ec033073e1ab428e84f3008a00e40e1944305d23fdc0ee8081023901163b18a491682270482f8c16808301140208a110e7e0194137404180820c048f4837f0dce011607283a88083010c98a8b1104721804019839300ba0194a318f47011e02641378041008a365412282d1019a080479892bd06e5026610e82091d1239cc95e8a1d1e4e2892047cf4704e209a477c80411d12365408d8f3080cb0c341d4405d84724c540f740498bd2343a021c04907ea010c02e85612061017602480430aca1ab402e806506fa4c6c36e835320660c8c196406580921354024822b0092010c0328b61098e3f42032c04316c20124175859d0d5a1ac4019869b064a08340f685610a6a5072021d07b00ba012426a808f00861ab4019859d00ca08a47fb408f80921ab41be931b0dba023c05d8995042a07cc253408f80921354356837d0dba4c6c02e803306a640cc72590390646159c68d91aa809308940198a33044a012445a8a23136501fe36f84970db9019e306865480930124358806703de0894157406780ce04fc18493eb0142500c03f808f28320e047f280990dfe4ea2047c06701421ec409d407f86fa31b498b80a51a31019e024806700fe1ac4478407f844a012414486b10066147454b86ad097a04a403cc5610131019e11280491d021ad4358807d280607ba024c22500f20df4024805102550126355805d00f20df403382250092412c3588033025e14d42bc8e2b1baa17f4506833280f31aac11286dd0c9604aa03bcfdd0d71017e29586b280bb15dc02f86ad00ba089436d863b130607aa02fc22500ba017c2ad855f00fa255c5e7821915b9017e11280331466017602e8221293238841c080770aba017c26a40778d5a157c6e684c902ea3d0c080405f8d5a00cc1148491087e4bc437d864b0202049c10693f280bb00cc11094990d1215dc77a855d09aa4bc41068100805b224c49c811514a90046019802d1aa2163c00892e90a3a1a94a4485690aee050402e805f00ee2c9455b8329156501de5658ae924a22bea02fc02d1aa2118c000809a80bb00b42318001115e00b43529489002215dc0a088b111660ca4456402d805a01dc03c80110aea157402f402d80f200444a1802d05be4882016c01103a2072c06080791422118c4a1874500be00b416f8c13247a12648dc86790796031403f851d142202fc12981d1039e15a42998d3f04be0f3c2e284bf079a043c02e89cf07fe137404788e880bb162402e40798022453c20892b880ef3cd4008405f802200b44a1804b896201845f1403b997201da008c07908c600cc508830f06220bf403f85330d52031469f825f079e4cf48f985c50d2a164c34b859f0e8a0f0c28d842b1d8a1b0c09e865906d605b40968011034e159c22f832d08ca03cc33b89ff0c4211bc0c0803a802304b403c830f06220bf403f86a90a6634fc1e7869504be4cf42cf83c30a3604f432c816d0d2e118c50891f30e8a3b141b586c3006617142158593018a42c40258011220a19dc4ff832d02fe188423780f300770c7c02f8375139e0edc14789d5037a06fc0f4858503ce2afc0af908d02ae081416384d31ba600ec13e412d80f20c3c18882fd00fe1aa469f83cf0d2a097c99e859f0786146c09e865902da1a5c2318a1123e61d14762836b0066171421580c5025a42c418f8375139e0a3c9a181bf0b0a054467d416d96a644e2096c07900fe14cc69f83cf0d2e118c508825f23e61d143548695267a167c1e1851b1d8a0c3c17e8311027a1b0c01985c50856031440881a7025904f641e91b324bd04b632c836b0eea0dd42328566818b098413291b50b7d01fe21d922880f319fc03c80e90a5101e603f90170cfe284433c8f1304d601e460992a90b36420c18b92e704de0d2c32285010476087428e8499065a064c7f281090712074c0ea832b006616445184079847619fc50886790916118c1a18e03018a01e48c7812d259e115c70b412d8a66460a03cc48b051a3a7403c40c58c6e464203fc0c5027a031433f845900fd0316937812d00ff19e433f901724de34d41a591ab033616f434b85930d2a118c2e28509043a00cc35d86210a66146c03f84ad018a02ec1da914b0c06273c1db828f13aa0e8c0f48abf02af) (q (ReplayFast.packedGroup 6 0x3f8c9ff868f0b560af201fca0d142229da01ac5ef2541002e0ca821f0335000600085610002002c0338173000d002e00080a700ce002c003822d007d002e0338e75037a014c10e80890fe2073a000c0a723e20004053836d00ce0874005838507061ab4042813302e6019401a400b8002029c1b6806b02c639d40de81cf0b2a087400581b70b6d002e0e78e75037a1a8c2ca821d0b6e1b3c06e8621110e1ffc02f8697001501ae033821d00660004053836d026605cc01a806b037a024c0ae816f00be02349e9819102be18aca24409382660da418b92910656052a035c06706da000410e813302e600d42af80a700ce0db4000821d026605cc01a813500be01ac0ae83ab027e132c172808d27a60e5c0c9408d95b6024c0ad406b80ce0db4000821d026605cc01a80a700d60da40b8808d1f9d04d619182cc806b073c01a8c7f026905c60338c3707ee2eec0ed413f8f3a17746464001806615940538001183a073a000c55d00be029c0338001026639d40de836d0bde16542d785b307aa05c456d400186da180400040a7860a029a09ac13515b5029e143813304e605cc09f81ce8003157402f806702e615840e7817114622b6c00080a682e3073c47c8135956a414c09a4035806a0e640c9413f87b219e2035c3050cfe174433c406782760c241bc8393038e14d45cd806702fe15940d883e700d6068c0d2819d00e23a32035c3091ea20f5c1c98297195e3684131825719e23c6c035831a80cf06841eb813b173614d41848379035a04bc09f8e1507ce11ac03383b908ca32bc13183c8827f073c1ea816c827704ec0b881d1195e01c465785630ab60c2409f93eb04d6122ca0380e31fc60844a2a8e1083a304ec0b882db04e60de40e7820b027e4fac2b0862122a222541c8828710be04ca0b8c5610b5104ee2b1941902e2443c09d4171a83202fc2b081708237079408d40018002521a0e7c00116110176000805c839b000418a40fd800203f20e3c001117900d60008034838700041dd411f8002047a0e0c001098106f60008b10836f000417a41b580020bfa06ec00101b906ce00082e88363000444241ad80021d8a058c001016106ae000856a835300042ff419f80022b520cdc00113f106560008a62832700045a7419180022e9a0c0c001130105e6000893282eb000451d416d80022b920b5c001143105a60008afe82bf00045e1415b80022fda0abc0011561052e0008aa2829300044f3414180022c6a09ec001128d04e6000895e826b00044c6413380022c5a096c51f037104ae2bb805e8253156c02f4127856a12e40d341219e8225d208ec52d1bdd046e62086288203157c02f40938ada14fc5fd4077820201dc20983fd1b523c0c14f8f5680ef01dc04984071b460a7c77f41018202046c2008f4f1dfa0a7c6cf411b9eb23c1414f8db68203369c7aa829f1e0103ce0798ed91dd2100476840f381e63b5c2038ece81e7104c1fe8edc813f10c469140998b3a1a6a01ececb04d600f412a402386ee0e8c011841b02a21442011c099004614ec2d24023804633fa04ccced080233e2049cefb053e3672043cc970a7633b203bcf53080e3d32039d2ed01aa0b2426d887e80ab166c967850b0132460c31340438032006c2d64001a0960004021821d006601ca021c4d5008501462ae805e800300049a68cbd008647cc0228001269a027a000c04307ea010c83d800123e60114267904b0d6d0116115823504761674a2a80931522064a021c045010e010a022c2bb0087010c55d9013008a2bdc01c89df21da2c1c028805515550146022901300720d3c03b907b0bea014458140f18c761b6a022c045269a27da021c2251fba481c02182251615032e451873e815b12948ff405f806628bc574805f0ac62b6450188b0811f0f4448e407d843e0fba02fc033145e017c57488b10d521af42998a0315b1017e574805f15e501e62b0800680bf01e402f907b02922a4c57a407983222baa02fc03300fa023c0658a7f132e2cac02f8c1726ca2f24861821d00f1017e595805f16c6265c0f293290159032e04780cb00be259c09a88c68197023c03e895303ca032c57a84a50c5e03c471a859081e312940f28a430b22283c01c8178819707949948aa6811f00cc518807d155226445be88f280fb023c03e805f006628bc55b8ae915e207940658aef1486414c1ce89db06da0b9406f8273273e2bb49ea89d115d6271c57a40df86c60d9c18b815d0a5e0caa065c033145e017c55b8af103ca414c521836d13b620841ce831705ca1552047c07d15e2017c55b8ae915e60794317407d932e017c4b38991094a469c437405f9d462bcc0218af518ae3a8c02f807d182e0644603407d80be023c0c880cb00fa393c2fa8c028197010c1c58af480bf017c047cea315e5017e0218af500be2bc41bc895315d2276c0658ac880bf2bc40218af50d3e023c03e805f15d1032e295849f246a13849694055a0f6048402a907a818b045c0ad40b595b64ccc51840a581724fca04fc0452059026e1b784488133166c3538280811f16742de8465256102261bc822d032a00fe01f8259235502061288fc926850116022907a80ff04cc21440458102023c04486ad006601fc022819115ed01163588099008a26d49b282d681330644519408fa69a022427290152355022635680890b36) (ReplayFast.packedGroup 6 0x252c02992ff0922032c01d81bc802b33ec7e58e930836054429d8fb11db23f1c8a0809101320092009c9ef038e013c2b08005036612bc7c18e05002602bc66c8155081e022c7bf401393de158400281b3095e004ca4b80e523e6507c76a80bd0ac61ec4a2d401380e227bc0e3804f0ac200140d984af002638147c18ebb028a054c7218f7f1d8a13f42808e83034e04a47c08f7501620174040853b08021df2004d1f3012e1df2002c001009e15844f78e07000a487c2e292cf0b7a46ac00486970d1e030c05b80c10786179c7018f79002a3cac76288410f260c3c1a681c0802b041c5de400589d2013c2b089ef00090026000804b003900160048015000a066200ac34d002900162dd8005038e04a4703800124424ac424588950036455c035805f00720ddc7628060802b07e408f8ec11d7a005420e80bf869a07e408f8eba817b06ac7c2404f8ac613bc275804f0b86103434785a10b36195c23e404f817a03ec277804f1f8902f627584ef1da616f2059cd050a763432054c16b26a228c2053c1c722ce05e2012c025002e46ec0298128814b12444a540a387b60f8c62f40a18a46474204bc4270265024e06780cd1bf9023646b829081030654089818080c334546848c9e808b044c09c401b93de005600a8561095d0056019801507ca073c1f0801b002e020424c83cd112a0114003808d0251001e09d8006808b1abc25e8489090e4e5a00ac033010215843578093002a166c6bd40158ac2024c04086af006635ec040927f0ac2024c35780010cca171c2d783dd267a4f540d488950686455c25880611fa2011486b87790722031c0748751002a18fc07e825701fa071c1a684e707260bcc5b982bf05823c22049c0810d5e12f404983dd0b361b52049c4bd00020204639916d0f3a222493f88950252017c0a1408d9296515409985970b6e4f140054089a46a04f2042d26b026502064f7807707be067c4f78077220600240b383cd093204e491a814880ef06f42f781ce80d712144a54067832a2ce40cd405f8a6e15fa02bc5370881014e29b8442808714dc0be40418ab2017a01fc16f00bd00f6261805e807301a407a40358d5a0382011c001024900868e083e8803b00044ff40098042000600486ad000219fc228831118d21b6c36f8385192900060118001141a3f8c02980bb0d5a0af40358321007e00741b4854d0085008e0008a0d00461a4c2ee8572804702840008a0d030a19d47f185e7056500067968000803b0e1405f904903964b82000c0010d5a1142000ca0d095600f4020801d052e062402b8e030cf2031c07680e301d2188415a82b904e608740008023037a04cc01a81ce8047087450686a50d7a1afc92f84f9004617ac03b80670a92010a011c6a50d7a497c27c834f0d8e199489983a30c0613f4040861f0046331401c4081835e0bc2000ce0301c60ae410e82b504e6196c33c862101d203b40c48a0d0dae000491c835b0d7a1afc06d8067010a01dc2b181271e82022203bc08100ed02166398d2c81030e8c04081611351020619f92a080cf05fc03383e71b9e3d0487f406789d613a46e74057941a2f4c8ea835100021b82020d4030ade03bc697403d86fa010498b812317a1007602b84ab017644947d3801d06a202cc05b8067007a01de4be89a112de273443b4067802200cc05d8a0d007a019c4d4897b125e27ea033c011006602ec506826b015213341fd801100661a9419e86bf21fe0e8c05c896b0bde0ddc433403d80221a9435f86bd006602ec506803d00be019c135833d0149019e1fd8dc7078a060a01ec6a5006614dc01e404382ee3fa40849046807b09ac01e84cd067a43fc1fd81771b9d007602b8a0d037a04cc02180ef003a073c2f793fb2541010e255804280af12ac0748043992a35948b9401d941a004400e40399c7e103c71e402399a233342008cce8013024c046806700721a940088a0d00661c2c35e83b500ae010c26384c509e6362c07886db10ae0a748c583a7010a1b8c35f807700120224011826300e2507c27f8081012e21fc8eb40978192003c16485ef25d902064b5824f06ca062a011ca0d0072004435280330d7a02341da870b00ae010c27986db10ae462c14e83a7010a024c07884c7098a019c6c5928500ee0024044889500be020401183a31152224c2b2896b28ba062a040c60d05a60af401e40778d4a1afc019801100ee0f9c1b882d90aca00bc04081bf12d622a4449945d10fd021601c86a5011a00cc35e8a0d0e16015c02184f3053a13142639257060a1dcc234889480af12041fd40438e1600e4049808d00ce1a940708043061602f42b38085012e053402b404380721a94070808d00661af41da851b0086283403580110d7e163c05380a305aa09940b280090919028e33f80a304d5029e27d84cd01fe0cf419240a39c765022021c03901261a940088a0d006650d41a483ed00320c9490b858f0085024e4f7803880ef495c0b280f304ca098c03884ff00ee062a046cd51007102260199255024204c4044826a80d7084c15e4067941a00e435280670aba0234019949900d61322046c6a5006608a42f1408980320af2035c4812601019e2c78039807210640994065806605d201cc157007200cc0ba8a0d037a166435680a3029100e6300818d039e28340de85ef00724b7c0b64053941a)))) (q (q (ReplayFast.packedGroup 6 0x3de2bd848b22e502a604683d507a230e2013c4a5093e02a200fc5ef103500660138019003d029e07b849f094a25fa033c06716010156025898680a708ac029404981620f541e880a6808f011c7de402580920092009c055002503f61de80128023004400940d781ae004a07dc049238103e60248631002503d6024862d002503ce412801281e31dfc00940ef8822004a076c049066d008602480210025008e011801281d7012418e40e580920fca071c04912d5038602483c681bf012414e40dd8092273a06dc04903f90366024918c81a701245a940d1a5d2004a067c0492471033602487228197012487340c9a29e004a063c6bd0025030e354801281831a9c00940bf8d4a004a05ec04912d102de0248b6a816701244b640b180922ad2057c049168d02ae0248a46815301245a640a780922d2204ec04912490266024838e812f01240fc40938092230a048c0491195022e0248a5280ef01244b7407580922332031c04916e9016602488aa809b012451440318092220a015c049157100760248b6e803700a40188dfd1c4e006c12e82631bea37c415f820300e2000c049829f006e40a434094911c52386c2e385f31b8e401463387c4803700c46fe8c7b01a60164045801b1c4e001400e841b0a0213e47098dc31c4a0ee48b583e7296606ec306802b009a3b2c2238f131be2000c714829f0586492a01bc037053e1cec39e86e90ea2088c2fc90ac8063012400980291c4e096c6fa825f1be2080c132803300621bbc38b9091268238a4354801b092a02446e187e51c12308c03188932126374c1aa81c91152294435e835d00db3d0c841403180620124014825b1bea097c6f8826518f6031c0688de500ee2d4c8e080751a62370c7048dd30ffa03e40554031809200a412d8df504be37c4101826518f600c4713841b00da007400d8e130a020ee46e1806301d62d4c8e080751a620fec7048dd30b8e0b2c5c8408b8116024600d85010039022e00e801b1b8600a46fe8e2718f6034c02c84f91c4a06ec0458df504ae39046f891f31c520b0c333848302160a5c14c84b71bf5022e0248e2718f6106c70983b9000a37f4123826b232a022c2b281f8811731ec6e187851bc90226025898a810f012c4c24081810202160258950810301142c64007800e00cc51680850b2216240ea856d02020202042c5231125007e13b801e81030124019806b0102001c4498085126e078408a8de4810b00cc003806b1126148c2a585908103001c29c852d006604bc087810100f7499c516407984ee027203bc04901d646c203ac04922b901ae025893a80cf12945ae406595b60f5456d800d0a4e1372025c04b15ba01240098033156a004456d850515c6290c4ec823500f501860098475002200cc538404b95b6012c5738049156a079402fc9d10025012e019804b00922ad40f28ae3145a061c217839913b20e74552836d05ca037c1398287138e2b82025c0330096012455a8a2d13b2141408d404b8092004c55a81e50d52017c02586bc80bf126492b405d8e2a204420087951bad014e1698bc4809f17bc238404b8a3a1642024cea3002501162b68100801b0034518403b9dfe3c141fe8f028013002401d8045008e106c0598c9c808f3edc29d8e8a808b10842098086807700ec210841319e500ee686841b1f7900260308a69082a0022014cd3f0025009655a80750935004e002801300c9005699180508027071c0b6811717364742005c00515b5001e0198a30800b15844f78005039e004c2fc814113de00140e78007004a158c0a48033002a021410f800b0052127c5184025839e0f4c0cf4015800a27bc00980770b4618e4a2a927f020611ca009c9ef002a06840ba8013043a001421681ce802b27bc2b180148027009400989ef0ac206ca012c9ef000a073c019802500760f4c2b080668077004c24c8033004a00ec4f780050b72073a012c9ef004a001403c403b93de00140e7856100160f4c96e92cb02663b940de4025802612649584015800a063a009c0330ac227bc0028013095e001c0e7856300ce0f4c00a802480730f4c96540138ac2004a014c1c70292087c518813d0a5a459a012c1c7015214b405393510112065200ac1c7010207341e980450111004e00989ef000a3c1400a8f83069a070c4f7800504ce073a00ac9ef038e3e0c1a681a10ac6020406c8e26802727bc00281cf002614740e38f83069a068400a8fbf07a606442b19167030100561b88c7307d6389c0238d0f009205448a08ee8802700144f781cf1fb2158c05f81c7034214b40c8805d07a6389c0888fbe80133a647ed853b1fa900164f7804f0ac200140d984af00260d341c9801500e2098c132825d26ee1714a0f80e50012000c6f88dfd1bea379414f915b02fe06d2004c013002a098c2e284e913de004c1a6801504c606840e3804f0ac2001490f8563079a02c402e8081001204a200ac9ef00260d340d081c7009e158400281b3095e005490f856307ca0f74508801d016201742968fd91a1617cc0a38029037a397408290bc803b31ec71184231c4d00560278561000a12bc4f781b3038e147400a866d0b2205a200ac9ef009e158400281b3095e12f428184fd0a02005400dcc7b1c4e103c70d40159d8a071c00a8d0f1f9a100c2748fbe802b04a400a8401081e33bc64e83dd0166) (q (ReplayFast.packedGroup 6 0x2b9a003c0071176000c00388bf002600340018007003a2204459926314860db406e8867003202ec8d580e7014622b200ec00d0026001c019801d168a22e200ec893013622a49ea93110ca222da009c00700b100360028007001a22bc45a812d1165003e03e8030801b22ec003c033000a001c009800f001a00140038117016207a4061800317ea006c93e400f800a004c003811715c6001408b80b1001e0032009c007000600145188a3d009a141451681e90a46162c0228a30801300145164007806600240098007000a28c42b880ac800f00140048003002602c4045852714621294003807b00a212ba009c5070013001400480b1014200ac004c005001200740f48013064e15c45719319018a01a402281590b2204bc04b813708420dda00ecafd0027030c009801b8a3a031a009c0050026474456d40138012003e00281e9001e148c04280810946272a007c00503d2292450189cb01090026002800315ce02845804003800a02fc0018013001e40ec05c8009025600f402080d30a350026002800901a2147405f801b01622b6c025878d10d9006e06891210005004e00480d10a3a057406b864f002615a409590570041004e76280bf015e01b428d400f81a201440048003079a1474991802080130014068801309fa13e42b4800300120404007932f226200cc28e8565095e11dc642805b005e23642c488b28027001400180090202003c99780bf0aca40ec8dd918301724d9a007c00303aa0f34068851d26460014058805f15b5002600480d7017e04ac01f80de8013001406b8003017e0024152800f01fe010c1f3849d132a020c8c7859d243623da007c005017e0d242ce904c8013159400280d7000602fc1f3903b008602ec0099311046a1a3434b80cf00fd000e00184af0aca00140688003095e014407b84b501d203e4019851d025e0024007801b00420f5400e92ed01c6135c638401da3564b3c011401b800a00cc09780d109f213f41d1802507aa038c2e2823b013e16f2007c00501a2000c1d884af00a203dc25a80e901f202fc0ae8ec501fe193c8268f430746146c4078024801300140688003093214740048adb004a1642004ca8f01a1000e002803301a21474007800900e203d4016801d034e0084033805b00c2009c05a801b000613741ea84131bee37cc6ff83d102f5009e068851d001e002403880f5005a00740d3802100ce016c03080350b2200ec78c8fbf1e9e367c77e8203004e524415f803680770f542e280e2806b0014068800900e203d4016800f003a069c01984a501c203546ef84131bd500860028adb004a49f4044401d800a00cc05f8975009e3d0c4c4400f805a002403880f50256003c0d3810f0aca00d442d80d0801f001400e80d109e6485c27c812b0af600b4004805b00e2018407a851d006602fc097805d008e00ec024846d25ee12cc01086150572003a024c005025e029c00d80a92645011e00280d109e600b400e84fd006604bc086800900e203d427c805d0ad2016c28e885d014e006c2c480b4805b0074068800900e2018407a80bf02ba3b1401686951e86146c095856920ae00ee0028adb016200d42b2802500bd00d60028adb016203442b4851d023a23642c4402d81ae02fc34d804f173e4134279803d0c9e03fc021885722e60d7c05282b50c3a012200ec0d10012019c02d807100c202fc34c86970b82011c2f282b9009e0074212802d0ad204ac01a91cf19124c74007c00500b601c403080f5017e01740d38583001e014c431809d083e24aa01ac00501a21a6434b8047005a0024027806100e2016c0198067017e179415c85c101ea147406580cd00ba069c2c1803b125e1c4c01280e10372038a016c0bf10ae025428d401d8d32007409580af00810076068800900e211b402d86970b82147400e800900e211b434b80471bd2013c030805b00ce02fc2f282b90d3200d4016801a809f001401980bf16b225d2016c005021e016c34b85c100e203d401980bf005a0a940278073034e41340218c37132a01ba027c005006628c444980d10a3a164408e80eb01da02c402780aa805b00140878033009201cc16480d525da00b4536806a809302fc0d380bb209a010a023c00500660344004805b0d2e170434c80710a3a13e405780d3008211b400e80470092023408e8064803b001401980bf11b200743c6806580ca2bda069c0d10e4a034a004c0d102ca1c9427a84f91e86420c057800901a70f046e38021250900260048040815f215c05f835d01ae037a013c5f30bde038400880e2803b009c05784a1003900a600283d50161004e009802880cf0974014406184ca00a202dc2630051015e12b802880a7012c4944017812e005c89980c900a6036c0e284f901b20592029c029000a016c06480d30066005c28e81d50aca04048ab819700ae002407a82650cfe014a02dc5650192008407e80170a3a0404002803303aa014e029859100ce162a029cadb264602a493340218bbe13e44c1401780524f54064801701e600840778856802f032404b80fb01a6166c2d7851d000a014c00b91f3235603c42859155043a0f34028831726462b6c45780b123fe0cac2528060802f00a400293d50b36004406080bb2732197c27a83f70bc2095c02d8ed5002e1dda033c56d00cd008e8b9848b004503fe06b8565286d) (ReplayFast.packedGroup 4 0x2a92009c0050026002400a804b07aa472a00ac013002a219c1ea891d001100560028084802700140098009010e00544bc808f10e50056002801a8027001400e8013003226a400b8009010e00549768873025e038c2eb80c4803b0014009801b810e002408c801923a2005628e851f0192306a009c0050032004c02a83d5000a006402a800905924382009c005010a0f54064851d0029003e002801301620064004800f003a02cc08c80c300350076004800501ca030400dc0c70a3a006a007c565001d006e00280b100521372007c007000a004c05883d50032003c05b80c90a3a0014058800925024c8c08080bc801f001400980b107aa003c00280b100122474049400f8026003c00280b107aa00248e5800501620f5400d80fd003a040403b8c7f043a053a00ec005065202c2007c005002602c41ea80050162002448e800e8037001405880190012247403a40138122001400c80630162030400d801280330014008801915ba22d42938005002200640048add13ea22d200cc01f000a17bc04280391395004e4fa8009800a01340038001112628c440f801300121594532849f23fd00260098a31008a00240268893263228c2009c005009a224c51881e9103e01ac04b812f002637ac26e84130b21004e002850480230044003400d800a))) (q (ReplayFast.packedGroup 2 0x1bfa005c00501921474001801300120f54080856506b2398c456400380160004001400b800a004c006800701fa0304063851d0012006c00580190176005c10f90c30029006608092570ada47ea002c01d0032001200ec0191606002400c83d5123a22da002c00515bd006e0028adc802f00144ec4015800a) (q (ReplayFast.packedGroup 1 0x3f428e800b001a02ec4fa8915121e223494688a8801b001c009800501fa0004a578f9f24ae0c142b286430c8a22548658c5d0132015c15a870d00f2) (ReplayFast.packedGroup 0 0x33002200240078013000a000c00380010192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34332 : (runProg 6 (evenMask 217) (s34332,get4 s34332 0) p34332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h61 h64 h69 h76 h84 h91 h94 h100 h107 h110 h112 h116
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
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
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34332 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4467,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5272,Z811,Z811⟩,⟨(R u36 Z1821 36),(R Z5822 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2719,(R Z7128 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z268,(R (R (R Z4769 u27 27) u76 76) u91 91),Z268,Z268⟩,⟨Z1053,Z5395,Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z6746 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R Z7353 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4883 u76 76) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),(R (R (R Z5493 u27 27) u91 91) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2224 107),(R Z6867 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3378,Z7547,Z3378,Z3378⟩⟩,⟨⟨Z653,Z5010,Z653,Z653⟩,⟨Z1589,Z5646,Z1589,Z1589⟩,⟨Z2459,Z6979,Z2459,Z2459⟩,⟨Z3822,(R Z7760 u28 28),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4571,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),Z5305,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1837 36),(R Z5841 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2825,Z7158,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4795 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5416,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2042 36),Z6780,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3020 57),Z7416,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z472,(R Z4903 u76 76),Z472,Z472⟩,⟨(R u121 Z1279 121),Z5519,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z6888,Z2254,Z2254⟩,⟨Z3430,(R Z7616 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u110 Z691 110),(R Z5038 u112 112),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1638,(R Z5732 u112 112),Z1638,Z1638⟩,⟨(R u121 Z2542 121),Z7012,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4018 u76 76),Z7787,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4654 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z5334,Z909,Z909⟩,⟨(R Z1921 u69 69),Z5859,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2856,(R Z7249 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z331 71),(R Z4824 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R Z5440 u27 27) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7451 u28 28) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u107 Z532 107),Z4947,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5584,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6919,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3505,(R Z7680 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z736 71),Z5054,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z5751,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7046,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨(R (R Z4195 u27 27) u91 91),(R Z7813 u116 116),(R (R Z4195 u27 27) u91 91),(R (R Z4195 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4727,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z5370,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1957,Z6715,Z1957,Z1957⟩,⟨Z2876,(R Z7288 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z363 71),(R Z4857 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R (R Z5469 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z6849,Z2166,Z2166⟩,⟨(R (R Z3261 u125 125) u128 128),Z7475,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z620,(R (R Z4965 u27 27) u91 91),Z620,Z620⟩,⟨Z1490,Z5628,Z1490,Z1490⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6940,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3645,(R Z7736 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z771,(R (R Z5217 u27 27) u91 91),Z771,Z771⟩,⟨Z1756,Z5777,Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z7075,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4345 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4527 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5285 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1825 36),Z5826,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7140,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z287,(R Z4776 u76 76),Z287,Z287⟩,⟨Z1064,(R Z5401 u112 112),Z1064,Z1064⟩,⟨(R u71 Z2012 71),Z6756,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7370,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4887 u76 76) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,(R (R Z5497 u27 27) u91 91),Z1223,Z1223⟩,⟨(R u107 Z2232 107),(R Z6872 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3386,Z7569,Z3386,Z3386⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5017,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R Z1601 u91 91),Z5650,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6988,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3854,Z7769,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z892 84),(R (R Z5314 u27 27) u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,(R Z5845 u112 112),Z1893,Z1893⟩,⟨Z2834,Z7166,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4799 u27 27) u76 76) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,(R (R (R Z5424 u27 27) u91 91) u112 112),Z1103,Z1103⟩,⟨Z2050,Z6785,Z2050,Z2050⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7427,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z486,Z4927,Z486,Z486⟩,⟨Z1296,Z5562,Z1296,Z1296⟩,⟨Z2258,Z6892,Z2258,Z2258⟩,⟨Z3446,Z7639,Z3446,Z3446⟩⟩,⟨⟨Z705,Z5042,Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5737 u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),(R Z7020 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R Z4026 u76 76),(R Z7792 u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4666 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5342,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1925,Z5863,Z1925,Z1925⟩,⟨Z2860,(R Z7263 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4831 u76 76) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R Z5456 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6824,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3228,Z7457,Z3228,Z3228⟩⟩,⟨⟨Z550,Z4951,Z550,Z550⟩,⟨(R u84 Z1435 84),Z5602,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u110 Z2325 110),Z6924,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3521,Z7697,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),Z5198,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5765,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z7051 u116 116),Z2619,Z2619⟩,⟨Z4263,Z7823,Z4263,Z4263⟩⟩⟩,⟨⟨⟨Z141,(R Z4738 u76 76),Z141,Z141⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5375 u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u110 Z1965 110),Z6725,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2888,(R Z7297 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z367 71),(R Z4863 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1196,(R (R (R Z5481 u27 27) u91 91) u112 112),Z1196,Z1196⟩,⟨(R u110 Z2173 110),Z6855,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3321,(R Z7481 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z628,(R Z4984 u112 112),Z628,Z628⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5632 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2401,(R Z6944 u116 116),Z2401,Z2401⟩,⟨Z3661,(R Z7740 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z777,(R (R Z5221 u27 27) u91 91),Z777,Z777⟩,⟨(R Z1760 u100 100),Z5781,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,Z7079,Z2665,Z2665⟩,(R (R Z4363 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4546,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5291,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1829 36),Z5832,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2758,Z7146,Z2758,Z2758⟩⟩,⟨⟨Z293,(R Z4782 u76 76),Z293,Z293⟩,⟨(R Z1073 u69 69),Z5405,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2019 71),Z6761,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z7377,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z450,(R Z4891 u76 76),Z450,Z450⟩,⟨(R u84 Z1227 84),(R (R Z5501 u27 27) u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2236 107),Z6878,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3413,(R Z7592 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5029 u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1605 u91 91),Z5713,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6996 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨(R Z3947 u112 112),(R Z7774 u116 116),(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4623 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5320 u27 27) u91 91) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1898,(R Z5849 u112 112),Z1898,Z1898⟩,⟨Z2848,Z7191,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4805 u27 27) u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),(R (R Z5429 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6790,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3071,Z7437,Z3071,Z3071⟩⟩,⟨⟨(R Z490 u76 76),Z4933,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5572,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2262 36),Z6896,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3471,(R (R Z7650 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z5046,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5741,Z1659,Z1659⟩,⟨Z2576,Z7024,Z2576,Z2576⟩,⟨(R Z4042 u76 76),Z7798,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4679,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z5348,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5867,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2865,(R Z7270 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z339 7),(R Z4835 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R Z5460 u27 27) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R Z6837 u116 116),Z2145,Z2145⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7463,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z557,(R (R Z4956 u27 27) u91 91),Z557,Z557⟩,⟨Z1461,Z5609,Z1461,Z1461⟩,⟨Z2332,Z6928,Z2332,Z2332⟩,⟨Z3547,Z7708,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),Z5204,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1723 36),(R Z5769 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2651,Z7061,Z2651,Z2651⟩,⟨Z4307,(R Z7828 u116 116),Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4744 u76 76) u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5379,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6733,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7302,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z386,(R Z4867 u76 76),Z386,Z386⟩,⟨Z1206,(R (R Z5485 u27 27) u91 91),Z1206,Z1206⟩,⟨(R Z2186 u122 122),Z6859,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3352,Z7508,Z3352,Z3352⟩⟩,⟨⟨Z637,Z4988,Z637,Z637⟩,⟨Z1563,(R Z5636 u112 112),Z1563,Z1563⟩,⟨(R Z2426 u43 43),Z6964,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3750,(R Z7744 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z787,(R Z5240 u112 112),Z787,Z787⟩,⟨Z1765,Z5785,Z1765,Z1765⟩,⟨Z2671,Z7090,Z2671,Z2671⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4562 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5296 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1833 36),Z5837,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7150 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4791 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1077,Z5412,Z1077,Z1077⟩,⟨Z2030,Z6772,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z7390 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R Z4896 u76 76),Z459,Z459⟩,⟨(R u57 Z1242 57),(R (R Z5505 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2240 107),Z6884,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3424,Z7607,Z3424,Z3424⟩⟩,⟨⟨Z683,Z5034,Z683,Z683⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5726,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),Z7003,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4006 u76 76),(R Z7780 u116 116),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),(R (R Z5324 u27 27) u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1909,Z5855,Z1909,Z1909⟩,⟨Z2852,Z7198,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4809 u27 27) u76 76) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5436 u27 27) u91 91) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2083,Z6811,Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7447 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z514 u27 27),Z4941,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1328,Z5576,Z1328,Z1328⟩,⟨Z2308,Z6900,Z2308,Z2308⟩,⟨Z3498,Z7668,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),Z5050,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5746,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7032 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4094 u112 112),(R Z7806 u116 116),(R Z4094 u112 112),(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4699,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),(R Z5366 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,Z5871,Z1951,Z1951⟩,⟨Z2872,(R Z7276 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4852 u76 76) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R (R Z5465 u27 27) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6843 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3257,Z7469,Z3257,Z3257⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R Z4961 u27 27) u91 91),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5613,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2347 u125 125),(R Z6936 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3610,(R Z7725 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z762,(R (R Z5212 u27 27) u91 91),Z762,Z762⟩,⟨Z1732,(R Z5773 u112 112),Z1732,Z1732⟩,⟨Z2657,Z7071,Z2657,Z2657⟩,⟨(R (R Z4327 u27 27) u91 91),(R Z7844 u116 116),(R (R Z4327 u27 27) u91 91),(R (R Z4327 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4748 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z5391,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z6741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7337,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4879 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R (R (R Z5489 u27 27) u91 91) u112 112),Z1212,Z1212⟩,⟨(R u107 Z2220 107),Z6863,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3372,(R (R Z7529 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z649 u69 69),Z5006,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1581,Z5640,Z1581,Z1581⟩,⟨Z2443,Z6973,Z2443,Z2443⟩,⟨Z3795,(R (R Z7752 u28 28) u116 116),Z3795,Z3795⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5266,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u107 Z1808 107),(R Z5817 u112 112),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u36 Z2678 36),Z7107,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4514,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z5273,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1822 36),Z5823,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2735,(R Z7130 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z269,(R Z4771 u76 76),Z269,Z269⟩,⟨Z1054,(R Z5397 u112 112),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z6749,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z7357 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4884 u76 76) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),(R (R Z5494 u27 27) u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2225 107),Z6868,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3382,(R Z7550 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z654,Z5011,Z654,Z654⟩,⟨Z1594,Z5647,Z1594,Z1594⟩,⟨Z2461,(R Z6980 u116 116),Z2461,Z2461⟩,⟨Z3823,(R (R Z7761 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4573,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z5309,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1838 36),(R Z5842 u112 112),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2826,Z7163,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),(R Z4796 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5417,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2044,Z6782,Z2044,Z2044⟩,⟨(R u57 Z3029 57),Z7418,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z476,Z4921,Z476,Z476⟩,⟨(R u121 Z1280 121),Z5540,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z6889,Z2255,Z2255⟩,⟨Z3441,(R Z7625 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u110 Z693 110),(R Z5039 u112 112),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1640,(R Z5734 u112 112),Z1640,Z1640⟩,⟨(R u121 Z2544 121),(R Z7014 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z4019 u76 76),Z7788,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4655 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,Z5336,Z910,Z910⟩,⟨(R Z1922 u69 69),Z5860,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2857,(R Z7252 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z332 71),(R Z4827 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z5441 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6818,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7453,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4948,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5598,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6920,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3506,(R Z7692 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z739 71),Z5056,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z5752,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7048,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z4215,(R Z7815 u116 116),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),Z5371,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u110 Z1959 110),Z6716,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2877,(R Z7290 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z364 71),(R Z4860 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R (R Z5470 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u110 Z2167 110),Z6851,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z3263 u125 125),(R Z7477 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z621,Z4977,Z621,Z621⟩,⟨(R (R Z1495 u94 94) u125 125),Z5629,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6941,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3647,(R Z7737 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z772,(R (R Z5218 u27 27) u91 91),Z772,Z772⟩,⟨Z1757,Z5778,Z1757,Z1757⟩,⟨(R Z2662 u116 116),Z7076,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4347 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4535,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5287,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1826 36),Z5827,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7141,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z289,(R (R Z4777 u76 76) u112 112),Z289,Z289⟩,⟨Z1067,(R Z5402 u112 112),Z1067,Z1067⟩,⟨(R u71 Z2013 71),Z6757,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z7372,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4888 u76 76) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,(R (R Z5498 u27 27) u91 91),Z1224,Z1224⟩,⟨(R u107 Z2233 107),Z6874,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3388,Z7580,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5018,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1602 u91 91),Z5652,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6990 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3866,Z7770,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,Z4582,Z35,Z35⟩,⟨(R u84 Z894 84),(R (R Z5316 u27 27) u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,(R Z5846 u112 112),Z1894,Z1894⟩,⟨Z2836,(R Z7168 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4800 u27 27) u76 76) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R (R Z5425 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2059,Z6786,Z2059,Z2059⟩,⟨(R u121 Z3055 121),Z7429,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4930 u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5563,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2259 36),Z6893,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3447,(R Z7641 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),Z5043,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5738,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z7021,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R Z4030 u76 76),Z7793,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4667 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z5344,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z5864,Z1928,Z1928⟩,⟨Z2862,Z7265,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z336 7),(R Z4832 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5457 u27 27) u91 91) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z6827 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,Z7458,Z3231,Z3231⟩⟩,⟨⟨Z551,(R (R Z4952 u27 27) u91 91),Z551,Z551⟩,⟨(R u84 Z1438 84),Z5604,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u110 Z2326 110),Z6925,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3524,Z7698,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),Z5200,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5766,Z1706,Z1706⟩,⟨Z2620,(R Z7058 u28 28),Z2620,Z2620⟩,⟨Z4270,Z7824,Z4270,Z4270⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4740 u76 76),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5376,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u110 Z1968 110),Z6726,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2897,Z7298,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z368 71),(R Z4864 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,(R (R Z5482 u27 27) u91 91),Z1197,Z1197⟩,⟨(R u110 Z2175 110),Z6856,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3322,(R Z7484 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z631,Z4985,Z631,Z631⟩,⟨(R Z1499 u125 125),(R Z5633 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2403,Z6955,Z2403,Z2403⟩,⟨Z3663,(R Z7741 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z779,Z5233,Z779,Z779⟩,⟨(R Z1761 u100 100),Z5782,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2667,(R Z7080 u116 116),Z2667,Z2667⟩,(R (R Z4367 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4551,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5292 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1830 36),Z5833,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2761,Z7147,Z2761,Z2761⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z4784 u27 27) u76 76) u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1074 u69 69),Z5406,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2021 71),(R Z6762 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z7378,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z452,(R Z4892 u76 76),Z452,Z452⟩,⟨Z1228,(R (R Z5502 u27 27) u91 91),Z1228,Z1228⟩,⟨(R u107 Z2237 107),(R Z6879 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3415,(R (R Z7595 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z679,Z5031,Z679,Z679⟩,⟨Z1606,Z5714,Z1606,Z1606⟩,⟨Z2507,(R Z6997 u28 28),Z2507,Z2507⟩,⟨(R Z3974 u76 76),Z7775,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4627,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R (R Z5321 u27 27) u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1900,(R Z5850 u112 112),Z1900,Z1900⟩,⟨Z2849,(R Z7192 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4806 u27 27) u76 76) u91 91) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5432 u27 27) u91 91),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2080 u112 112),(R Z6791 u116 116),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7444 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z491,Z4935,Z491,Z491⟩,⟨Z1316,Z5573,Z1316,Z1316⟩,⟨(R u107 Z2271 107),Z6897,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3472,Z7652,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),Z5047,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5742,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7025 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4047 u76 76),Z7799,(R Z4047 u76 76),(R Z4047 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z969 u91 91),Z5351,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5868,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2866,Z7273,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z340 7),(R Z4836 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R Z5461 u27 27) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z6839 u28 28),Z2151,Z2151⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7464,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z559,(R (R Z4958 u27 27) u91 91),Z559,Z559⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5610 u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2334,Z6929,Z2334,Z2334⟩,⟨Z3548,(R Z7710 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z754,Z5206,Z754,Z754⟩,⟨(R u36 Z1724 36),(R Z5770 u112 112),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2652,Z7063,Z2652,Z2652⟩,⟨(R (R Z4315 u27 27) u91 91),(R Z7830 u116 116),(R (R Z4315 u27 27) u91 91),(R (R Z4315 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5380,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6737,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7303,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z387,(R (R Z4876 u76 76) u112 112),Z387,Z387⟩,⟨(R Z1207 u20 20),(R (R Z5486 u27 27) u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2216 107),Z6860,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3353,(R Z7510 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z644,Z4989,Z644,Z644⟩,⟨Z1577,(R Z5637 u112 112),Z1577,Z1577⟩,⟨(R Z2427 u43 43),Z6965,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3754,(R (R Z7746 u28 28) u116 116),Z3754,Z3754⟩⟩,⟨⟨Z798,Z5245,Z798,Z798⟩,⟨(R Z1791 u43 43),Z5786,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u36 Z2672 36),(R Z7093 u116 116),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4563 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z5298,Z859,Z859⟩,⟨(R u36 Z1834 36),(R Z5838 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7153,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4792 u76 76) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1079,Z5413,Z1079,Z1079⟩,⟨(R u36 Z2035 36),Z6773,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7393 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z461,(R Z4899 u76 76),Z461,Z461⟩,⟨(R u121 Z1268 121),(R (R Z5506 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2241 107),Z6885,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3425,Z7608,Z3425,Z3425⟩⟩,⟨⟨(R u110 Z685 110),Z5035,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5728,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z7007 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4007 u76 76),Z7781,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4647,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),(R (R Z5325 u27 27) u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1914,Z5856,Z1914,Z1914⟩,⟨Z2853,(R Z7200 u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4810 u27 27) u76 76) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R (R Z5437 u27 27) u91 91),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6813,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,(R Z7448 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z515 u43 43),Z4942,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5578,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2310,Z6909,Z2310,Z2310⟩,⟨Z3500,Z7673,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),Z5051,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5748,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z7036 u116 116),Z2596,Z2596⟩,⟨Z4102,Z7808,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4705,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),Z5367,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u110 Z1952 110),Z5872,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2873,Z7278,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z344 7),(R Z4853 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5466 u27 27) u91 91) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6844 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7470,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z4962 u27 27) u91 91),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1484,Z5615,Z1484,Z1484⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6937,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3611,(R Z7728 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z768,(R (R Z5214 u27 27) u91 91),Z768,Z768⟩,⟨Z1744,Z5774,Z1744,Z1744⟩,⟨Z2658,(R Z7072 u28 28),Z2658,Z2658⟩,⟨(R (R Z4339 u27 27) u91 91),(R Z7846 u116 116),(R (R Z4339 u27 27) u91 91),(R (R Z4339 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z247,(R Z4749 u76 76),Z247,Z247⟩,⟨Z1046,Z5392,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z6743,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7338,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4880 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1213 84),(R (R (R Z5490 u27 27) u91 91) u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2221 107),Z6864,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3373,Z7539,Z3373,Z3373⟩⟩,⟨⟨(R Z650 u69 69),Z5007,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1582,Z5641,Z1582,Z1582⟩,⟨(R u107 Z2444 107),Z6975,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3800,(R Z7754 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R Z808 u112 112),Z5267,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1814 u100 100),(R Z5819 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2680 36),Z7113,(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4443 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5275,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1823 36),Z5824,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7132 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z270,(R Z4773 u76 76),Z270,Z270⟩,⟨Z1056,(R Z5398 u112 112),Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z6753,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R Z7358 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4885 u76 76) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),(R (R Z5495 u27 27) u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2226 107),Z6869,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3384,(R Z7559 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z657,Z5015,Z657,Z657⟩,⟨Z1595,Z5648,Z1595,Z1595⟩,⟨Z2463,Z6981,Z2463,Z2463⟩,⟨Z3824,(R Z7762 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),Z5310,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,(R Z5843 u112 112),Z1871,Z1871⟩,⟨Z2827,Z7164,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z309 7),(R Z4797 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5421 u27 27) u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2047 36),(R Z6783 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3045 121),(R Z7421 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z483,Z4924,Z483,Z483⟩,⟨(R Z1282 u91 91),Z5547,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u36 Z2256 36),Z6890,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3443,(R Z7628 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u110 Z696 110),(R Z5040 u112 112),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1649,(R Z5735 u112 112),Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z7016,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z4022 u76 76) u112 112),(R Z7789 u116 116),(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4659 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,Z5338,Z915,Z915⟩,⟨(R Z1923 u69 69),Z5861,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2858,(R Z7253 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4828 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5442 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6822,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7454,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z547,Z4949,Z547,Z547⟩,⟨(R u84 Z1431 84),Z5600,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6922 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3517,(R Z7693 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5193 u27 27) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5761 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7049,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z4249,(R Z7817 u116 116),Z4249,Z4249⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4735 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),Z5372,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u110 Z1961 110),Z6723,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2878,(R Z7292 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4861 u76 76) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R (R Z5471 u27 27) u91 91),Z1182,Z1182⟩,⟨(R u110 Z2169 110),Z6852,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3317,Z7479,Z3317,Z3317⟩⟩,⟨⟨Z623,Z4981,Z623,Z623⟩,⟨(R (R Z1496 u94 94) u125 125),Z5630,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6942,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3649,(R Z7738 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z774,(R (R Z5219 u27 27) u91 91),Z774,Z774⟩,⟨Z1758,Z5779,Z1758,Z1758⟩,⟨(R Z2663 u116 116),Z7077,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4350 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4539,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5288,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1827 36),Z5829,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z7143 u116 116),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨Z290,(R Z4778 u76 76),Z290,Z290⟩,⟨(R Z1070 u69 69),Z5403,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2016 71),Z6759,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7373,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z436,(R Z4889 u76 76),Z436,Z436⟩,⟨(R u84 Z1225 84),(R (R Z5499 u27 27) u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2234 107),Z6875,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3390,Z7581,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5019,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1603,(R Z5710 u112 112),Z1603,Z1603⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6993 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3868,Z7771,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4583,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R (R Z5317 u27 27) u91 91),Z897,Z897⟩,⟨Z1895,(R Z5847 u112 112),Z1895,Z1895⟩,⟨Z2839,Z7171,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4802 u27 27) u76 76) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R (R Z5426 u27 27) u91 91),Z1108,Z1108⟩,⟨Z2072,Z6788,Z2072,Z2072⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7430,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4931,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5564,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2260 36),Z6894,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3449,(R Z7647 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z710 7),Z5044,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5739,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2556,Z7022,Z2556,Z2556⟩,⟨(R Z4031 u76 76),(R Z7796 u116 116),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4670 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5346,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1931,Z5865,Z1931,Z1931⟩,⟨Z2863,Z7266,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z337 7),(R Z4833 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R Z5458 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6831,Z2136,Z2136⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7459 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z553,(R (R Z4953 u27 27) u91 91),Z553,Z553⟩,⟨(R (R Z1443 u76 76) u91 91),Z5605,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u110 Z2328 110),Z6926,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3545,Z7705,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),Z5202,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5767,Z1712,Z1712⟩,⟨Z2623,Z7059,Z2623,Z2623⟩,⟨Z4275,(R Z7825 u116 116),Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4741 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5377,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1973 u118 118),Z6727,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7299,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4865 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R (R Z5483 u27 27) u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2177,Z6857,Z2177,Z2177⟩,⟨Z3326,Z7487,Z3326,Z3326⟩⟩,⟨⟨Z632,Z4986,Z632,Z632⟩,⟨Z1553,(R Z5634 u112 112),Z1553,Z1553⟩,⟨Z2404,(R Z6957 u116 116),Z2404,Z2404⟩,⟨Z3666,(R Z7742 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z780,Z5237,Z780,Z780⟩,⟨(R Z1762 u100 100),Z5783,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,Z7083,Z2668,Z2668⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4559,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5293 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1831 36),Z5834,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2764,Z7148,Z2764,Z2764⟩⟩,⟨⟨(R Z295 u69 69),(R Z4788 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1075 u69 69),Z5407,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2022 71),Z6764,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7381 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z453,(R Z4893 u76 76),Z453,Z453⟩,⟨Z1232,(R (R Z5503 u27 27) u91 91),Z1232,Z1232⟩,⟨(R u107 Z2238 107),(R Z6881 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3417,Z7598,Z3417,Z3417⟩⟩,⟨⟨Z680,Z5032,Z680,Z680⟩,⟨Z1614,Z5715,Z1614,Z1614⟩,⟨(R u57 Z2509 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R (R Z3990 u27 27) u76 76) u91 91),Z7777,(R (R (R Z3990 u27 27) u76 76) u91 91),(R (R (R Z3990 u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4631,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R (R Z5322 u27 27) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1903,(R Z5852 u112 112),Z1903,Z1903⟩,⟨Z2850,Z7195,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4807 u27 27) u76 76) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5433 u27 27) u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6807,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7445 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4937 u27 27) u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1317,Z5574,Z1317,Z1317⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6898,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3489,(R Z7658 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),Z5048,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5744,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7026,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4059,(R Z7801 u116 116),Z4059,Z4059⟩⟩⟩,⟨⟨⟨Z87,Z4691,Z87,Z87⟩,⟨(R u84 Z997 84),Z5363,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5869,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2868,Z7274,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z341 7),(R Z4837 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R (R Z5462 u27 27) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6840 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3254,Z7465,Z3254,Z3254⟩⟩,⟨⟨Z561,(R (R (R Z4959 u27 27) u91 91) u112 112),Z561,Z561⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5611,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2336,(R Z6930 u116 116),Z2336,Z2336⟩,⟨Z3550,Z7713,Z3550,Z3550⟩⟩,⟨⟨Z758,(R (R Z5208 u27 27) u91 91),Z758,Z758⟩,⟨(R u36 Z1726 36),(R Z5771 u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2655,Z7064,Z2655,Z2655⟩,⟨(R (R Z4318 u27 27) u91 91),(R Z7835 u116 116),(R (R Z4318 u27 27) u91 91),(R (R Z4318 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5381,Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z6738 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,(R Z7305 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z389 1),(R Z4877 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R (R Z5487 u27 27) u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2217 107),(R Z6861 u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3355,Z7518,Z3355,Z3355⟩⟩,⟨⟨(R Z646 u69 69),Z4990,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1578 u27 27),Z5638,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u107 Z2438 107),(R Z6969 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3756,(R Z7749 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z805 u76 76),Z5258,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u107 Z1802 107),Z5787,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u36 Z2674 36),Z7102,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4567,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z5301,Z864,Z864⟩,⟨(R u36 Z1835 36),(R Z5839 u112 112),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7154,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4793 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,Z5414,Z1082,Z1082⟩,⟨(R u36 Z2036 36),Z6774,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3018,Z7404,Z3018,Z3018⟩⟩,⟨⟨Z462,(R Z4900 u76 76),Z462,Z462⟩,⟨(R u121 Z1270 121),(R (R Z5507 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6886,Z2242,Z2242⟩,⟨Z3427,(R Z7610 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u110 Z687 110),(R Z5036 u112 112),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5730,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2538 121),Z7009,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R Z4010 u76 76),Z7783,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4650 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R (R Z5326 u27 27) u91 91),Z907,Z907⟩,⟨(R Z1919 u69 69),Z5857,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2854,Z7241,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4811 u27 27) u76 76) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R Z5438 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6814,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7449 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4945 u112 112),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5579,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6911,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3501,(R Z7676 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),Z5052,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5749,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7042,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z4103,Z7809,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4707,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),Z5368,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1954,Z6713,Z1954,Z1954⟩,⟨Z2874,Z7283,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z361 71),(R Z4855 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R Z5467 u27 27) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z6846 u28 28) u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7472 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R (R Z4963 u27 27) u91 91),Z599,Z599⟩,⟨Z1485,Z5616,Z1485,Z1485⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6938,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3613,(R Z7734 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z769,(R (R (R Z5215 u27 27) u91 91) u112 112),Z769,Z769⟩,⟨Z1746,Z5775,Z1746,Z1746⟩,⟨Z2659,Z7073,Z2659,Z2659⟩,⟨(R (R (R Z4342 u27 27) u91 91) u112 112),Z7847,(R (R (R Z4342 u27 27) u91 91) u112 112),(R (R (R Z4342 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨Z262,(R Z4750 u76 76),Z262,Z262⟩,⟨Z1049,Z5393,Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z6744,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7340,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4881 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1215 84),(R (R (R Z5491 u27 27) u91 91) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2222 107),Z6865,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3375,Z7541,Z3375,Z3375⟩⟩,⟨⟨(R Z651 u69 69),Z5008,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1583,Z5642,Z1583,Z1583⟩,⟨(R u107 Z2446 107),Z6976,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3818,(R (R Z7757 u28 28) u116 116),Z3818,Z3818⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5270 u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u36 Z1819 36),(R Z5820 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2683 36),Z7123,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4523,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5276,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1824 36),Z5825,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7133 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z285,(R Z4774 u76 76),Z285,Z285⟩,⟨Z1058,(R Z5399 u112 112),Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R Z6754 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R Z7368 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4886 u76 76) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R (R Z5496 u27 27) u91 91),Z1222,Z1222⟩,⟨(R u107 Z2228 107),Z6870,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3385,(R Z7562 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z663,Z5016,Z663,Z663⟩,⟨(R Z1600 u91 91),Z5649,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2472,Z6986,Z2472,Z2472⟩,⟨Z3825,(R (R Z7764 u28 28) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z5312,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1879,(R Z5844 u112 112),Z1879,Z1879⟩,⟨Z2830,(R Z7165 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z310 7),(R Z4798 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5423 u27 27) u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2048 36),Z6784,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z3046 121),Z7425,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z485,Z4926,Z485,Z485⟩,⟨Z1288,Z5549,Z1288,Z1288⟩,⟨(R u36 Z2257 36),(R Z6891 u28 28),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3445,Z7636,Z3445,Z3445⟩⟩,⟨⟨(R Z699 u94 94),(R Z5041 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1653 u94 94),(R Z5736 u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2548 121),Z7017,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4023 u76 76) u112 112),Z7791,(R (R Z4023 u76 76) u112 112),(R (R Z4023 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4663 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z5341,Z917,Z917⟩,⟨Z1924,Z5862,Z1924,Z1924⟩,⟨Z2859,(R (R Z7255 u28 28) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z334,(R Z4830 u76 76),Z334,Z334⟩,⟨(R u7 Z1143 7),(R (R Z5454 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6823,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3211,Z7456,Z3211,Z3211⟩⟩,⟨⟨Z548,Z4950,Z548,Z548⟩,⟨Z1433,(R Z5601 u112 112),Z1433,Z1433⟩,⟨(R u110 Z2323 110),Z6923,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3519,(R (R Z7695 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),Z5197,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5764,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z7050,Z2613,Z2613⟩,⟨(R (R Z4255 u27 27) u91 91),Z7818,(R (R Z4255 u27 27) u91 91),(R (R Z4255 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4736 u27 27) u76 76) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1017 84),Z5374,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1963,Z6724,Z1963,Z1963⟩,⟨Z2885,Z7295,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z366 71),(R Z4862 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,(R (R Z5472 u27 27) u91 91),Z1184,Z1184⟩,⟨Z2171,(R Z6854 u116 116),Z2171,Z2171⟩,⟨Z3319,Z7480,Z3319,Z3319⟩⟩,⟨⟨Z625,Z4983,Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),Z5631,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u110 Z2396 110) u112 112),Z6943,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,⟨Z3651,(R (R Z7739 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z776,(R (R Z5220 u27 27) u91 91),Z776,Z776⟩,⟨(R Z1759 u100 100),Z5780,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2664 u116 116),Z7078,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4359 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4545,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1828 36),Z5830,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2757,Z7145,Z2757,Z2757⟩⟩,⟨⟨Z292,(R Z4781 u76 76),Z292,Z292⟩,⟨(R Z1072 u69 69),Z5404,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2018 71),Z6760,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7375 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R Z4890 u76 76),Z440,Z440⟩,⟨(R u84 Z1226 84),(R (R Z5500 u27 27) u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2235 107),(R Z6876 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3412,(R Z7588 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5020,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1604 u91 91),Z5712,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2479 u64 64) u176 176),(R Z6995 u28 28),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,⟨(R Z3895 u76 76),Z7772,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4587,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,(R (R Z5319 u27 27) u91 91),Z899,Z899⟩,⟨Z1897,(R Z5848 u112 112),Z1897,Z1897⟩,⟨Z2847,(R Z7172 u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4803 u27 27) u76 76) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z5428 u27 27) u91 91),Z1114,Z1114⟩,⟨(R (R Z2077 u100 100) u112 112),Z6789,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7434 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4932,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5570 u112 112),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2261,Z6895,Z2261,Z2261⟩,⟨Z3470,(R Z7648 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),Z5045,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5740,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2560,Z7023,Z2560,Z2560⟩,⟨(R Z4035 u76 76),Z7797,(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4671 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),Z5347,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨Z2864,Z7267,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z338 7),(R Z4834 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R (R Z5459 u27 27) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2140,Z6832,Z2140,Z2140⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7461,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z555,(R (R Z4955 u27 27) u91 91),Z555,Z555⟩,⟨Z1447,Z5606,Z1447,Z1447⟩,⟨(R u110 Z2330 110),Z6927,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3546,Z7707,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),Z5203,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1713 36),(R Z5768 u112 112),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2632,Z7060,Z2632,Z2632⟩,⟨Z4283,Z7827,Z4283,Z4283⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4743 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5378,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7300,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4866 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),(R (R Z5484 u27 27) u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u110 Z2180 110),Z6858,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3351,(R Z7488 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z635,Z4987,Z635,Z635⟩,⟨Z1557,(R Z5635 u112 112),Z1557,Z1557⟩,⟨(R Z2423 u43 43),Z6959,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3670,(R Z7743 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z783,Z5239,Z783,Z783⟩,⟨(R Z1764 u100 100),Z5784,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u36 Z2669 36),Z7084,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4561 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5295 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1832 36),Z5835,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7149,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4789 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1076,Z5408,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6771,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z7383,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z456,(R Z4895 u76 76),Z456,Z456⟩,⟨Z1235,(R (R Z5504 u27 27) u91 91),Z1235,Z1235⟩,⟨(R u107 Z2239 107),(R Z6883 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3422,(R Z7603 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u110 Z682 110),Z5033,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5716,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),Z7001,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z3999 u76 76),Z7778,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),(R (R Z5323 u27 27) u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1905,Z5854,Z1905,Z1905⟩,⟨Z2851,Z7197,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4808 u27 27) u76 76) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5435 u27 27) u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2082 u100 100) u112 112),Z6810,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7446 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z493,Z4939,Z493,Z493⟩,⟨Z1322,Z5575,Z1322,Z1322⟩,⟨Z2295,(R Z6899 u116 116),Z2295,Z2295⟩,⟨Z3491,Z7659,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z720 7),Z5049,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5745,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7029 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4063 u27 27) u91 91),Z7803,(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z88,Z4695,Z88,Z88⟩,⟨(R u84 Z998 84),Z5365,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5870,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2869,Z7275,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z342 7),(R Z4849 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R (R Z5463 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6841 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3255,(R Z7466 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z564,(R (R Z4960 u27 27) u91 91),Z564,Z564⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5612,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2339,Z6931,Z2339,Z2339⟩,⟨Z3606,(R Z7716 u116 116),Z3606,Z3606⟩⟩,⟨⟨Z761,(R (R Z5209 u27 27) u91 91),Z761,Z761⟩,⟨Z1729,(R Z5772 u112 112),Z1729,Z1729⟩,⟨Z2656,(R Z7066 u116 116),Z2656,Z2656⟩,⟨(R (R Z4319 u27 27) u91 91),(R Z7838 u116 116),(R (R Z4319 u27 27) u91 91),(R (R Z4319 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4747 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5390 u112 112),Z1038,Z1038⟩,⟨(R u7 Z1987 7),Z6740,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7314,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4878 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R (R (R Z5488 u27 27) u91 91) u112 112),Z1210,Z1210⟩,⟨(R u107 Z2219 107),Z6862,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3357,(R Z7520 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z647 u69 69),(R Z5005 u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1579 u27 27),Z5639,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u107 Z2439 107),Z6970,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3757,(R Z7750 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5261 u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u107 Z1805 107),Z5788,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2677,(R Z7105 u116 116),Z2677,Z2677⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z5304,Z882,Z882⟩,⟨(R u36 Z1836 36),(R Z5840 u112 112),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2771 u125 125),(R Z7156 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4794 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5415,Z1088,Z1088⟩,⟨(R u36 Z2041 36),(R Z6777 u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3019 57),Z7407,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z464,(R Z4901 u76 76),Z464,Z464⟩,⟨(R u121 Z1271 121),(R (R Z5508 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2253 36),Z6887,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3428,Z7613,Z3428,Z3428⟩⟩,⟨⟨Z689,(R Z5037 u112 112),Z689,Z689⟩,⟨Z1637,Z5731,Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z7011,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4011 u76 76),(R Z7785 u116 116),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4651 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,Z5327,Z908,Z908⟩,⟨(R Z1920 u69 69),Z5858,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2855,(R Z7246 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4812 u27 27) u76 76) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z5439 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z6816 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7450 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4946,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1338 u122 122),Z5580,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6912,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3503,Z7679,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z733 71),Z5053,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5750,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7043 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z4115,(R Z7810 u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4722,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z5369,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u110 Z1955 110),Z6714,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2875,(R Z7285 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z362 71),(R Z4856 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R (R Z5468 u27 27) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6848,Z2164,Z2164⟩,⟨(R (R Z3260 u125 125) u128 128),Z7474,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4964 u27 27) u91 91),Z609,Z609⟩,⟨Z1487,Z5626,Z1487,Z1487⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6939,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3644,(R Z7735 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z770,(R (R Z5216 u27 27) u91 91),Z770,Z770⟩,⟨Z1755,Z5776,Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z7074,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R (R Z4343 u27 27) u91 91) u112 112),(R Z7849 u116 116),(R (R (R Z4343 u27 27) u91 91) u112 112),(R (R (R Z4343 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨Z267,(R Z4768 u76 76),Z267,Z267⟩,⟨Z1051,Z5394,Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z6745,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7347,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4882 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1217,(R (R (R Z5492 u27 27) u91 91) u112 112),Z1217,Z1217⟩,⟨(R u107 Z2223 107),Z6866,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3376,(R Z7544 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z652,Z5009,Z652,Z652⟩,⟨Z1588,Z5645,Z1588,Z1588⟩,⟨(R Z2451 u112 112),Z6978,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3820,(R Z7759 u28 28),Z3820,Z3820⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5271,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z1820 36),(R Z5821 u112 112),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2688 u20 20),(R Z7126 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34332 ok34332)
