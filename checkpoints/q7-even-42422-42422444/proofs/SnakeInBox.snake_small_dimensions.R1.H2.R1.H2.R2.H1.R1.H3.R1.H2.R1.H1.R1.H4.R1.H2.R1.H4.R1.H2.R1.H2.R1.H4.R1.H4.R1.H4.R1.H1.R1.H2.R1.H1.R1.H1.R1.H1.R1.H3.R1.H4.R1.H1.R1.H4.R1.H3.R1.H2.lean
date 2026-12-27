import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s12062 : Store4 := (node (node (node (node (node (lf 155653) (lf 8117504253868195217548) (lf 3441003) (lf 96760244649992)) (node (lf 1564831) (lf 123160135155916) (lf 136348502524004) (lf 7674638245168773726220)) (node (lf 12819226795) (lf 16175177933) (lf 1116985074618384424) (lf 855780692129726512)) (node (lf 4362592305) (lf 7449862207) (lf 1035933474257272896) (lf 4362592305))) (node (node (lf 9740061023700435124228) (lf 16040714439) (lf 3359103) (lf 91265370996744)) (node (lf 11476983971) (lf 6913040483) (lf 864791188308672540) (lf 891809487940616214)) (node (lf 132504104607919) (lf 1080995317913796782) (lf 8633941012189639344172) (lf 891820484265033796)) (node (lf 6778626117) (lf 3293463) (lf 1117004865827668044) (lf 6778626117))) (node (node (lf 1302673) (lf 1080987069898653840) (lf 92368037249064) (lf 891820483057057800)) (node (lf 1384489) (lf 128108608643271) (lf 136347495596060) (lf 999913472794427414)) (node (lf 135802505322663) (lf 1085498367919390896) (lf 8855301946572114755638) (lf 999907975236354118)) (node (lf 4765294601) (lf 3277113) (lf 1117019159478976596) (lf 4765294601))) (node (node (lf 5436219409) (lf 66526426882133) (lf 112159246434380) (lf 999913472794427400)) (node (lf 1417261) (lf 1117024664621465768) (lf 864783494143279144) (lf 8781505954281794551846)) (node (lf 12752076954) (lf 7986798679) (lf 1008906378800791606) (lf 12752076954)) (node (lf 129207314784459) (lf 3424599) (lf 9150621011627589025888) (lf 129207314784459)))) (node (node (node (lf 1597575) (lf 5436465227) (lf 3375473) (lf 5905760264)) (node (lf 14966841503) (lf 6376087639) (lf 864783491727163420) (lf 7674737324360576057356)) (node (lf 1450033) (lf 7584211051) (lf 1116985074618499112) (lf 891809489148756016)) (node (lf 1597507) (lf 3318163) (lf 1008911876090413120) (lf 1597507))) (node (node (lf 614411) (lf 6510223437) (lf 3506559) (lf 882798990016725000)) (node (lf 11544101026) (lf 15504007331) (lf 1008906378532012060) (lf 127556100014102)) (node (lf 106114751733905) (lf 1974385) (lf 1053936877918912556) (lf 8191291225207982391364)) (node (lf 1614018) (lf 3260711) (lf 123151745466452) (lf 1614018))) (node (node (lf 1695883) (lf 14698569923) (lf 1116985075625295912) (lf 999906875724562440)) (node (lf 3288670217) (lf 127008828350631) (lf 136347495727132) (lf 891797394520850458)) (node (lf 16510279846) (lf 811091) (lf 918834386253217846) (lf 8191291228506517274698)) (node (lf 5973352517) (lf 3162439) (lf 1117012562409111638) (lf 5973352517))) (node (node (lf 14027202705) (lf 6510288981) (lf 136348502523988) (lf 15569977352)) (node (lf 15906218155) (lf 1925227) (lf 918826688732299304) (lf 7674737338654227218470)) (node (lf 368669) (lf 16577781943) (lf 1080963973644058678) (lf 368669)) (node (lf 8634004080183119200394) (lf 3440993) (lf 1117021358502264932) (lf 8634004080183119200394)))) (node (node (node (lf 872488965) (lf 7449731143) (lf 3375481) (lf 882790193923571720)) (node (lf 1843345) (lf 123160269275294) (lf 1116985074618007580) (lf 127552744783884)) (node (lf 62125695672337) (lf 132507192090855) (lf 8855491090059883266088) (lf 127555160703024)) (node (lf 15235326147) (lf 3293449) (lf 981890278594658368) (lf 15235326147))) (node (node (lf 1663115) (lf 132506252353743) (lf 9060515868) (lf 882802288551657480)) (node (lf 88859811084653856798556166) (lf 23891583074) (lf 105558753935388) (lf 936856480001851414)) (node (lf 8855301943827497320616) (lf 202317723467824) (lf 9150666019036560490540) (lf 1071964470836396100)) (node (lf 6912925767) (lf 3244331) (lf 136347495612500) (lf 6912925767))) (node (node (lf 1433759) (lf 186922882998340) (lf 100064618528822) (lf 936857579513495560)) (node (lf 127555161366694) (lf 9076843046387410583718) (lf 8633850937998068514856) (lf 7305703377987562766374)) (node (lf 8120705065) (lf 2023543) (lf 1035927976699134006) (lf 1071971067906162768)) (node (lf 1477229061658427460) (lf 3211601) (lf 1053968763756265558) (lf 1477229061658427460))) (node (node (lf 10256777044239291965446) (lf 1794139) (lf 126452897726550) (lf 909804095509020684)) (node (lf 4228259887) (lf 1071986469458690250) (lf 1008898681950863400) (lf 936839987864404006)) (node (lf 11732417495893667069982) (lf 206716307161176) (lf 9150620988537844842550) (lf 11732417495893667069982)) (node (lf 42336231399437) (lf 3391845) (lf 76967290437640) (lf 42336231399437)))) (node (node (node (lf 319495) (lf 16040730831) (lf 3506553) (lf 882796790993436680)) (node (lf 2886000675) (lf 193520556769360) (lf 94564711235612) (lf 91265370996758)) (node (lf 91882494649641645491159056) (lf 132507192058031) (lf 7527136367765052981292) (lf 7674737351848366751806)) (node (lf 14161633475) (lf 3293455) (lf 9150593972437638709312) (lf 14161633475))) (node (node (lf 112161729912970) (lf 1080987069898670284) (lf 92368037117992) (lf 882809985133166600)) (node (lf 6715398561535624495238) (lf 61029808136231) (lf 1116998268757737500) (lf 999907975236206614)) (node (lf 1499191) (lf 132507057856721) (lf 8265006136212335362102) (lf 936857580050448454)) (node (lf 126457193447558) (lf 3260721) (lf 1117015860944044116) (lf 126457193447558))) (node (node (lf 1140957193) (lf 103367511432038939215151174) (lf 1080963975187660854) (lf 1071965570347876360)) (node (lf 11745468587) (lf 132506789404841) (lf 8855256902879259574312) (lf 7231979452087373643814)) (node (lf 171531867521064) (lf 8121147447) (lf 1035927976699150390) (lf 171531867521064)) (node (lf 99739700883462732043010058) (lf 3424597) (lf 1117021358502264918) (lf 99739700883462732043010058))) (node (node (lf 6375596059) (lf 999919527894007962) (lf 1035951068658057312) (lf 747674509863337996)) (node (lf 11879702699) (lf 1071985919098699946) (lf 981877083784003624) (lf 1071984265803972646)) (node (lf 12819292319) (lf 16712122600) (lf 105558888316992) (lf 12819292319)) (node (lf 130306155323589) (lf 3359079) (lf 936825693675814920) (lf 130306155323589))))) (node (node (node (node (lf 286725) (lf 8707800064226900869260) (lf 3285391) (lf 104457765568520)) (node (lf 1826975) (lf 1826911) (lf 1080990363466727526) (lf 792710506137124876)) (node (lf 16040452267) (lf 16175177901) (lf 1008898682219397160) (lf 7305793455477668479024)) (node (lf 532529) (lf 210014640652382) (lf 1053947873035190336) (lf 532529))) (node (node (lf 106507) (lf 16040845519) (lf 3383707) (lf 999890383049900040)) (node (lf 1384611) (lf 7181475939) (lf 100061195714588) (lf 96762929217558)) (node (lf 106114751766697) (lf 1080995317913600174) (lf 9150449846254446313516) (lf 1044943978355015748)) (node (lf 6778691653) (lf 3162407) (lf 1117004865827799116) (lf 6778691653))) (node (node (lf 1433745) (lf 5839167571) (lf 1035920282332479528) (lf 909834881834975240)) (node (lf 3288670247) (lf 135805726957799) (lf 6711590940) (lf 15569977366)) (node (lf 12752183462) (lf 1085498367650955440) (lf 9150449851752004452406) (lf 127556637098054)) (node (lf 5973352519) (lf 3309881) (lf 1080992560946430036) (lf 5973352519))) (node (node (lf 1187981) (lf 6510288983) (lf 9060401236) (lf 127557308121096)) (node (lf 26941055131661) (lf 131957033582760) (lf 8633941009990616088616) (lf 7305793449980110340134)) (node (lf 1392794) (lf 7986667575) (lf 8486511180285328752694) (lf 1392794)) (node (lf 120410416439491) (lf 3359067) (lf 8855491120846208843872) (lf 120410416439491)))) (node (node (node (lf 1335435) (lf 5436465223) (lf 3441009) (lf 122052099096584)) (node (lf 1581215) (lf 123710025195727) (lf 981877083783626780) (lf 891789697939456012)) (node (lf 26941055115281) (lf 7584211047) (lf 8634112146776456478760) (lf 8191246178216592326704)) (node (lf 13356277955) (lf 3178761) (lf 105559827857472) (lf 13356277955))) (node (node (lf 1155211) (lf 7584096337) (lf 100064618266652) (lf 891806189405683720)) (node (lf 56628540153895) (lf 15772442819) (lf 1053942375476805660) (lf 1071961172301299734)) (node (lf 132504104607913) (lf 62129856716849) (lf 94564711579692) (lf 1044949475913236548)) (node (lf 13691822274) (lf 3309863) (lf 6711590996) (lf 13691822274))) (node (node (lf 1302663) (lf 1531272257522516036) (lf 1035922481355735084) (lf 127556502716424)) (node (lf 11879653543) (lf 135805189808295) (lf 1117021358502264860) (lf 936833390794637338)) (node (lf 4362526761) (lf 2023651) (lf 100061330178102) (lf 127556905533514)) (node (lf 5436383241) (lf 3408201) (lf 1053965465221333078) (lf 5436383241))) (node (node (lf 1812127763) (lf 66526963769429) (lf 119855827861590) (lf 130849266401288)) (node (lf 1062946280693907596) (lf 61030076604459) (lf 918826689671823400) (lf 891803991590617126)) (node (lf 1564735) (lf 136356019617974) (lf 1116992771199893558) (lf 1564735)) (node (lf 1679437) (lf 3490145) (lf 9150639029324633423974) (lf 1679437)))) (node (node (node (lf 4630585349) (lf 14027448523) (lf 3408249) (lf 84668301131784)) (node (lf 1843393) (lf 1843297) (lf 819749693805658140) (lf 792724797103849494)) (node (lf 62125695639569) (lf 132507192090831) (lf 9150638995239772962856) (lf 1071984266475061296)) (node (lf 13624729795) (lf 3162383) (lf 8486484164185122619456) (lf 13624729795))) (node (node (lf 42334217805837) (lf 132506252353741) (lf 126452897726492) (lf 891809487940616200)) (node (lf 127005875314855) (lf 195719848542276) (lf 105559827677212) (lf 107758045659158)) (node (lf 8855234388183685070992) (lf 132507192074449) (lf 864791189650931766) (lf 1071984267817238596)) (node (lf 98531217821735768159698950) (lf 3326251) (lf 1008926169741606996) (lf 98531217821735768159698950))) (node (node (lf 1695903) (lf 52232775720983) (lf 1008906381149601846) (lf 108857557303304)) (node (lf 1400875) (lf 9076870068535266164902) (lf 7084369471799921393704) (lf 792724799788285990)) (node (lf 171528109342760) (lf 991351) (lf 1080963973643927606) (lf 8781650092559614853200)) (node (lf 1477229061658411016) (lf 3244369) (lf 1080990361923141718) (lf 1477229061658411016))) (node (node (lf 14698143899) (lf 1558297154224275530) (lf 131950455947350) (lf 936825693675896844)) (node (lf 7449485359) (lf 1071986469458690218) (lf 92365688307752) (lf 8191291208715307974694)) (node (lf 12953575607) (lf 16712122600) (lf 918839882737614912) (lf 12953575607)) (node (lf 44535388872717) (lf 3424613) (lf 882782497342062600) (lf 44535388872717)))) (node (node (node (lf 581639) (lf 13893198023) (lf 3187075) (lf 891803990382395400)) (node (lf 1368227) (lf 15101321425) (lf 1035922479140667420) (lf 127554489204758)) (node (lf 132503030849709) (lf 131407411994831) (lf 864785692092792876) (lf 891817185730150462)) (node (lf 8338874188302428700867) (lf 3162391) (lf 1116998268758032448) (lf 8338874188302428700867))) (node (node (lf 385055) (lf 1008921229322190992) (lf 92368037134376) (lf 891817184522125320)) (node (lf 8486285992611741450374) (lf 13208400242012121219110) (lf 5772050460) (lf 936859778536783894)) (node (lf 4228309031) (lf 132506789224625) (lf 864791190724673590) (lf 8191291226307494019142)) (node (lf 126457663250566) (lf 3178809) (lf 136347495727188) (lf 126457663250566))) (node (node (lf 3288473613) (lf 103367511405016791359471638) (lf 105562176651328) (lf 936859778536783880)) (node (lf 15772000427) (lf 136904835915945) (lf 864783493069537320) (lf 7305766428382346068006)) (node (lf 12819194011) (lf 974951) (lf 1080963973643943990) (lf 12819194011)) (node (lf 99740291179273090748661770) (lf 3473749) (lf 1117024657037197398) (lf 99740291179273090748661770))) (node (node (lf 4228112407) (lf 15101305051) (lf 1080987064931844192) (lf 7231889365801174908940)) (node (lf 11879702695) (lf 16175177963) (lf 1008898681950879784) (lf 882798991359115306)) (node (lf 864796144030826654) (lf 2040040) (lf 981890277923520576) (lf 864796144030826654)) (node (lf 121510062301325) (lf 3408231) (lf 76971719622664) (lf 121510062301325))))) (node (node (node (node (lf 286739) (lf 8707854107422429315212) (lf 3309935) (lf 107756703105032)) (node (lf 12819095707) (lf 6510338139) (lf 774711497837576220) (lf 7674728317161321299980)) (node (lf 12819226791) (lf 15906480301) (lf 8634085125178692206632) (lf 882802289893998640)) (node (lf 12953575601) (lf 210014640652350) (lf 1116998268757901376) (lf 12953575601))) (node (node (lf 221195) (lf 8781650092566125297862) (lf 3408255) (lf 127554489204744)) (node (lf 1417379) (lf 15772475619) (lf 100061329932316) (lf 891817184522125334)) (node (lf 132504104607917) (lf 1080995317645164718) (lf 94563772039212) (lf 1044946177378304068)) (node (lf 55531042086981) (lf 3211559) (lf 9150639015030982262860) (lf 55531042086981))) (node (node (lf 1695889) (lf 6107603027) (lf 1053934680841994280) (lf 936856480001851400)) (node (lf 26940786663433) (lf 131407277777095) (lf 128649974693916) (lf 130849266401302)) (node (lf 135252682399910) (lf 1085497268139327664) (lf 918834385179476022) (lf 1071965570348023878)) (node (lf 5436399625) (lf 3244351) (lf 1117021358502264916) (lf 5436399625))) (node (node (lf 1450129) (lf 66526963769431) (lf 123154362794068) (lf 1071971067906097160)) (node (lf 11879686315) (lf 136355080093864) (lf 9150449844055423057960) (lf 7674728331454972461094)) (node (lf 532525) (lf 16712130791) (lf 8855446061760190873654) (lf 532525)) (node (lf 129206509461699) (lf 3318163) (lf 9150639026026098540640) (lf 129206509461699)))) (node (node (node (lf 1597603) (lf 7449747535) (lf 3482023) (lf 130849265860616)) (node (lf 1843359) (lf 123160269373646) (lf 1035920280117379100) (lf 7674755338759085572108)) (node (lf 62125695672361) (lf 7449960551) (lf 8855473075661373751336) (lf 936845485422542896)) (node (lf 13624713411) (lf 3227913) (lf 1053947873035206720) (lf 13624713411))) (node (node (lf 1269899) (lf 101553901350691461298487312) (lf 9060384796) (lf 936842186350477320)) (node (lf 56628540203047) (lf 15772442787) (lf 1116992771199516700) (lf 891820483057057814)) (node (lf 132504104607889) (lf 202317723713616) (lf 1053936877919043628) (lf 999906875724726340)) (node (lf 1671365) (lf 3326247) (lf 128649974693972) (lf 1671365))) (node (node (lf 1433735) (lf 186922882998354) (lf 1116987274648551468) (lf 1071964470836232200)) (node (lf 15637749927) (lf 9076870068535266394310) (lf 1117024657037197340) (lf 7010555472807673069606)) (node (lf 8120705079) (lf 2023635) (lf 1008906378532257846) (lf 999913472794493008)) (node (lf 5973254153) (lf 3490121) (lf 1117015860944044118) (lf 5973254153))) (node (node (lf 10256632915856606773254) (lf 8120901717) (lf 123154362794070) (lf 130857453862920)) (node (lf 3288719403) (lf 1630363545429098570) (lf 8633995053186144632872) (lf 8191246172719034187814)) (node (lf 4362592311) (lf 2039929) (lf 8634112154473037873206) (lf 4362592311)) (node (lf 44535388921925) (lf 3514795) (lf 9150666050922397696102) (lf 44535388921925)))) (node (node (node (lf 73735) (lf 14027448519) (lf 3424633) (lf 765703198936973320)) (node (lf 123158188507280) (lf 1585320401457315920) (lf 918828887084204060) (lf 855775192826560534)) (node (lf 91880723694654925561987088) (lf 132507192090799) (lf 7084369473998944649260) (lf 7305793463174249873470)) (node (lf 14161600707) (lf 3211535) (lf 9150566950839874437184) (lf 14161600707))) (node (node (lf 94567664820362) (lf 132505178579089) (lf 136348502523932) (lf 96762929217544)) (node (lf 127005875298467) (lf 23891583044) (lf 1035933474257109020) (lf 936857579513495574)) (node (lf 8855301943827497287824) (lf 132507192074417) (lf 864791189785149494) (lf 7674755370644922777670)) (node (lf 127007486173379) (lf 3178801) (lf 1117012562409111636) (lf 127007486173379))) (node (node (lf 1695919) (lf 48934106488855) (lf 100064618643510) (lf 999907975236206600)) (node (lf 10994466657705893576714) (lf 9076870067985174806694) (lf 819747496929968168) (lf 8191147093527231856678)) (node (lf 171531867521078) (lf 8121147495) (lf 1008906378532274230) (lf 130857453863000)) (node (lf 1663051) (lf 3375445) (lf 1117019159478976598) (lf 1663051))) (node (node (lf 119857371897994) (lf 122610379350171) (lf 1117012563415990362) (lf 76971719704588)) (node (lf 3154468903) (lf 1071986469458493610) (lf 1053934678895657000) (lf 127554489614374)) (node (lf 12953575599) (lf 16712122600) (lf 8486421113790339317824) (lf 12953575599)) (node (lf 121510062301387) (lf 3457381) (lf 891789696731021320) (lf 121510062301387)))) (node (node (node (lf 1368199) (lf 16040714443) (lf 3219847) (lf 909818389160312840)) (node (lf 1400995) (lf 15101305041) (lf 1053936877918584860) (lf 1071947978161569814)) (node (lf 106114751783081) (lf 131407411994799) (lf 864785693166534700) (lf 127556100227134)) (node (lf 1613893) (lf 3227927) (lf 9150620994035402981440) (lf 1613893))) (node (node (lf 81605370723245044590002182) (lf 1080978823360118928) (lf 981877086803935272) (lf 936853181466918920)) (node (lf 8486322021408760414342) (lf 13208400238163494748198) (lf 6711574556) (lf 111056580591638)) (node (lf 4228309015) (lf 1085498367919587536) (lf 8486367065097252634678) (lf 1044949476047454278)) (node (lf 5436399685) (lf 3211577) (lf 1053968763756265556) (lf 5436399685))) (node (node (lf 3288473609) (lf 53332287348821) (lf 105562176667712) (lf 111056580591624)) (node (lf 15771984035) (lf 136905372803241) (lf 864783493203755048) (lf 855775194571587622)) (node (lf 1556650) (lf 974935) (lf 1116992771199778870) (lf 1556650)) (node (lf 120410282221763) (lf 3490133) (lf 1053965465221365856) (lf 120410282221763))) (node (node (lf 6375596055) (lf 14832853197) (lf 1117015861950873696) (lf 7674611223571009454092)) (node (lf 12819243183) (lf 15906726093) (lf 92365688324136) (lf 8781541985277836836906)) (node (lf 1581121) (lf 1941725) (lf 1008911876090396736) (lf 1581121)) (node (lf 130306155323533) (lf 3359083) (lf 91262015422472) (lf 130306155323533))))) (node (node (node (node (lf 548883) (lf 1695823) (lf 3342703) (lf 108856348950536)) (node (lf 14966579355) (lf 6510338135) (lf 819747494782369820) (lf 882782498684698636)) (node (lf 16040583343) (lf 1957999) (lf 1053934678895788072) (lf 1044942877501194288)) (node (lf 12953567408) (lf 210014640521278) (lf 981890277923536960) (lf 12953567408))) (node (node (lf 352267) (lf 1712209) (lf 3441023) (lf 1071947978161569800)) (node (lf 1417385) (lf 15504007363) (lf 981884780365135900) (lf 104459510726678)) (node (lf 132503030833297) (lf 1076488969238724782) (lf 94564711563308) (lf 936856480538820676)) (node (lf 13691822274) (lf 3227943) (lf 119852807929940) (lf 13691822274))) (node (node (lf 1433739) (lf 6107619411) (lf 1080956278606266408) (lf 107758045659144)) (node (lf 2751782921) (lf 135805324288199) (lf 128649974808604) (lf 882790195266093082)) (node (lf 16510337207) (lf 974931) (lf 918834385313693750) (lf 1071984267951456326)) (node (lf 5973270537) (lf 3350935) (lf 1117024657037197396) (lf 5973270537))) (node (node (lf 1712273) (lf 8120901719) (lf 126452897726548) (lf 122052099637256)) (node (lf 11611234445) (lf 136355549880488) (lf 918826688598081576) (lf 882796792335859750)) (node (lf 532509) (lf 16712130743) (lf 1035927976699265078) (lf 532509)) (node (lf 129207314768067) (lf 3408225) (lf 9150666047623862812768) (lf 129207314768067)))) (node (node (node (lf 106663500660870) (lf 6375989319) (lf 3252619) (lf 765696601867108360)) (node (lf 1581201) (lf 123160269373598) (lf 1053934678895296540) (lf 936825694213242892)) (node (lf 62126769446957) (lf 110620845065368920025317422) (lf 9150620980841263448104) (lf 999895880608448560)) (node (lf 14161584323) (lf 3260681) (lf 1116998268757917760) (lf 14161584323))) (node (node (lf 1400971) (lf 132505178595533) (lf 9060401180) (lf 93464394285064)) (node (lf 88858040197222780681601030) (lf 195719848542276) (lf 918839882200645660) (lf 909834881834975254)) (node (lf 7084346957107568115856) (lf 202317723713584) (lf 9150638997438796218412) (lf 127556502880324)) (node (lf 1630279) (lf 3195179) (lf 131948912230484) (lf 1630279))) (node (node (lf 1695879) (lf 186922681647172) (lf 100064618512438) (lf 909835981346619400)) (node (lf 15637815465) (lf 8781695141208057757862) (lf 7084324435803647606824) (lf 7231916401692590342182)) (node (lf 8120623145) (lf 16510632146) (lf 100062269702198) (lf 127557308186704)) (node (lf 5973352457) (lf 3195211) (lf 136347495727190) (lf 5973352457))) (node (node (lf 10256777031044682629126) (lf 8120967257) (lf 9060515926) (lf 882782497342144524)) (node (lf 3288719399) (lf 1630363545429098538) (lf 9150503887250951602216) (lf 8781541983078813581350)) (node (lf 4362592287) (lf 8121147481) (lf 8855473083357955145782) (lf 4362592287)) (node (lf 44535388921869) (lf 3375461) (lf 9150666053121420951658) (lf 44535388921869)))) (node (node (node (lf 188423) (lf 14966989007) (lf 3449251) (lf 855775192826560520)) (node (lf 1335331) (lf 193520556818520) (lf 94563637493788) (lf 891803990382395414)) (node (lf 91882494649641645491191848) (lf 132507192058063) (lf 819749695953223724) (lf 882809986475393086)) (node (lf 15235342531) (lf 3244303) (lf 8634085138372831739968) (lf 15235342531))) (node (node (lf 112159850864778) (lf 132506252353681) (lf 819747500218302504) (lf 127555160375304)) (node (lf 127005875364007) (lf 1892455) (lf 1053947873035026460) (lf 108857557303318)) (node (lf 8855301943827363070096) (lf 132507191877809) (lf 8043645207327418089526) (lf 8781560015069509140550)) (node (lf 113263053914246) (lf 3244337) (lf 1053965465221333076) (lf 113263053914246))) (node (node (lf 7600842271574581133446) (lf 52232641372183) (lf 1035927978913873974) (lf 127556636950536)) (node (lf 90068884478223274941366282) (lf 136905372803303) (lf 819747497869492264) (lf 1044931881713664038)) (node (lf 171531867439144) (lf 8121147479) (lf 100062269718582) (lf 171531867439144)) (node (lf 58829979623499) (lf 3391829) (lf 1080992560946430038) (lf 58829979623499))) (node (node (lf 2080595991) (lf 999920078253867210) (lf 123154362826848) (lf 7453178237092054122508)) (node (lf 4228243495) (lf 1062978719843958954) (lf 1116985074618368040) (lf 1071947978161979430)) (node (lf 12953575583) (lf 2040054) (lf 9150503900445091135552) (lf 12953575583)) (node (lf 121510062301381) (lf 3506533) (lf 909804095508938760) (lf 121510062301381)))) (node (node (node (lf 1630343) (lf 14966972615) (lf 3416479) (lf 936839987327189000)) (node (lf 1859747) (lf 123709958095056) (lf 1116987273641295900) (lf 855780690384781334)) (node (lf 132503030849705) (lf 1080995317913796814) (lf 8486367059599694495788) (lf 7674737355146901635140)) (node (lf 5704884293) (lf 3277079) (lf 9150639008433912496192) (lf 5704884293))) (node (node (lf 1187975) (lf 1080987069898670224) (lf 1008898684568207400) (lf 104459510726664)) (node (lf 8486322024707295297670) (lf 131407277777123) (lf 128649974677532) (lf 114355115524118)) (node (lf 3691307031) (lf 1085498367919587504) (lf 8633941017687197483062) (lf 8781587036667273412678)) (node (lf 5973270597) (lf 3227961) (lf 1080990361923141716) (lf 5973270597))) (node (node (lf 5435957257) (lf 5973401685) (lf 105562176782400) (lf 114355115524104)) (node (lf 8633859947400709554314) (lf 136355549880550) (lf 8043645199630836695080) (lf 1044939578295173158)) (node (lf 1556634) (lf 974903) (lf 8486484158687564480566) (lf 1556634)) (node (lf 129206375243971) (lf 3359063) (lf 1117015860944076896) (lf 129206375243971))) (node (node (lf 1302683) (lf 15101305037) (lf 126452897726564) (lf 765688908372852748)) (node (lf 11745452199) (lf 15906726061) (lf 1053934678895673384) (lf 127554758049834)) (node (lf 532543) (lf 1933532) (lf 105559827841088) (lf 532543)) (node (lf 8707854109071898132676) (lf 3391851) (lf 93461307113480) (lf 8707854109071898132676))))))
set_option maxRecDepth 524288 in
private def p12062 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe2433381c50e8104be036838906ee0d9c09781cf056d04be22881c3025d0eb61b3810a873309a412f846c872b114c23c80ab087d0ade00f86670c16095432a406d803e00741c4806d0cce182c3118655027e09543c5845080db0ddc1c4804f007e0d941b3837b072a0e6416e823f056e01b422b4399887610dc22181b1025d0e56027803f003a031c06486f30f2e1b521c4c04f00960a421c3c04f007e08ec3c2830f809e00fc11f830104750ade15b804f009a00fc00f801d047e0c94379873b05721d4a036c01d00d904be00f801d0d7204fc3764113870e100c214411186ce0dd2086c0e5025d042e00e8148816306c421d40998362068c371406d8de604fc3604027809e00fc3e3401b80360ae401482eb0132009c1c480b100da0eb408883c7061d009e085802707660ebc1e3839502260c3a085c10d02160e6418747cb83420aba01ec08100791f26134834983460d223bac031005e1dd23dfc3ed08151b863558673827e1b82023c049008e00c4017834b06ca1efa337c7c90ce607b433747c983de07c435847c7866608fa1c2c75707091f160d282ae8f7f0bdc17c82fb06490f960d1824a805700ac01781250f7d0e661f283988f87091412643df87be09323e0c01100410afe15f834e8f7f0c0c07546d785460ac207dc0cb0a1902ee07d809b019602ea035c4f30342139a00bc06b002d18de1ad8384844308840dd46258c4a18dc06386d68c4b030c0648624874f0e9c20847bd85460aca3ddc03d00ae00b40b14101839e072c359403d805e040402b4017802e00f206ac0e3013203523dcc2a706d20d3a3dbc04500860c8a3dac32b023104de0b580d302b904c609b804302611ece14382588f6304f434c47af85420ac23d6c24304ba093215dc2a106160ac415d83f907dd0f6612183d88f1b090c12e82870f0e0932213c42505420fc415843d984ba1e3412683d9084d1eae18483848f5304040bd47a785f60dfa1a4c3d707e20abc1a4824a8f4b093414ac3dd08320dc2093c3d7050e0f9c14a411b8236049a3d1c0db02b91e8609283408f3f027406f479b85fe0dfa14dc06705351a0602f805900ba1a023c1c0830f051e4e15282f08e071e4c38481cd0e051e4e0e081c70e0908161828204855b0ab43c94197832e06541a7479983f20dfa1d5c0c7075509ce122827285370a6c04a4797867608fa0bbc17700ad1dd615282f68edb0c4c02b464f842a06ea211c1910351105e10f81ba881f087c0db43a987520eaa1d8c21504750ce619c837e834f062c0d343a5874a0ec21d4c3a90782054a206c1c30c9d101e083817a873f04fc1d5839f0f2d10161cd879683fb062c0d4406380c600dc0fe809488070fac14a43f380ce08ea1d2c3a507550e2600c8388879f01943b640f5803e0f3a036c0f500d9035e0e787748043005401040af803202ba013c02701ad076e01481da8367006c0d940b1803202c2037c01700dd01c600b807083b300a40ec43e1882e0f821f6c41707e50efe20783be87d70fb41f543dd87da0f721e6c3ed07990fd620683f487fb108c1fe43f988460fe21e3c3c7080d0f961f2840487870f941e143c188060f021d5c01907551e5e03580170f351d8600f87608edf019c3b74039805600e205cc01d017107a601881e8817f007405f40bd803a02f205dc01d0175037e01780de806f00ac01b4075805a01d20dcc01f037106ee00f81ba8437064c10d47938556003a147c2fd06fd07f60fe828e871b03141c6451180ce08f20d5c00d0355143604d80a8883b040c19343cf80d2085402b43ab81ea1e5a1d0c41d079d0e5e01780f900ad049e0938056807b00f41cb806e87231434186851087130e24058438d80ba000a002c38d076d000e00a800107ca0eac057800500061e62000c01507220e840004395872a00f220fc01d083d035601380d4883f03ec3c94415882e10521ccc39900790f5e20f83d68f1b0d7414383868843018c01a43a7884610843c643a5881e0e9a1c6c40f071901b60138019013201b406b83a5075f10741d7406d813202c2000c021000201b220dc031073b084c02b4397873a103c1cb4035805600d21cdc41b07350e4e010803d07260e2a3cec08100ad1e6e03b806c8747106c1d143c988360f221cfc39f08060ea23ccc06d00420e6c20d838a87ff107c1ff4389875600f41c483988f2f026405743b5807a0ed41c9c41b07251e5600e81050f27026c05c4791803a041404d80ba8eb30d4c1c2875906e11e3e1aa83708f1b0d4c1c3436180ce025212cc361036209623c5c36706ed1e1e3c382968f130d4c1b8449982ce12623c3c3d7083e0f9a3c2c27d06fd0f6620b83d88f07085c03380568f030b5c1bc43e388460f8a1b9c2d706e51dfe12c83df87aa108c1ef412d825a048402b42418842108c204423984720114120477d84be1dee121824a8ef3057c0b18777805e027408080de8eeb070c32b41b7803e06da160c2c1058e0d3a3b9c049009e003a10dc01f043606da1bcc36506f106460c78191069d1dc6182837e8edf0a6c10b823e8edb04d43b5c05101291da6173876785c61d961b283768ec70294007428f853a0dfa146c28f00a60a323b0c215036d1d7e20983f1883e0fc23aec27f06fd1d6e1a68085028d1d662088757884610820e8c263045207422c4c26704de16220e8c1b103a1) (ReplayFast.packedGroup 6 0xc043ae4345860604941a24315862a1db21c0c6670cd60e0431f4695837a072c32942af85420aba0f0c30103c211da19bc2ff01b60bda165c1070f3909d613a8074826703e4099410d81f2043200bc20f002d0b2616482cb069d037e04e80e501bd014e19b823e8083014c020823e8267039409943b987820ee2161c191001d0afe16182be837b06f432381c50e4d06f60de81c10cbd189e0b1808502b9188e12182610499185605980d08c1b185417586268bf31f242fc460785aa0b7a302c26f09e111f604985b881ff018407f40dd81b60374054433181920cc415a4089810e022223dc27b00e911e63bd82430efd11de188879288db0b741bd446b820e0c8a229c6a30c02071c350443f84e201d2071c0e301da04521dac06904790e5e0208053047903fe07983b5071902e609f843e8143028407f80b885170a2c3e9827682ef05dc1cb815c884f090c130873a855f0cb43df82ae8213109c084845288cb068c13687ed0569114e18586c10f5d0c4e10e831305e104260b58108884f109c376439d80fe00b4033839c875704fc1d543a7850e0e9a0a1c01d028510fe09e86da872b009c143828508d50dd600f801d0d561a5415c86a4804f009c2364099860e1d62013c02708fa0d5c3028464804f009c1ba846c804f009c00f801d0d2e026434d4375804e01b400f801d04ae094c3754027803a009c229835586ce0522013c13f004e10fc1aa811108a60074068804f009a012c01f813b06ea08fc095817b0d510dd61aa801f01ad0d56013843f009e00fc00f82dd013208fc35a8607039e1ada04cc027087e0b6c23c81b108d9009e1aa847d0182007c00e847b08da009c1b28479072a11940d883990dd5009e1aa847d08f611b401380c1003e0074004837505ae11940d48479072a026423b447b86aa0eb423e435588f611e41aa846508da181631182430f490de61818125067d009e306802706f211f423dc14f08a6042e1b4810a804f11ec30682c308ee007c00e80090216114c0a7847d00da009c0d4846d08ca068c302813f04ae1b8a306c47b009e013419241098212061a23dc47b003a183423e814f08a6050c085862302d60da43e384788c1b1d94036801f003a11e4185860d0d3a1e24377460d80da007c063860d0cb21e2612b846c883f188c234825d08f90aee1ad82ba871b03cc20f4203827e0e3208fc2d9023d0806101837d04010e9e1d387889007014402983229003101c334411f823e0c641a1472d8e5a16123fac21304751fc601f804f04751f8e3f8815e8e5b097c2c7457984da15e22e4c02d005e058a2dac5b50e2d0226044815e8b6b1cb41c087308b67086c16745b180821fd2193c107064d005e12b80168b5316c42e485b4812b02542d44259848e0a2412c45a98b520a242d9417782ea05da292c26d04ce1492358c26d0fc515e613385788b4f09b413385a68d5b1e7c0ae46058d6218140e286ac8f77010c020817a85db0b9c1664237831606e2118c231046e1eea151c2a305d916c612282470b611ffe1a984088cab0a9c32a42a98552003a3afc00d01510ac6150878f0ebe0ac23fec0a3001d100620082ee88130dc43af86d6870b0e1420443cd879a0fda3e5c0cd06e90bbe15182ee86631efc198424f849e1f2c3de47fb84d21f6a3fcc7cb05691fd6029823a83ff07540ce81fe824f09a4093877c85a3065c16847f181021ea60b187a902bd173604e87f08b7316e4134826f0fe916e62dc826d0b9916e62d482670b711fde0db82ce8b9b097c2e647f584c616c23f9c01d01a10586016802f02c11fc607c80de8fdf086411f42a986d20aa41a747ed8ebe0dc23d0c3030f411fae12187db83461f6a2e4c2430b910f9613483e48fd3059425c47e7831a06a20a2c0b302891f960d287db8fb60f6c125423384fe08ca128c25107ed1f6613087d88fc7099c2d647e18256061a3efc36902911f760958340846708cc14f437386d20dca3edc3f50f7905161b481448fb30abc3af878884a30f74128421d842608720f4c21303d11bce20986f28faf057404280748fab0d9416a47d384260a7a3e8c05302f5100620083ed0f791f3e23d828708e51f3612787cb87ba0fda3e3c30b0eb11ed6033823e8f2f091439dc73b049916f62de85c282f305e40a345bd861616f22dfc309061a16fa04ac285050e169a022c053008a02523a9c07f00e9087610e8340872f0e5c0c34743850e0a5a39ec1a30ef91cee1ee84190f111c8e0db82d48de709841b846ed861618da2d5c2630b551b5613185ac886f04940c3442980fe025200dc0ed0035096e1ab825a883f01843da438d81de0e32203c429086d0a6e04484068107020c14d44038446040c02b43df85421f2a05ec2db06f1026e04d80bc85a7032c20f425b8486096c13083de84b70984121825a81af0b4c33180d70cd10b4e20182d28d831efc19746b981ca195e04e80a88cab0aa4007432185fa0aac0ef82f0863f0c7c02a83208c47188c232826508c5188e135826108d9182e122824a8bf30f9c14c406f80fa095c03744378e4607343a144298382071c3974403838e07143a743c78cae06fc32543b3837e18ca1d7c30306fd07c632d81f10bf10b4e39e81cf0e850b3e169834b059d0e261a9838280ef0784178401780ee005a15bc30105f607a2097c009035101b6097806d003e)) (q (ReplayFast.packedGroup 6 0x2863ca80a102b90aa60b38165092d09960b381650925009634b831a80470094011410b8b92042a106c20d06d202cc0a4420d841a0b6c18a420d814e08341b8841307ae0994204832284cb0aa4132862302d214aa191c3d706460d1c0b483490a510d1e2968169098d0c5618a80a7068b15e41a1c1650a490c5605383150ffe09ba19fc4a102d21452192c5970b061eb42c64323897e188c262431d8a3605a4258431b863612bc0b48518863705940b38494862b0c542908169096d0c560b2816709390c3e393870506561cc206ac1b103c6035413b42ef8346151216dc36d08f90b2e03a87a885871bfc1d486f48553149c0b484bc84cb12f431184c284330864191407380e6099207cc0f901ca189a019c48f09a200cc276426f84de0aa425942b7854a12240b28484855f0abc24d816509690abe0b381690a3d0ab61a182d3059d021635680850ef10aa60b4851c854b05a40b384ce8417082c30242998f6e1fba13cc5b106c100de01b80ea80e30de41a28071086d08d611a822f00ad09be0b2849884cb06c413c425184f60dfa04ac095071108fe1be833e83cf079c19b4231835a066a0f9c27f0ee107c618d831d00ad07b61f783fd05dd00be021876a803b00740f881ed03e617da004c009005d083e00483da83df00241a741b180120e6a0bbc009079101c6004807082db002432a414380120aa2097c009062904b6004841a82470024161411b80120b2a087c0090739042e004817682130024118403d801200f207cc0090235035600487828173002409640b180121d8a02bc00900ad003e004800e80db0694107404f81921862026c0090559012e00487fc807f09f41474027874a035200fc06501f204d200ec1ef0be5002600480b100da009c143804b00121d94238846306ee0d34058806d072a0a0c00e846f05420944230827d021604243e7401d801202c4013806d050e0e642314009803e02c4013801d001210ec132835706e2104c1eb804c80130024067803e8013002400fc03f009600742248123089a05a421a4009803e0024058802704de06a4400403f8096024c013810f0172089c01f848108d209a42fc403f8fe6009c113804f007e08fc16c826f05320fa420a83e707ae1e3c1b8847f08ce0d1c1f2410f8172089c00e84490162009c18787f104de1e1421c843d048a0a641f383d707ca1102085c04f001209dc15b837e8173007c05c401d803e007405cc12f00dd007600e80b1004e089c1c3847508d20914134829907ce0f5c1f28480803b012c049801d083e0d5c013814f01720a543d640b9889e050c0b583a6803b012c00e810f029e02e422880c9018e050c0c286d28173007431086090096030c09f863508a206140a140b18126012a026c43b0c4610e2025c04b08b602c4026810b02ce02e2087c26d04ce118a05cc01f001210b4219842f04da06c40d4843103461c82058c45b016205340b3842a8163012c22d804d82ce10d2025c3ad08b60134025837b02f60abc05c82d705ba05b4152814b0162110a05cc04d009605ec157845b02da0a941af837b0172052c22e82db06ca0714223810f060e0cb2152c01f003a117a087c01f003a0b54152844506121b8205cc04d009605ec157845b02da0dec027801f003a0c94087848306ea02e40d88472821f0b8c22d816d003a115422b80a70896043c34f813f0d99115e06782e288ab0074185867306e90abe00484550352113c0d18459055e1d9422b445986f6115422781a3001206a4026804b02f6007c03783330106114412f85b4855f115400f8459055e089c037445f81721a9222ec01d0c2e04fc301445b88be116c0d182b507ee0f743be845c880704f409d869a86270c4c36f43f584f61e9a106c35706b2145c0b484a481ff033430340f3841a03fa076c5790e5900a607680f30df9008e01180290ced0f6e016875b069e01d212ac58f05121652129c25504a61c2a00bc025002d0f361e683db0b1e053c26e43db829a052c28043cd89aa15740a88534879300c40cc800e869f0d3c1cdc249001d0e4e1c9856b09ae054429d4393872614240a5859a8727053c0a684e087170e2c1c984a1029e12e21c9c14b02a212b21c5c48709220534244419983321ee2135c66f09d619c40f986ba8417098413584fa8413082c10682090e6d0e1615083db07ea0aca017c02f08050d8e2b181b10aa90c4e09f86a884a3069412887c485ef01643e042f18eae18da038c06700e1035607780d481c7016c071428b84f60a2a034c2fb062500560348014857b0c143c2427581ce195a12bc2fb08ed08461b287228037084400d4087810e09d2037c06f037b06f40e381c3037e1912037c06f04ae07340e4865084af1c7c0e7864080df01bc390420f85421f620e8c3cd03a1044e143811281570d8c0d882a101560af20d9c1a308f102b60d8828708f101c610c82ca80df1a5439c405380a617b418685ee80a70c2418585ea802b0864029400780b20044010838b07360f24011801500fa083c03782570726001c03880ad0365040e17b82f102060c92196c38506590abe18582ae8d3b041405f4085810a05ea0f7c64503de190a275c66f0d5d01ae34e806b09d506de0cb81b680d7067c035469d834601aa20ec74f0e5e072c3344327883a0c9c0ae42a98f720aa203bc2fd00ed07ee0fd83388d2f) (q (ReplayFast.packedGroup 6 0xec014805d012616e40c38087004206a43bb842101d605f4008806f0436080403586c70df61acc1cf86e6802303ac19480110c9e0e6c3b0401182660014304813f0229001638180ef000a00440094021811e022c0c3809300560294181802101620b9402a8317043a0a9c1d287a100ea0b52043c1730f29017601d812502421e7c0c2815c806f08040638037027e09ac27784e704b613a2024c6210dce072c3784037818e0ea40a983c1071e0bdc33d81cb0cf900a6024809300520d5c01b818702d6143407584f509fe0f64282404980520d5c08d803a806f063c01d402980760b5c1b680870f160b0c0c78037015206a432b8421001a025c0dc832902fa01bc1998339009200a407080ef018605641dd83bf07460edc0578119027e017402d85f081c31c0c1d98224809307d40f44029872601240e380290e0500de0c38377011e022c1a5834d0f160b5c049836d065205f4070802b060602c40108055043a00dc03a80d30f420c1c11080090336067420081ef022e114c129813f0aad07be0f7861f0386186a0f7c1c7039e1ba20c7c2d7024a0cec05481a9001a06e4037408780761e2c161811b015206a432b800d010d03ae07580c3018e18d2075c62101921b4a043c2d70372063c0c3842106da0ca40be806f06660ce4099877902ea043c043839501d607bc02e80ef03f104ce0998620831f0cec037416382c604fc09d86a682c71ec436e411b86ee1e2c16182d701260db4194817d01c204940158303086e02c4045808f0042015410e803704ea01d43d0822100120314075811781de030c0c7811681d718d435187090e1e1a0c0638006818b188437581c50de101d61a5834d046a0ec41184037806e01d40b14021860600ac092803d023603ac01b81fb0f41001602e80c50232001401040498726012402e80c903f304640c7c3b902b1012636781c10da100ee0498049069e00040c78139014e028c060817d08421b0c0fc838f078205640a9820d007504e605380c102fa04e40a983c1071e10840fc418f831e01241628001018205f4024818f02b20f041c783bf076e033c049834f014e0e243b2808f030e0c7c01a816b06fa0bdc19f83150d1d0d7e358835f0b89000617582e700010bae3b3837a83531d7c0d442d3899605a429742c58bb2171415185e885870b4c3ca8186857f1cbc33488010396193c3a7429985d61d520f7c703018a04ce37381c10dd504560a983a9077617fc202860e81c717240f7404980920db40be818f011e024c2dc80010182083405180a7006a07e41c783c102a604e4361803b827e04f437a869d0e39000604985b90cd205f4099871101920004361850d0cae038a000c71100ba03240be80e10002028437a80ef022a0edc1df8153027e1b0a000c05d019205f409c8153077e0f0c36183b7000200ec08a4133811e04ca0c7c36d05be0834173411d8d86038e37a813f05850126049817d031e03040ac83c1071e038c0538049011e00d42dc80c103f1032e08e80cb00ae06d4167801501ad07e633482f70d21063e02480e3011e024c2dc866902661c4406484f70a021fac2844133830a04cc0ae40ff81ca1732024c0e3074e0b7c05380cf018205f404981590b720efc1e083b7071e0124047803501fe07f40d4818f057e0e1a07fc18d058a01ba024c0e3074e024c16f823905321ed402482150426012c15380ff069a07e21d3c0e305cd0e96163839d836e065c3b9439b858e065a071c0e306f50e6606386f880eb0af403a40e38eca038c17143958c5e19ac175865c8727183430e438d81a21a740c34389817a193c04982390f6a0ddc0248213069a0d2c02581f983f2066a071c09301c50896314864d05d6190a071c0e3018205f40ac83bd077e0f041d083b7071e0dec04780bd01820e341bb85c9069a0d2c06780a7063e012c0c380350312022c3bb822500de086c0dd820702c601d41388389039a073c17b8684871300741c481d90392190a1c6c08f017a03040be83770b920d341a580cf014e0c7c0258035031a08963da864f0426066a0c6c37d0d020bdc010801380261a1a071c0bd046e06b4060817d011e029c0ac803503520eec1df83c1031a0e8c1db838f06f60894067831f030e1ddc0fc80e3038e073c17b868881c70e240e185f50c66038c31543898cca196c175862c844b06a40c6808f035a029c01a80bd046e03040be838904fa07dc14680cf019a0c7c112818706fa00f417b86750cf20eac33f4389835a1e6404780a7006a02f411b80c102fa033c18f838786fa0bdc34781c50d150df632f8635071a19aa1bcc407078d0cb6184832c86eb0c242df830d04be174a1b0c3f907a907e60fc81f706fd0d7e12f85d886af024c1a7c34f04d2097c2e5434f8daa16da19fc5e30bae0f642e143158456172c2db85dd0547068c3fc873c84c315fc130858a83ff0fc41ff87bd03fe0a8a0a6c14d062a14fc0b384aa86470c24186856e862b0db41a78315029a099418d833f0a6a0c8c379434782ce129219fc36d02ce029c1c5431b8a66059c251431586ae0db41a3426584ca0cfa0a6c14d0636053c18a84e28637053418d426784ce12ea1acc2670b5d0c6e1b6831b069f0c541c9431b86b20db418d832308260dc41308347862a0f3218dc14f06350c8e1f886d686370c5426d42db8fae058a13dc27b075d) (ReplayFast.packedGroup 6 0x167c0eb85948093052c2b8404789ea141c276850b00da13fa020c007013500b62c281670981001e0168041000d010e06d82da805b029c0168001005101061b387cb06a900d62ea85c104ba1782012c2a1004900b6053802c806709b41ac402d80020d1401640318aea06942c0402d800e1724025802d06d202cc0a2816d032e05ac04c82d4805b00041a9837108260fc413787af055d00ae11381fe805300cc2918033008d00960d287cd0f8900660ae862702f5005e02a80be8027167c0b384ca8017004c005802c80271c5431c81c70e2d002e0e681bf0c75002602a87d0800f00042e480a70096004c00380090316065400b827f051e02140218051006a0b2c100808304ed0026003801303d617240258001002e09fc34b80190596092413b809100120c84000814d0b92012c138829303120304012837b017a033406780830052002c1ba85bd04be174418585d680170314005802b04120cac030822d07a60f441df83a102ae076409f86bc80571ce435f82b9027e0c8c2b64029805200ac0e181cf0cb100ae33281c70e7d00a63a88745038a19aa012c001029a1724025802506d60b7c02981910e8e1d540df8732804b000414185c90096092400680a7054e038c0cd8351033a0094212838300520b4a004c29b00120572014c309005500961f880488033000400b801304fe029c0288030802f001c00985c9009600340538001002e02240398028802f0b2c13e824904ee0a4402a822306420212003c0130b92012c0538001000e077404280510595004e00980a70b92012c0008019032606540cb802506f6005c1b582c904ae053401d81ad00ae1acc373813f04c9005e0098019004a0dec2e4804b032e06541b582c9036a005c1da80d0804b17240258197032a000416381bb011a0a2c16540198026029c000801908da0104012805781da0d0c0b2804782ce127a012c1ad004a00dc0cf872e8083004c00c81ad00de0a7419c4019835a00640d685c9009601041bb834d0696066c03782130a2101060d680130b92012c006800105be01041cb87a9059611ec12480910ede144413b80550259004e009846d0b92012c00980470002015c1b5819680af06b413c806e808f172402580a700020b640238057032606d412b8085008608ec08f405784f20ab2023c31106320212009c0470002004c02281ba802708e40094049856a09ba023c0bd0b92012c00681ad047216e420e8041874a01ba014c081005100ee01d85bb033e068c2d1403b8342068c2d0403785520c72019c1690fd100c61478084805b18fc0e0871a805714c40b484cc80531d4c0af40238b9202c2008c011009100763a582990dfd005e06b81a7002d00661bc8800802f107400b81cd0392198a00bc64b039e1caa00ac6bf02021822005c6350e1a071438440078062077c02540058c3606fc30c400180020014003808b011e024c09582fb0b92012c097804d0fba0c8403483f2800f00040518005000e002c04980d1002a16e409c85c9011e022c02581870556041434e805703e206d40f282cd06420d341184015822202f41c6400b800e000400280150126022c2dc85c90096002c09480d7019608dc15f4015800e0dea005c239002a0c82003c0010146001400382df0016023c04583a50b92012c0f88321002706b4037400b8002024c00382df000a08e402082fd0eea023c02581f10641001e00080cf0126033405380c1000a0ba40be836d071202f404781870b9200d402581890556002c0fe81ad0fce07ac17e878502060a343a98207002607bc0ac83bd0742076c00381cf0819001e3a4865b0d1a1aec00387348027031400980190c26194c2fd86350c12199c02d80ef002d00660e286c90d6e1d0438480790405004e386865f0d7e1ce4365874d01de1a0400b400b8556062401a836d05d205f4005806f043606ec20b8221040e0be40ad80230022006400981cf0392184432686490c6201e4079401382b20ef41e083a1071e004c00e81db0cb5004e17b81cd0d090046008861f039a1b92008c1cf03921862005c36d00de08840ac83bf07820edc1c7818c80030004008800505f6023c0458013005204bc00580a880230014000802b0f4e023c049802d05ca0bec188801104ad00b617d8125066a00a2015c2fb011e022c1bb834b008e04bc06e82f2802300441a040298cae006a010c2ef0a91006e17982f500620132002c03b000a006c04987e10256028c068837b0b7200841c68141073a108c40040218fc204ac06881050116028c04780a70c2a172402580570ef206d418b8753055a08fc06a401b800a00ec045809306f616e400984210036061c09080fb01be00840d482be8043061c0b080b9024205f418b82cf0b6606bc07a81b5043e0cf40078381060206ac01b8048803700ec002837b0126004c3bb81850b7205f428686250239004e0158070802307d43fa40058076004404780a7006a1f843bb80cd01460b7404985b901160b64095832902fa004c0168753009605cc08581e306d6108c1ce813300de001419982170c6a1824329865d0cd618bc333807d0035004e00880a70ef10046014805d012616e401d8187011e022c0be808701d600842108777035200440858175002601bc0de821b040201ac32380370dcd004e1948333021e08541178133000a0e5401985fa8023)))) (q (q (ReplayFast.packedGroup 6 0x14e009853902ce12a2027c04f0ac215541518060809f004c02785570f1a153a027c22b0026020c2a5853302fe01b2026c25f0365010e14282890aa900e600080430072053c0a583770b2900e60a58591029e052c2ca836500720a84021814b0b0e02ac1fd83f10566068c2bd4043802614dc0b384a68073004c2c9814b0abd00de0748036806300c40e681c90cc100c639481cf0c91005e09d8030800b04cc00281cd038e1b8a006c1b90376003400b4035806a030c0638600806b17f40648692804f009c31880c70d9d009e061804e8037004c00d402380260f3200ec013095a000401a40158a7a011c29a4003802a057435c801502be028400e87010da604ec07b802309a605bc03f86350d46000c02f80590e1a018c3414023814203aa00ec01d0186060c00a80a102c6134a00ec01502ba028436e818101e2009c00e8022804f0db400a80a10dba058c34c807b02e20f141df8154804703ac272401d81ba053200ac0a10f7601a4075802700f2006408380a1002a008c021814d007201cc029804d0ed2144c2d9801c802b01e400c87bb004e041c16d806900120284054875f0352027c00a8077007201cc0298211011d00e62698167090d005611e806b002a0044187813f09b1009e03c82db00321eec03480a1005e09ec34b803900d606b437d87050d661b9c343813f004d01e63dd80090079014e029839080e71bdc09f86c480d304340164061802600042be854d0296001c278405386160c2428540498092001c28740498002167400980488063014c018405788060c4a029c1cf038e1c62028c1ef0189013615380a506ca01cc0718043032e1f5440182ca80971b640638638806f001c32b403582ce150a018c63b038618f2016c01901fa0572009c5c9006a004c05a87de8027004c0038001006a00c41b9803700a2003c016875e806300d40b68369000e00c4058878b00960b9c168404b800e00043c58013006e00d401880b106d202dc03482e70096065c0c88378806300d401887de807716142cc859d008e163a016c27b009a054401d802d0afd0146009805100a6173c2dd878d0bbd014627e85030f1a13ca01ac0350002001c009803700a2014e0a8858b084e15fa028c013009b13240b3859a80971c44064866880770544130403789fa01e4284403586ce001c0434033833e00da014c263005100b63cb8590805300a412c402b850e00cc1f083e9052d00a61f083e90e85009613485aa8027172401a878b005600941b48029016200341538057000200b418180930f720b6c0bc820f01a603fc06c815f02120d041838051002500b6003878b006a00940148001005602c4006805706d200b402182db0322066407f82e700761c1c3928183009500b6058800d00ae0da413f82db032206640738204804b00d43c5802b000200a4026805304f616a40f9803b004a093c01640538f1600ac00380010052013418f805305c201d403080bb0cda03240454061863e014c1cc866c809b010c05840258b8a17ac01285a4806b00a4052804d0f16000401580350162024c02b80810b521b5c01683f707ba16e4126403580521e2c01580b10086020436b83f707d6018401a85e080870aac02140818b8a17643c685e480eb13940b38490809b1e2c0038029014a01341b480b100ae05b404082db02ee048c0cb80e901ce03641bf828104020864176404d80521e2c000800700560b840588075079e022c026804383ce010a045c31f011501d6048818309ca01d42ce40918bce171c3c685da80531e2c000802b0051023e17387f68117014c3894087811e051a042c03f0e79020e134808480eb0c2c03a840b01060cba042c1a30f9208ac1e5833103a501f61c2873c80c30c3403e813700a101760d081d107bd016e121825f0fb500d62ea80350e85011e134835b015900fe1eb83e70e8500de1148126806709a412187b2805700040154031800e1432015c353005615e4018402b8056001c0a882b680630dc4209802b069200da015c5c9007e00c434b800106a600fc0188007008e09fc02d836d060a0dbc2bc803306be05fc015405b88121194048404784fe1e6a018c001014a00fc003804700b609ec02b8030808f00fc023827b0101011e052803100ae0202018c00706a6011c1b8841307e20ad403582b102a200c2023c0070af200cc0a88087010900fe000803f060a0bfc2e48046807f172400380b100c200fc023c007014a017402380570115018615e8060808f001c1a9805d08120a54023403f8162001c1bf8095007e018204ac04d0162079c140405b80b6022e1a98409052a022a02dc36d0af2169c1af86d707ee059c1ee805b04cd024e0cc82568117022c048c58302a213d2047c791029101861a9805d06e21024209841108320f5c3ab83eb01160254183832100c216b2045c7c30c4613e40a88586808f0c940a880468113068c0d08572810f0c2c0c1817f065e0904376402b86121eac196802b0849020e06182ba8037001c000814d01060bfc3d180db0032041c00d405b8346016a042c1670919020e1b6838b04ca053c152408180aa0b6a03ec7af05e20fba03cc42709e501d61f687ae80e7001c05040718b9203e2036c35d022501a6032813480c31d0c2db405d8b120544105405b84da182a02bc1b10285015600380dc80a307b436b404b8aee) (q (ReplayFast.packedGroup 4 0x1bc19d80268007004c3c080410182000c00a8017008a06ec0058005075e06a200bc0130f76002401e802f0031002e00281ad03ee005a002c0050276002a00bc01703dd008600a814b0b1615fc060801304be000a00ec0ab06c21cf200ac01d002a0ddc1b28021004a030400080130052000c3dd8009037e00f4034802705b606a415e81ac804300040098021068e14d2014c15d02be1d4c01b8250804b004c020402186ee0d940098041002a0ddc1b2834d0002030400980210376105c11b864f051600e40018289006100861bd80c10042032406380510da20cec175402180020304009861b018618cc0328068802b00740278013002a159403087810ac615840d1807d0aa9005600e8001009e004c01085410a6614ec3c081a30029008600e80290002013c00980210aa615a4012855a8043004c3c080210ace15642a8802584c60212010c013004200942a7802b0aad008613282bd004201741a340218a8a151c0108046805300e400e804f002600a42b280610f02004c2b1835b0ac215541b18043009900a601c804f00260a14014855304d209142b4878707c900a601c801d0f020a1400980290aae152c13481a3048a1e1c12540298026098c12380290ace154401f83e4809f0004027401d80360072027c013009e004c02982690635) (ReplayFast.packedGroup 3 0x2c1b281b70fa9003600080c10006004c006801f0059003600a8035027e04f40064005800a000c06082e2801b185c06486cc8017001400180c105cd001600a8057000a061431240058c4a0304001813101ca004c0164003800200540a7814b0006166c060858500461cb4121800500160fd434b859f0fca15da005c5850486068c2cc80330ff600ec2bb81e10b3d00160608003004600540a7814b0b36068c01c82550c16007402d83d50092167c1f1825703aa09ca001c37b00421e0400a814b0026000c00281bb082e08dc327800d001208cc00880890276012a002c00300421e0400a814b0026010434b8089035a))) (q (ReplayFast.packedGroup 2 0x260018001000e108c0d481ad0fce0d2c1b2833703e60c143b88769008a07dc03883270681000e000800700060022005c07f087d001612480048013006c03a40058002000c00384df02ce122a001c01300060304050400380020034009800900060014083846b00aa0062002c005001a1724009816d0012) (q (ReplayFast.packedGroup 1 0x4c0038009000a1f8c046847b0ed20ebc19c829f0ebe103c03740058b92004c000802f0032027400780090fc60114214800b00ce001403782c10375) (ReplayFast.packedGroup 0 0x1837b0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12062 : (runProg 6 (evenMask 217) (s12062,get4 s12062 0) p12062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h90 h93 h94 h100 h107 h114 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u75 := (R u80 (R u76 (R u74 Z573 74) 76) 80)
  have u68 := (R u80 (R u76 (R u74 Z583 74) 76) 80)
  have u108 := (R u80 (R u76 (R u74 Z585 74) 76) 80)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s12062 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1972,Z3805,(R (R Z6753 u68 68) u75 75)⟩,⟨(R u80 (R u71 Z739 71) 80),(R (R Z2396 u78 78) u106 106),(R Z4686 u114 114),Z6987⟩,⟨(R u71 Z1169 71),(R u126 Z2812 126),(R Z5163 u107 107),(R Z7701 u108 108)⟩,⟨(R u28 Z1611 28),(R u63 Z3231 63),(R Z5612 u106 106),(R u28 Z1611 28)⟩⟩,⟨⟨(R Z162 u12 12),(R u71 Z2022 71),Z3880,(R (R Z6814 u68 68) u108 108)⟩,⟨(R u65 Z849 65),(R u57 Z2509 57),(R Z4953 u78 78),(R Z7241 u75 75)⟩,⟨Z1217,(R Z2873 u127 127),Z5243,(R Z7799 u108 108)⟩,⟨(R u36 Z1724 36),Z3428,(R Z5715 u106 106),(R u36 Z1724 36)⟩⟩,⟨⟨(R u71 Z320 71),(R Z2082 u100 100),(R Z4166 u114 114),(R Z6856 u68 68)⟩,⟨Z970,Z2642,(R (R Z5019 u78 78) u106 106),(R Z7284 u75 75)⟩,⟨Z1385,(R Z2928 u128 128),Z5440,(R Z7827 u108 108)⟩,⟨(R u36 Z1822 36),Z3585,(R Z5781 u106 106),(R u36 Z1822 36)⟩⟩,⟨⟨(R u7 Z344 7),Z2245,(R Z4518 u107 107),(R Z6875 u68 68)⟩,⟨Z1076,(R Z2714 u114 114),(R Z5121 u114 114),Z7604⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R u57 Z3032 57),(R Z5488 u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z1905,Z3719,Z5845,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u7 Z1981 7),Z3826,(R (R (R Z6760 u68 68) u75 75) u108 108)⟩,⟨(R u71 Z751 71),(R u63 Z2413 63),(R Z4908 u78 78),Z7017⟩,⟨Z1182,(R u63 Z2827 63),(R Z5181 u114 114),(R Z7714 u108 108)⟩,⟨Z1659,Z3326,(R Z5618 u107 107),Z1659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u36 Z2041 36),Z3885,(R Z6821 u68 68)⟩,⟨(R (R u82 (R Z913 u66 66) 82) u114 114),(R u121 Z2548 121),(R Z4959 u78 78),(R (R Z7263 u52 52) u75 75)⟩,⟨Z1225,Z2878,(R Z5273 u106 106),Z7809⟩,⟨(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),Z3503,(R (R Z5754 u106 106) u107 107),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114)⟩⟩,⟨⟨(R u71 Z326 71),(R u121 Z2126 121),Z4182,(R Z6860 u68 68)⟩,⟨(R u28 Z987 28),Z2655,(R (R Z5045 u78 78) u114 114),(R Z7379 u108 108)⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),(R u57 Z2945 57),(R Z5458 u114 114),Z7834⟩,⟨(R u36 Z1829 36),Z3642,(R Z5794 u107 107),(R u36 Z1829 36)⟩⟩,⟨⟨(R u71 Z370 71),(R u36 Z2253 36),(R Z4582 u106 106),(R (R (R Z6879 u52 52) u68 68) u108 108)⟩,⟨(R u82 Z1109 82),Z2719,(R Z5139 u107 107),Z7613⟩,⟨(R u62 (R u30 Z1520 30) 62),(R u121 Z3059 121),(R Z5496 u114 114),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z1920,Z3760,(R Z5858 u114 114),Z1920⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1996 7),Z3858,(R Z6771 u68 68)⟩,⟨(R u80 (R u76 Z802 76) 80),(R (R Z2452 u107 107) u127 127),(R Z4919 u78 78),(R (R Z7032 u52 52) u108 108)⟩,⟨Z1198,Z2852,Z5187,(R (R Z7728 u52 52) u108 108)⟩,⟨(R u65 Z1695 65),Z3357,(R Z5626 u114 114),(R u65 Z1695 65)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z2064,(R (R Z4098 u78 78) u114 114),(R Z6831 u68 68)⟩,⟨Z940,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R Z4981 u78 78) u106 106),(R Z7267 u75 75)⟩,⟨Z1230,(R (R (R Z2904 u52 52) u54 54) u64 64),Z5310,(R Z7814 u108 108)⟩,⟨(R u36 Z1773 36),Z3521,(R (R Z5759 u106 106) u107 107),(R u36 Z1773 36)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z4334 u107 107),(R Z6864 u68 68)⟩,⟨(R (R Z1021 u68 68) u92 92),Z2663,Z5069,Z7581⟩,⟨(R u28 Z1412 28),Z3018,(R Z5468 u106 106),(R Z7845 u108 108)⟩,⟨(R (R u36 Z1839 36) u52 52),Z3690,(R Z5807 u107 107),(R (R u36 Z1839 36) u52 52)⟩⟩,⟨⟨(R Z518 u12 12),Z2295,(R Z4602 u107 107),(R Z6911 u75 75)⟩,⟨(R u7 Z1137 7),(R Z2766 u125 125),(R Z5150 u106 106),(R Z7623 u108 108)⟩,⟨(R Z1574 u29 29),(R (R (R Z3092 u52 52) u58 58) u64 64),Z5501,(R Z1574 u29 29)⟩,⟨Z1931,Z3776,(R (R Z6714 u68 68) u75 75),Z1931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z2013 71),Z3863,(R Z6810 u68 68)⟩,⟨(R u1 Z823 1),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z4931 u78 78) u114 114),(R (R Z7223 u75 75) u108 108)⟩,⟨Z1207,Z2858,Z5236,Z7777⟩,⟨(R u65 Z1703 65),Z3388,Z5636,(R u65 Z1703 65)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R Z2077 u100 100),(R Z4150 u106 106),(R Z6848 u68 68)⟩,⟨Z964,Z2632,(R Z4989 u78 78),(R Z7275 u75 75)⟩,⟨Z1341,Z2916,Z5436,(R Z7823 u108 108)⟩,⟨(R (R Z1815 u100 100) u107 107),Z3548,(R Z5772 u106 106),(R (R Z1815 u100 100) u107 107)⟩⟩,⟨⟨(R u7 Z335 7),Z2210,Z4358,(R Z6868 u68 68)⟩,⟨(R u93 Z1051 93),Z2699,Z5099,Z7597⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u57 Z3022 57),(R Z5476 u107 107),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,⟨Z1893,Z3710,(R Z5812 u107 107),Z1893⟩⟩,⟨⟨(R u7 Z720 7),(R Z2347 u125 125),Z4654,(R Z6967 u108 108)⟩,⟨(R u71 Z1158 71),(R Z2771 u125 125),(R Z5157 u107 107),(R Z7632 u52 52)⟩,⟨(R u93 Z1591 93),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R Z5608 u106 106) u107 107),(R u93 Z1591 93)⟩,⟨Z1962,Z3784,(R Z6726 u68 68),Z1962⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1973,Z3823,(R (R Z6755 u68 68) u75 75)⟩,⟨(R u80 (R u71 Z740 71) 80),Z2401,Z4698,(R Z6988 u108 108)⟩,⟨(R u71 Z1171 71),(R u126 Z2813 126),(R Z5172 u114 114),Z7705⟩,⟨(R u30 (R u28 Z1617 28) 30),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5613 u106 106),(R u30 (R u28 Z1617 28) 30)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u71 Z2023 71),Z3881,(R Z6815 u68 68)⟩,⟨(R u90 (R u82 Z892 82) 90),(R u57 Z2512 57),(R (R Z4956 u78 78) u106 106),(R (R Z7244 u75 75) u108 108)⟩,⟨Z1219,(R Z2875 u127 127),Z5245,(R Z7801 u52 52)⟩,⟨(R u36 Z1726 36),Z3498,(R Z5741 u114 114),(R u36 Z1726 36)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2086 57),Z4170,(R Z6857 u68 68)⟩,⟨(R u28 Z975 28),Z2644,(R (R (R Z5023 u78 78) u107 107) u114 114),(R (R (R Z7288 u52 52) u75 75) u108 108)⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),(R Z2929 u128 128),Z5441,(R (R Z7828 u52 52) u108 108)⟩,⟨(R u36 Z1823 36),Z3586,(R Z5783 u106 106),(R u36 Z1823 36)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R u36 Z2247 36),(R (R Z4554 u106 106) u107 107),(R (R Z6876 u52 52) u68 68)⟩,⟨Z1079,(R (R Z2715 u100 100) u114 114),Z5123,Z7605⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u57 Z3034 57),Z5489,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z1908,Z3733,Z5847,Z1908⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u7 Z1984 7),Z3828,(R (R Z6761 u68 68) u75 75)⟩,⟨(R u80 (R u76 Z790 76) 80),Z2429,(R Z4913 u78 78),(R Z7018 u108 108)⟩,⟨Z1194,(R u63 Z2830 63),Z5183,Z7715⟩,⟨(R u65 Z1689 65),Z3351,(R (R Z5619 u107 107) u114 114),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u36 Z2047 36),(R Z4062 u78 78),(R Z6822 u68 68)⟩,⟨Z926,(R u121 Z2550 121),(R Z4962 u78 78),(R Z7264 u75 75)⟩,⟨Z1226,Z2888,(R (R Z5279 u107 107) u114 114),(R Z7810 u52 52)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),Z3505,(R (R (R Z5755 u106 106) u107 107) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z2157 u46 46) u58 58),Z4234,(R (R Z6861 u52 52) u68 68)⟩,⟨(R u82 Z997 82),Z2659,(R Z5052 u78 78),(R Z7388 u108 108)⟩,⟨(R u28 Z1399 28),(R u121 Z2955 121),(R (R Z5464 u106 106) u107 107),(R (R Z7838 u52 52) u108 108)⟩,⟨(R u36 Z1831 36),Z3653,(R Z5798 u107 107),(R u36 Z1831 36)⟩⟩,⟨⟨(R u1 Z398 1),Z2254,(R Z4590 u107 107),(R (R Z6880 u68 68) u108 108)⟩,⟨(R Z1126 u94 94),Z2735,(R Z5142 u114 114),(R Z7614 u108 108)⟩,⟨Z1553,(R (R Z3069 u107 107) u127 127),(R Z5497 u114 114),Z1553⟩,⟨Z1924,Z3762,Z5864,Z1924⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z2007 71),Z3859,(R (R Z6775 u68 68) u108 108)⟩,⟨(R u80 (R u76 Z803 76) 80),Z2454,(R Z4922 u78 78),(R Z7216 u75 75)⟩,⟨Z1201,Z2854,Z5188,(R Z7732 u52 52)⟩,⟨(R u65 Z1698 65),Z3382,Z5627,(R u65 Z1698 65)⟩⟩,⟨⟨Z267,Z2070,(R Z4102 u78 78),(R Z6832 u68 68)⟩,⟨Z952,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R Z4985 u78 78) u114 114),(R (R Z7268 u75 75) u108 108)⟩,⟨Z1231,Z2910,(R Z5433 u106 106),(R Z7817 u52 52)⟩,⟨Z1791,Z3525,(R Z5761 u106 106),Z1791⟩⟩,⟨⟨(R u71 Z331 71),Z2196,Z4342,(R (R Z6865 u68 68) u108 108)⟩,⟨Z1023,Z2664,Z5089,(R Z7584 u108 108)⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u63 (R u57 Z3019 57) 63),(R Z5470 u106 106),Z7847⟩,⟨(R (R u36 Z1844 36) u52 52),Z3691,(R Z5808 u107 107),(R (R u36 Z1844 36) u52 52)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z2316 u46 46) u61 61),(R Z4610 u107 107),(R Z6912 u75 75)⟩,⟨(R u7 Z1139 7),(R Z2767 u125 125),(R (R Z5151 u106 106) u114 114),Z7624⟩,⟨(R u93 Z1580 93),(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z5598 u106 106),(R u93 Z1580 93)⟩,⟨Z1937,Z3778,(R Z6723 u68 68),Z1937⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z2016 71),Z3866,(R Z6811 u68 68)⟩,⟨(R u82 (R u65 Z840 65) 82),(R u80 Z2489 80),(R Z4932 u78 78),(R (R Z7225 u52 52) u75 75)⟩,⟨Z1212,Z2863,(R Z5237 u106 106),(R Z7778 u108 108)⟩,⟨Z1706,Z3422,(R Z5641 u114 114),Z1706⟩⟩,⟨⟨(R u7 Z314 7),(R Z2078 u100 100),(R Z4154 u107 107),(R Z6849 u68 68)⟩,⟨Z966,(R Z2635 u52 52),(R (R (R Z5012 u78 78) u106 106) u107 107),(R Z7278 u75 75)⟩,⟨(R u28 Z1346 28),Z2923,(R Z5437 u114 114),Z7824⟩,⟨(R (R Z1816 u100 100) u107 107),Z3581,(R (R Z5777 u106 106) u114 114),(R (R Z1816 u100 100) u107 107)⟩⟩,⟨⟨(R u7 Z337 7),Z2213,(R Z4430 u106 106),(R Z6869 u68 68)⟩,⟨(R u93 Z1058 93),Z2701,(R Z5117 u106 106),Z7598⟩,⟨(R u93 Z1487 93),(R u63 (R u57 Z3029 57) 63),(R Z5478 u107 107),(R u93 Z1487 93)⟩,⟨Z1894,Z3712,(R Z5814 u107 107),Z1894⟩⟩,⟨⟨(R u7 Z722 7),(R u126 Z2377 126),Z4662,Z6974⟩,⟨(R u71 Z1161 71),(R u126 Z2800 126),(R Z5158 u107 107),(R Z7663 u108 108)⟩,⟨(R Z1604 u127 127),(R (R (R (R Z3123 u92 92) u108 108) u122 122) u128 128),(R Z5609 u106 106),(R Z1604 u127 127)⟩,⟨Z1965,Z3786,(R (R Z6727 u68 68) u108 108),Z1965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1975,Z3824,(R (R Z6756 u68 68) u75 75)⟩,⟨(R u71 Z745 71),(R u63 Z2404 63),(R Z4904 u78 78),Z7011⟩,⟨(R u71 Z1172 71),(R u126 Z2818 126),Z5174,(R Z7708 u108 108)⟩,⟨(R u80 Z1640 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5615 u106 106),(R u80 Z1640 80)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2024,Z3882,(R (R Z6816 u52 52) u68 68)⟩,⟨(R u90 (R u82 Z895 82) 90),(R u121 Z2544 121),(R (R Z4957 u78 78) u107 107),(R Z7258 u75 75)⟩,⟨Z1223,(R Z2876 u127 127),(R (R Z5268 u106 106) u107 107),(R Z7806 u52 52)⟩,⟨Z1729,Z3500,Z5748,Z1729⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z2089 57),Z4174,(R Z6858 u68 68)⟩,⟨Z976,Z2645,(R (R Z5025 u78 78) u107 107),(R (R Z7289 u75 75) u108 108)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z2930 u128 128),(R Z5454 u106 106),(R Z7829 u108 108)⟩,⟨(R u36 Z1825 36),Z3609,(R Z5784 u106 106),(R u36 Z1825 36)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z2248,(R Z4562 u106 106),(R Z6877 u68 68)⟩,⟨(R u82 Z1103 82),(R (R Z2716 u100 100) u114 114),Z5125,Z7607⟩,⟨(R u62 (R u30 Z1515 30) 62),(R u121 Z3046 121),Z5491,(R u62 (R u30 Z1515 30) 62)⟩,⟨Z1909,Z3756,Z5848,Z1909⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1987 7),Z3830,(R (R Z6763 u68 68) u75 75)⟩,⟨(R u80 (R u76 Z791 76) 80),(R (R Z2448 u107 107) u127 127),(R Z4916 u78 78),Z7022⟩,⟨Z1195,(R u63 Z2836 63),Z5184,(R Z7723 u108 108)⟩,⟨(R u65 Z1692 65),Z3353,(R Z5621 u107 107),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2054,(R (R Z4082 u78 78) u106 106),(R Z6824 u68 68)⟩,⟨Z935,(R u121 Z2551 121),(R Z4964 u78 78),(R Z7265 u75 75)⟩,⟨Z1228,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5299 u114 114),(R Z7812 u108 108)⟩,⟨(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114),Z3506,(R (R Z5757 u106 106) u107 107),(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z2159 u10 10) u46 46) u58 58),Z4246,(R Z6862 u68 68)⟩,⟨(R u82 Z1000 82),Z2660,(R Z5054 u78 78),Z7579⟩,⟨(R u28 Z1401 28),(R u121 Z2956 121),(R Z5466 u106 106),(R Z7843 u108 108)⟩,⟨(R u36 Z1833 36),Z3658,(R Z5800 u107 107),(R u36 Z1833 36)⟩⟩,⟨⟨(R Z514 u12 12),(R u36 Z2256 36),(R Z4594 u107 107),(R (R Z6883 u52 52) u68 68)⟩,⟨(R u7 Z1132 7),(R (R Z2740 u54 54) u61 61),Z5144,Z7615⟩,⟨(R u63 Z1560 63),Z3071,Z5499,(R u63 Z1560 63)⟩,⟨Z1925,Z3763,Z5866,Z1925⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z2010 71),Z3860,(R Z6806 u68 68)⟩,⟨(R u80 (R Z808 u78 78) 80),(R (R Z2475 u46 46) u64 64),(R Z4926 u78 78),(R Z7218 u75 75)⟩,⟨Z1203,Z2855,Z5209,Z7769⟩,⟨(R u65 Z1700 65),Z3384,Z5630,(R u65 Z1700 65)⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),Z2072,(R Z4114 u78 78),(R (R Z6835 u68 68) u108 108)⟩,⟨Z958,(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R Z4986 u78 78),(R Z7273 u75 75)⟩,⟨Z1233,Z2911,(R Z5434 u107 107),Z7818⟩,⟨Z1803,Z3545,(R Z5766 u106 106),Z1803⟩⟩,⟨⟨(R u71 Z332 71),Z2198,(R Z4346 u114 114),(R Z6866 u68 68)⟩,⟨(R Z1044 u29 29),Z2665,(R Z5093 u107 107),Z7585⟩,⟨(R u28 (R (R Z1417 u12 12) u26 26) 28),(R u57 Z3020 57),(R Z5474 u107 107),(R (R Z7851 u52 52) u108 108)⟩,⟨Z1871,Z3707,(R Z5809 u107 107),Z1871⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),Z2325,Z4642,(R (R Z6913 u75 75) u108 108)⟩,⟨(R u7 Z1141 7),(R Z2769 u125 125),(R Z5153 u106 106),(R (R Z7628 u52 52) u108 108)⟩,⟨(R u93 Z1581 93),(R (R (R Z3119 u92 92) u122 122) u128 128),Z5603,(R u93 Z1581 93)⟩,⟨Z1952,Z3780,(R Z6724 u68 68),Z1952⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z2019 71),Z3868,(R Z6812 u68 68)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u80 Z2495 80),(R Z4933 u78 78),(R Z7226 u75 75)⟩,⟨Z1213,Z2864,(R Z5241 u114 114),(R (R Z7792 u52 52) u108 108)⟩,⟨Z1712,Z3425,Z5645,Z1712⟩⟩,⟨⟨(R u7 Z317 7),(R Z2079 u100 100),Z4158,(R Z6851 u68 68)⟩,⟨Z967,(R Z2637 u52 52),(R (R (R Z5015 u78 78) u106 106) u114 114),(R (R Z7279 u75 75) u108 108)⟩,⟨(R u28 Z1347 28),(R Z2925 u128 128),Z5438,(R Z7825 u52 52)⟩,⟨(R u36 Z1819 36),Z3582,(R Z5779 u106 106),(R u36 Z1819 36)⟩⟩,⟨⟨(R u7 Z340 7),Z2243,(R Z4434 u107 107),(R (R Z6870 u68 68) u108 108)⟩,⟨(R u93 Z1067 93),Z2710,(R Z5118 u107 107),(R Z7601 u108 108)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u63 (R u57 Z3030 57) 63),(R Z5479 u107 107),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z1902,Z3713,(R Z5839 u114 114),Z1902⟩⟩,⟨⟨(R u7 Z723 7),(R u126 Z2382 126),Z4666,Z6977⟩,⟨(R u71 Z1163 71),(R u126 Z2806 126),(R (R Z5159 u107 107) u114 114),Z7672⟩,⟨Z1606,(R u126 Z3207 126),(R Z5610 u106 106),Z1606⟩,⟨Z1966,Z3801,(R (R Z6751 u68 68) u75 75),Z1966⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1977,Z3825,(R (R Z6757 u68 68) u75 75)⟩,⟨(R u71 Z746 71),(R u63 Z2407 63),(R Z4906 u78 78),(R Z7012 u108 108)⟩,⟨(R u71 Z1175 71),Z2825,(R Z5179 u114 114),(R Z7710 u52 52)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5617 u107 107),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2030,Z3883,(R Z6817 u68 68)⟩,⟨(R u90 (R u82 Z901 82) 90),(R u121 Z2547 121),(R Z4958 u78 78),(R (R Z7261 u75 75) u108 108)⟩,⟨Z1224,(R Z2877 u127 127),(R (R Z5271 u106 106) u114 114),(R Z7808 u108 108)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),Z3501,(R (R Z5753 u106 106) u107 107),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩⟩,⟨⟨(R u71 Z325 71),(R u57 Z2095 57),Z4178,(R (R Z6859 u68 68) u108 108)⟩,⟨(R u28 Z978 28),Z2647,(R (R Z5043 u78 78) u114 114),(R Z7373 u108 108)⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R u57 Z2940 57),(R Z5455 u107 107),(R Z7832 u52 52)⟩,⟨(R u36 Z1827 36),Z3613,(R Z5786 u106 106),(R u36 Z1827 36)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R u36 Z2250 36),(R Z4570 u106 106),(R (R Z6878 u68 68) u108 108)⟩,⟨(R u82 Z1108 82),(R (R Z2718 u100 100) u114 114),(R Z5138 u106 106),(R Z7608 u108 108)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R u121 Z3048 121),(R Z5494 u114 114),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z1914,Z3759,Z5850,Z1914⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R u7 Z1995 7),Z3854,(R Z6767 u68 68)⟩,⟨(R u80 (R u76 Z801 76) 80),(R (R Z2450 u107 107) u127 127),(R Z4917 u78 78),(R Z7027 u108 108)⟩,⟨Z1197,Z2848,Z5185,(R Z7727 u108 108)⟩,⟨(R u65 Z1694 65),Z3355,(R Z5623 u107 107),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2059,(R (R Z4086 u78 78) u107 107),(R (R Z6825 u68 68) u108 108)⟩,⟨Z938,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4980 u78 78),(R Z7266 u75 75)⟩,⟨Z1229,(R (R (R Z2900 u52 52) u54 54) u64 64),Z5308,(R (R Z7813 u52 52) u108 108)⟩,⟨Z1765,Z3519,(R (R Z5758 u106 106) u107 107),Z1765⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z4330 u106 106),(R Z6863 u68 68)⟩,⟨(R u82 Z1009 82),Z2662,Z5060,Z7580⟩,⟨(R u28 Z1403 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z5467 u106 106) u114 114),(R (R Z7844 u52 52) u108 108)⟩,⟨(R u36 Z1836 36),Z3663,(R (R Z5805 u107 107) u114 114),(R u36 Z1836 36)⟩⟩,⟨⟨(R Z515 u12 12),(R u36 Z2259 36),(R (R Z4598 u107 107) u114 114),(R Z6909 u75 75)⟩,⟨(R u7 Z1135 7),(R (R Z2741 u54 54) u61 61),Z5146,Z7617⟩,⟨(R u63 Z1563 63),(R u28 Z3081 28),Z5500,(R u63 Z1563 63)⟩,⟨Z1928,Z3775,Z5869,Z1928⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z2012 71),Z3861,(R Z6809 u68 68)⟩,⟨Z811,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z4927 u78 78) u106 106),(R Z7220 u75 75)⟩,⟨Z1204,Z2857,(R Z5213 u107 107),(R Z7772 u108 108)⟩,⟨(R u65 Z1701 65),Z3385,Z5634,(R u65 Z1701 65)⟩⟩,⟨⟨(R (R Z295 u66 66) u78 78),Z2076,Z4130,(R (R Z6837 u52 52) u68 68)⟩,⟨Z961,Z2613,(R Z4987 u78 78),(R (R Z7274 u75 75) u108 108)⟩,⟨Z1234,Z2914,Z5435,Z7822⟩,⟨(R (R Z1813 u100 100) u107 107),Z3547,(R Z5770 u106 106),(R (R Z1813 u100 100) u107 107)⟩⟩,⟨⟨(R u71 Z333 71),Z2207,Z4350,(R (R Z6867 u52 52) u68 68)⟩,⟨Z1046,Z2697,(R Z5096 u114 114),(R Z7586 u52 52)⟩,⟨(R u28 (R (R Z1418 u12 12) u26 26) 28),(R u57 Z3021 57),(R (R Z5475 u107 107) u114 114),(R u28 (R (R Z1418 u12 12) u26 26) 28)⟩,⟨Z1879,Z3708,(R Z5811 u107 107),Z1879⟩⟩,⟨⟨(R u7 Z716 7),(R Z2342 u125 125),(R Z4650 u114 114),Z6926⟩,⟨(R u7 Z1146 7),(R Z2770 u125 125),(R Z5155 u106 106),(R Z7629 u108 108)⟩,⟨(R u93 Z1582 93),(R (R (R (R Z3120 u92 92) u108 108) u122 122) u128 128),Z5606,(R u93 Z1582 93)⟩,⟨Z1961,Z3782,(R Z6725 u68 68),Z1961⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z2021 71),Z3875,(R Z6813 u68 68)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z2501 u108 108) u128 128),(R Z4935 u78 78),(R Z7239 u75 75)⟩,⟨Z1215,(R Z2872 u127 127),Z5242,Z7798⟩,⟨(R u36 Z1723 36),Z3427,Z5648,(R u36 Z1723 36)⟩⟩,⟨⟨(R u71 Z319 71),(R Z2081 u100 100),Z4162,(R (R Z6852 u68 68) u108 108)⟩,⟨Z969,Z2640,(R (R Z5017 u78 78) u106 106),(R (R Z7283 u75 75) u108 108)⟩,⟨(R u28 Z1349 28),(R Z2926 u128 128),Z5439,Z7826⟩,⟨(R u36 Z1820 36),Z3583,(R Z5780 u106 106),(R u36 Z1820 36)⟩⟩,⟨⟨(R u7 Z341 7),(R u36 Z2244 36),(R Z4446 u114 114),(R (R Z6874 u68 68) u108 108)⟩,⟨Z1072,(R (R Z2713 u100 100) u114 114),Z5119,(R Z7603 u52 52)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u63 (R u57 Z3031 57) 63),Z5483,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z1903,Z3716,(R Z5841 u114 114),Z1903⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R u126 Z2388 126),(R Z4674 u114 114),(R Z6978 u108 108)⟩,⟨(R u71 Z1167 71),(R u126 Z2807 126),(R Z5161 u107 107),(R (R Z7683 u52 52) u108 108)⟩,⟨(R u30 (R u28 Z1607 28) 30),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z5611 u106 106) u114 114),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z1971,Z3803,(R (R Z6752 u68 68) u75 75),Z1971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12062 ok12062)
