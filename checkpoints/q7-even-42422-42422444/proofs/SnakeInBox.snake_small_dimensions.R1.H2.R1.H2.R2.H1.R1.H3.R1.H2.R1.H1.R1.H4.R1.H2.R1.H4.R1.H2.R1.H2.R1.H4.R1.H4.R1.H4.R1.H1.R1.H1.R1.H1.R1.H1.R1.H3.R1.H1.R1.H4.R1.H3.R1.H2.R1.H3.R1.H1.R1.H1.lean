import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s39573 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1105931) (lf 7969876226739257507860) (lf 155653)) (node (lf 56628540153895) (lf 1117002666804314152) (lf 7969903275824812474438) (lf 56628540153895)) (node (lf 6107553867) (lf 137998104625160) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 855765297221763080) (lf 1958125) (lf 1958125))) (node (node (lf 95118293082253) (lf 12214919222) (lf 7969930271034297679894) (lf 95118293082253)) (node (lf 7449468971) (lf 126455380754476) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429731860) (lf 134702523645972) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1941693) (lf 972868784883023880) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 139647037456474) (lf 936857579513495584) (lf 1220629)) (node (lf 9076653869361651925158) (lf 900825485704495168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 1130496975964553252) (lf 14832803997) (lf 14832803997)) (node (lf 3293473) (lf 675616912067182604) (lf 3293473) (lf 3293473))) (node (node (lf 103914386137229) (lf 8265096193911231774748) (lf 7969786166841337839658) (lf 103914386137229)) (node (lf 13356277955) (lf 1008922871206723668) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 134703463465030) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 828744804740546580) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 1008892087498440732) (lf 738672804677025814) (lf 1204363)) (node (lf 1333088032240467976) (lf 123151745499176) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6241738765) (lf 138000520839176) (lf 6241738765) (lf 6241738765)) (node (lf 2007219) (lf 891795194289242120) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 1144019866924613643) (lf 828753601236353050) (lf 647215)) (node (lf 35737416622121) (lf 1026915280154820652) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 1130496975025029142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443678910) (lf 104465953177608) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10256632915856606773254) (lf 136348770959466) (lf 7231889378995314442276) (lf 10256632915856606773254)) (node (lf 21072527386) (lf 1026926274868363328) (lf 21072527386) (lf 21072527386)) (node (lf 1144037465621381278) (lf 1130496976098770982) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326251) (lf 8781343810401557757964) (lf 3326251) (lf 3326251))) (node (node (lf 4228112407) (lf 1116978477548650524) (lf 909828291610361904) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 9372062998708729348180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1103500668712976446) (lf 1892581) (lf 1892581)) (node (lf 3408225) (lf 7674539170375017906196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 6040125451) (lf 6494001593950499291158) (lf 4630683653)) (node (lf 26941055131661) (lf 1117019159478976552) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 138003608223752) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 999883785980035080) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 1008922874092453972) (lf 8191264180520473935898) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 109963377180726) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930377) (lf 1130493676758532122) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 972885277557686280) (lf 3178761) (lf 3178761))) (node (node (lf 5972959241) (lf 7822194192156302082076) (lf 999900283352629284) (lf 5972959241)) (node (lf 140200686117023) (lf 9372062987713613070400) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709890961617) (lf 1103503965637296166) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522871) (lf 7674584201973245181964) (lf 3522871) (lf 3522871))) (node (node (lf 6510092321) (lf 94564040146984) (lf 936856486981271620) (lf 6510092321)) (node (lf 12027736546106405347334) (lf 15435907174) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13355938164705535475786) (lf 1130534361910591562) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539307) (lf 6493992585651732906004) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 11543863340) (lf 972878684648833046) (lf 1630343)) (node (lf 130304007577741) (lf 864785693569187884) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448521) (lf 1103489670241091596) (lf 14027448521) (lf 14027448521)) (node (lf 206716307161176) (lf 101166075904008) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 868363) (lf 972874282441244704) (lf 1204243)) (node (lf 101717107957927) (lf 139650191573046) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955624935450) (lf 138000118136864) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 5534689831825006821388) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 7822284264148849655836) (lf 891813892429758502) (lf 18143888236565)) (node (lf 106115691389105) (lf 1117002666804461640) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 138001058758704) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 909828289194442764) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 1144014369366392872) (lf 7305793463174249873470) (lf 1351717)) (node (lf 44535120437257) (lf 136347495776346) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 792710503452475400) (lf 69826438324327) (lf 69826438324327)) (node (lf 3187075) (lf 7969759133148945661972) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 8191246162823429537812) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1026937269984591912) (lf 8191327255104513048646) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 137998775795720) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941713) (lf 936830091722391560) (lf 1941713) (lf 1941713))) (node (node (lf 774698310208405636) (lf 1026920779659116598) (lf 747682203089240090) (lf 774698310208405636)) (node (lf 11879702699) (lf 1008900880974168108) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 1130512368053829652) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975227999) (lf 882798990016725000) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5704491029) (lf 1026943867054456843) (lf 972888576092618784) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 8265096213702441074752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1103486373316771876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 7453160222693544607756) (lf 3309861) (lf 3309861))) (node (node (lf 990895282651873428) (lf 9150539909450900865052) (lf 972878685991010346) (lf 990895282651873428)) (node (lf 13624729795) (lf 1117009263874228308) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 134704134553680) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539285) (lf 7674521155976508391444) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 1116978477548142603) (lf 855766396733489174) (lf 1597587)) (node (lf 25841543503907) (lf 136347495645224) (lf 25841543503907) (lf 25841543503907)) (node (lf 12249124504285802479684) (lf 138001460477960) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 2023603) (lf 999881586956746760) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 1008916276754251848) (lf 7453277323980437848090) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 9371981911925203976236) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769429) (lf 1130507970141470742) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 114361557975048) (lf 3187075) (lf 3187075))) (node (node (lf 100065692762246) (lf 864776894657396764) (lf 828759099465662500) (lf 100065692762246)) (node (lf 105565801250972) (lf 1144019866924826688) (lf 105565801250972) (lf 105565801250972)) (node (lf 53332690018385) (lf 138001058676774) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 101164465258508) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 1008892085552283676) (lf 7305793455477668479024) (lf 12819095707)) (node (lf 125908377182341) (lf 868442) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999689) (lf 1103496271069052996) (lf 16711999689) (lf 16711999689)) (node (lf 3375461) (lf 747678904554356756) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 126452897726504) (lf 8191102048734865047574) (lf 13221601413)) (node (lf 59926403915789) (lf 1144050653250650152) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730831) (lf 1130485979237498892) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 12348293128) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 1144030862041055243) (lf 101166075904032) (lf 3288473613)) (node (lf 2523172) (lf 9371846809433940754486) (lf 2523172) (lf 2523172)) (node (lf 136354006204616) (lf 138001058578458) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178765) (lf 936857579513495560) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 8412490002516081475612) (lf 7305793448880598712356) (lf 50029725442067)) (node (lf 1144019871287656622) (lf 9150539933640156676168) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123709958062288) (lf 1130500274902138922) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506491) (lf 7453232280287582666764) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 94565113888808) (lf 936857586492899398) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 17046683754) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164155175485482) (lf 1130534362313244752) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3482023) (lf 7453223277486374420500) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 1008900883591462956) (lf 7305793441184017317910) (lf 1138699)) (node (lf 8707709976289488486564) (lf 900814489514475564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399313) (lf 1130517865075179532) (lf 14027399313) (lf 14027399313)) (node (lf 16711884985) (lf 909817289648668680) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812127763) (lf 16644137080) (lf 111063023042592) (lf 1812127763)) (node (lf 135802505339063) (lf 8486511180285328752694) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321755) (lf 138001460477984) (lf 6510321755) (lf 6510321755)) (node (lf 3424537) (lf 6124985642184786214924) (lf 3424537) (lf 3424537))) (node (node (lf 51129237069837) (lf 864776897476165660) (lf 999900283486847014) (lf 51129237069837)) (node (lf 106115624304816) (lf 1026930673317609544) (lf 106115624304816) (lf 106115624304816)) (node (lf 1603336999258325028) (lf 1130512369932877872) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 7674701295563557027852) (lf 3293511) (lf 3293511))) (node (node (lf 6778331173) (lf 1008911876090232872) (lf 7674755366246876266558) (lf 6778331173)) (node (lf 12101460473106039078920) (lf 9371972933313251541088) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438291535) (lf 909804095508938760) (lf 69826438291535) (lf 69826438291535)) (node (lf 3416479) (lf 855785094202769428) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 954848888546885639) (lf 7969930269934786052116) (lf 1106053)) (node (lf 1035923583015338118) (lf 1144030862041055272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624688778) (lf 16844587016) (lf 13624688778) (lf 13624688778)) (node (lf 130857723101360) (lf 693636807732150280) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 139271) (lf 954868679756480523) (lf 882790193923620890) (lf 139271)) (node (lf 11745452199) (lf 1116987273641672748) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 1130525562193559572) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640414) (lf 999892582073188360) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954848892909928580) (lf 1117015860944044043) (lf 999917870841004064) (lf 954848892909928580)) (node (lf 136352328261814) (lf 12885639232) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658228184424664121374) (lf 1130512369127571492) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 6272586616372495335436) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 125354795368476) (lf 7674755355251759988778) (lf 1302559)) (node (lf 15235375299) (lf 9150593983432754987092) (lf 15235375299) (lf 15235375299)) (node (lf 16040911047) (lf 138003608961118) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 6125012668180596998164) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 94560953106439) (lf 936831191234117654) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 123152416636968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 138001997414408) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 765696601867108360) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 109960491778120) (lf 936849887898239002) (lf 1433739)) (node (lf 11215908654132547092496) (lf 7379562420672666271798) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8120901717) (lf 1103492969447112726) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 882809985133166600) (lf 3252619) (lf 3252619))) (node (node (lf 1543675913) (lf 85767947091996) (lf 7674638258362913259556) (lf 1543675913)) (node (lf 69823350956087) (lf 8486529200181396406336) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 1130511269750145062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375413) (lf 909804095509102604) (lf 3375413) (lf 3375413))) (node (node (lf 14966841503) (lf 1116978477548781596) (lf 8191327243009885143088) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 126458870415456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040009) (lf 1103496271203270726) (lf 2040009) (lf 2040009)) (node (lf 3506533) (lf 855765297221861396) (lf 3506533) (lf 3506533)))) (node (node (node (lf 882795696851353733) (lf 136348770959400) (lf 7305703369191469744150) (lf 882795696851353733)) (node (lf 97318390292621) (lf 819749697295401004) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1130493675819008012) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 111055640723464) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 15033491552) (lf 101166210138144) (lf 5435957257)) (node (lf 1499191) (lf 8486457137089800208438) (lf 1499191) (lf 1499191)) (node (lf 52233044189211) (lf 1103492969715548186) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293453) (lf 936859778536783880) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 7822239228152575868956) (lf 7969930278730879074340) (lf 85232590831888008332066826)) (node (lf 1144019320927797406) (lf 125357748158536) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7181475939) (lf 1130512369530224682) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 900819985864507432) (lf 972888582535184458) (lf 12013838499)) (node (lf 1646665) (lf 1117015860944044122) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 1130534363252768862) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 6494001592850987663380) (lf 3252619) (lf 3252619)))) (node (node (node (lf 614411) (lf 94565113888779) (lf 8191237156723686408214) (lf 614411)) (node (lf 8707709976289488437388) (lf 116559775957036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 1130485979774369812) (lf 6107603027) (lf 6107603027)) (node (lf 25502253148) (lf 765703198936973320) (lf 25502253148) (lf 25502253148))) (node (node (lf 12013707411) (lf 123151745499147) (lf 130854232637472) (lf 12013707411)) (node (lf 105015642841255) (lf 9371972910223507357750) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321749) (lf 138002668584992) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 7010429357724455305228) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875817996) (lf 900805693421453340) (lf 7674728331454972461094) (lf 10478164982626875817996)) (node (lf 4765294659) (lf 9372062992111659581512) (lf 4765294659) (lf 4765294659)) (node (lf 15369789605) (lf 1103500667773452336) (lf 15369789605) (lf 15369789605)) (node (lf 3195211) (lf 7969885229540465754124) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565637) (lf 1116998268757737512) (lf 8191327250706466537534) (lf 125905692565637)) (node (lf 119311039013063) (lf 1117015860944126048) (lf 119311039013063) (lf 119311039013063)) (node (lf 17114718439) (lf 675621309442588680) (lf 17114718439) (lf 17114718439)) (node (lf 3539325) (lf 936849887495585812) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 10469212171) (lf 6125012669280108625942) (lf 1597573)) (node (lf 26940786663461) (lf 15435874344) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315529803) (lf 137999849668616) (lf 7315529803) (lf 7315529803)) (node (lf 203417570787410) (lf 792716001010696200) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 647179) (lf 1008911876090232843) (lf 6272631660065350516762) (lf 647179)) (node (lf 16040452263) (lf 1008900881645305900) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 1103472078725873686) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310388959) (lf 909823886718533640) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 116558702747780) (lf 1144040758250029158) (lf 7969741127546529169444) (lf 116558702747780)) (node (lf 4228210715) (lf 12885770304) (lf 4228210715) (lf 4228210715)) (node (lf 140202833862815) (lf 1103500666968145956) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457321) (lf 7231817308207136849932) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 139648446742556) (lf 8781623050071129653290) (lf 6375612447)) (node (lf 6778593349) (lf 9150611997831264501844) (lf 6778593349) (lf 6778593349)) (node (lf 131407143526599) (lf 1130512370872401982) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 7010456383720266088468) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 105557411561483) (lf 6493992586751244533782) (lf 1409392645)) (node (lf 94569476931722) (lf 125351439925288) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 138002668584968) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 891797393312530440) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 14227767307) (lf 7453376403172240179226) (lf 1695879)) (node (lf 106114751766673) (lf 8486367065097252634678) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901705) (lf 1130522263792844822) (lf 8120901705) (lf 8120901705)) (node (lf 3449251) (lf 972881979022753800) (lf 3449251) (lf 3449251))) (node (node (lf 5972877321) (lf 1116978477548240924) (lf 891813892295540772) (lf 5972877321)) (node (lf 106115691372719) (lf 9150620994035402981440) (lf 106115691372719) (lf 106115691372719)) (node (lf 12986944727638820388896) (lf 1103496269055787046) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3506485) (lf 6493992581253686394892) (lf 3506485) (lf 3506485))) (node (node (lf 4362346525) (lf 864785690750451752) (lf 936853188446388286) (lf 4362346525)) (node (lf 56629748359235) (lf 126459138850916) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930564976683) (lf 1130534361642156102) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 936830091722489876) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 900814492802809900) (lf 882806692101259286) (lf 319495)) (node (lf 130303739125901) (lf 864785692495446060) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 1103478675124649996) (lf 1712209) (lf 1712209)) (node (lf 1144050661371723958) (lf 130849265942536) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 11879456909) (lf 15301959780) (lf 909820588183601184) (lf 11879456909)) (node (lf 1396180759832092710) (lf 125356540198966) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 52232909840411) (lf 1130534358689366042) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 972891874627551240) (lf 3260687) (lf 3260687))) (node (node (lf 86871888846986) (lf 8486322014807327686684) (lf 7305703377987562766374) (lf 86871888846986)) (node (lf 175926223028256) (lf 139651399532616) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 1130522265135022122) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 7453277316283856453644) (lf 3506497) (lf 3506497))) (node (node (lf 15235080355) (lf 1008906378532012072) (lf 999913478834339920) (lf 15235080355)) (node (lf 48933703852103) (lf 1117018059967332442) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941733) (lf 76967961526280) (lf 1941733) (lf 1941733)) (node (lf 3449251) (lf 7969741118750436147220) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1663115) (lf 1144008872681259052) (lf 7674755344256643710998) (lf 1663115)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 116562394103954) (lf 1103472078591655956) (lf 116562394103954) (lf 116562394103954)) (node (lf 2007277) (lf 882796790993436680) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 126452897726554) (lf 936856480001851424) (lf 14161207443)) (node (lf 135802505322663) (lf 9372062982216054931510) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820701) (lf 138004682096672) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 7674512144379207122956) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186389) (lf 9150485866255372320796) (lf 7969930279830390702118) (lf 103914386186389)) (node (lf 5570617411) (lf 126458065109076) (lf 5570617411) (lf 5570617411)) (node (lf 15369543845) (lf 1130534360165761072) (lf 15369543845) (lf 15369543845)) (node (lf 3178833) (lf 6051207677487115059220) (lf 3178833) (lf 3178833))) (node (node (lf 125355399856260) (lf 109957203165224) (lf 7969903274725300846660) (lf 125355399856260)) (node (lf 14027399365) (lf 1144039658134257764) (lf 14027399365) (lf 14027399365)) (node (lf 17114718383) (lf 747678904554258440) (lf 17114718383) (lf 17114718383)) (node (lf 3441023) (lf 8191210134026410508308) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 85771235426332) (lf 7453376399873705295892) (lf 286725)) (node (lf 88858040197222780681601030) (lf 14227767336) (lf 8781560015069509140550) (lf 88858040197222780681601030)) (node (lf 6107521091) (lf 134700106678280) (lf 6107521091) (lf 6107521091)) (node (lf 1958097) (lf 882786895388639240) (lf 1958097) (lf 1958097))) (node (node (lf 95118293049477) (lf 12214951990) (lf 8191327228716233981974) (lf 95118293049477)) (node (lf 4228243495) (lf 11543593004) (lf 4228243495) (lf 4228243495)) (node (lf 12544182333624451366932) (lf 138001058529300) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1810621) (lf 999890383049900040) (lf 1810621) (lf 1810621))) (node (node (lf 172051) (lf 139646433181707) (lf 972886377069330464) (lf 172051)) (node (lf 9076653869361651925142) (lf 9150485886046581620800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160135106716) (lf 1103478676735262756) (lf 123160135106716) (lf 123160135106716)) (node (lf 3178789) (lf 6051207673089068548108) (lf 3178789) (lf 3178789))) (node (node (lf 121506572181645) (lf 8412670146501176623132) (lf 855785095679164458) (lf 121506572181645)) (node (lf 13624713411) (lf 1026937269984641108) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 138001998348358) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424597) (lf 7010438369321756573716) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 85769020735495) (lf 747680004065984534) (lf 1335435)) (node (lf 1333091880732508168) (lf 125351037190184) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7315480589) (lf 16443179016) (lf 7315480589) (lf 7315480589)) (node (lf 2056439) (lf 909809593067159560) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 13422878792) (lf 7453232287984164061210) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 9150611975841031946284) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 1130500273559961622) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555360443547838) (lf 107764488110088) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100615985488019) (lf 139646433312779) (lf 7305676355290286866468) (lf 100615985488019)) (node (lf 12953559213) (lf 1035933474257322048) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621381278) (lf 1103478676869480486) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375405) (lf 738667307118886924) (lf 3375405) (lf 3375405))) (node (node (lf 6375596055) (lf 1144000075715526684) (lf 972878686393663536) (lf 6375596055)) (node (lf 125908377182403) (lf 15033172058) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999717) (lf 1130525565012131902) (lf 16711999717) (lf 16711999717)) (node (lf 3440993) (lf 7969687075554907602964) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 123154362794024) (lf 828753600967917590) (lf 4630814725)) (node (lf 24741897609229) (lf 1144040757645852712) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 138004682096648) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 90162369658888) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1026937269984591883) (lf 8781559990880253329434) (lf 1187857)) (node (lf 12282388643) (lf 900819987072614454) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454554312) (lf 1130494776270176282) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227913) (lf 999906875724562440) (lf 3227913) (lf 3227913))) (node (node (lf 1261056276323008520) (lf 94568469331996) (lf 1071957877390688292) (lf 1261056276323008520)) (node (lf 140200551833775) (lf 116561655005256) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013431976714764496) (lf 1130525563401519142) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359035) (lf 7969732107153134878732) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919820304) (lf 1008900880973791272) (lf 972885284000301124) (lf 87046201075363972919820304)) (node (lf 12027736546106338197510) (lf 136354877866086) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13355938164705535475754) (lf 1103500669920936016) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3285391) (lf 828752501322055700) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751602697) (lf 94564040146951) (lf 1071957876451164182) (lf 2751602697)) (node (lf 103915460010125) (lf 9150449846254446313516) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 1130512367516958732) (lf 15101206735) (lf 15101206735)) (node (lf 25233924184) (lf 855774093314916360) (lf 25233924184) (lf 25233924184))) (node (node (lf 1543675923) (lf 1138794) (lf 104465953177632) (lf 1543675923)) (node (lf 101717107957911) (lf 1116992771199811638) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765561280206010400794) (lf 138000520839200) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 5682263784414951669772) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 105563585773596) (lf 909828290939273254) (lf 18143888236557)) (node (lf 106115557171377) (lf 1144024264971337800) (lf 106115557171377) (lf 106115557171377)) (node (lf 55531981545509) (lf 1103486374122078256) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211591) (lf 936849886958714892) (lf 3211591) (lf 3211591))) (node (node (lf 6778298403) (lf 954868679756480552) (lf 7969876249829001691198) (lf 6778298403)) (node (lf 48933166948361) (lf 139646433312858) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 101164465094664) (lf 61030076833871) (lf 61030076833871)) (node (lf 3219847) (lf 828759098391920660) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 864776894657298443) (lf 7674755343157132083220) (lf 548883)) (node (lf 100617059360931) (lf 1035944469373550632) (lf 8191327260602071187536) (lf 100617059360931)) (node (lf 99740291233317385788735498) (lf 134700509380616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941681) (lf 972858889278226440) (lf 1941681) (lf 1941681))) (node (node (lf 774704907479523466) (lf 100064887128118) (lf 765696601867157530) (lf 774704907479523466)) (node (lf 11879702695) (lf 1026915279752085548) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 1130514567077117972) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975227967) (lf 891806189405683720) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 117108525670547) (lf 1035951068658057312) (lf 999910174259494944) (lf 117108525670547)) (node (lf 136902151184567) (lf 954868681233039424) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701903) (lf 1130507971080994852) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 7969669056758351577100) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873420) (lf 9371900838335818137628) (lf 7453340383171314171946) (lf 990895282651873420)) (node (lf 14161600707) (lf 1144030862041104468) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 138002669437008) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 7969669061156398088212) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 882787994900365334) (lf 1597603)) (node (lf 3154485291) (lf 139646433181736) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285802430476) (lf 134703328296968) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2056419) (lf 1071939182068416520) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 1026930675263766600) (lf 882806692369694746) (lf 1433745)) (node (lf 11215841098488869093392) (lf 1116987273641803820) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288981) (lf 1103489670912180246) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 118759604551688) (lf 3195139) (lf 3195139))) (node (node (lf 100066162565254) (lf 900805692213231644) (lf 7010555471708161441828) (lf 100066162565254)) (node (lf 1564735) (lf 8412724209487914467392) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1103486373450989606) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211569) (lf 855760899175350284) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 9150593952646429409308) (lf 7969876242132420296752) (lf 14966579355)) (node (lf 1026937276696404162) (lf 16643981402) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2040037) (lf 1103500669115629636) (lf 2040037) (lf 2040037)) (node (lf 3391845) (lf 765693303332274196) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 126450682626059) (lf 6494019608349008805910) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 7379517379178834346028) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 1130488178260787212) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 104457765650440) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 1106010) (lf 909817289648668704) (lf 5435957261)) (node (lf 2523156) (lf 116560447045686) (lf 2523156) (lf 2523156)) (node (lf 136354476007624) (lf 1130507970409906202) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195149) (lf 972886377069330440) (lf 3195149) (lf 3195149))) (node (node (lf 6107144219) (lf 774704904928591900) (lf 7969876235535350530084) (lf 6107144219)) (node (lf 1144019871287656606) (lf 9371900862525073948744) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123709823844560) (lf 138001058709546) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522875) (lf 7674593209172499939340) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 1116987273641295912) (lf 972886383511928902) (lf 2886000675)) (node (lf 1035937878814244998) (lf 139654620758136) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 1103503968992739416) (lf 1941613) (lf 1941613)) (node (lf 3359091) (lf 7674584206371291693076) (lf 3359091) (lf 3359091)))) (node (node (node (lf 106507) (lf 1008900880973791243) (lf 7453367393773962166294) (lf 106507)) (node (lf 8707655931444491223180) (lf 900814490588217388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206673) (lf 1130525561656688652) (lf 15101206673) (lf 15101206673)) (node (lf 1121531563521802424) (lf 936838887815544840) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570224147) (lf 17046757502) (lf 114361557975072) (lf 5570224147)) (node (lf 101717107859607) (lf 9150593966940080570422) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 138001997414432) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 6272559594774731063308) (lf 3490073) (lf 3490073))) (node (node (lf 18143888187405) (lf 9150449837458353291292) (lf 1071957877524906022) (lf 18143888187405)) (node (lf 106115624272048) (lf 9150611991234194735176) (lf 106115624272048) (lf 106115624272048)) (node (lf 13134568224772871192612) (lf 1130514568956166192) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342663) (lf 7305793435686459179020) (lf 3342663) (lf 3342663))) (node (node (lf 6778363941) (lf 1026926274868150312) (lf 7969903271426765963326) (lf 6778363941)) (node (lf 114912455614661) (lf 1035951066711900256) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503516619794991923246) (lf 936825693675814920) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441021) (lf 882806691967041556) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 954848891969896476) (lf 8191327227616722354196) (lf 1138821)) (node (lf 1035927981061849222) (lf 737320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113263322349706) (lf 134701180551176) (lf 113263322349706) (lf 113263322349706)) (node (lf 974947) (lf 82465519747080) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 12886007872) (lf 891797393312579610) (lf 253969)) (node (lf 12819226795) (lf 1144008871808548908) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 1130534358286712852) (lf 121510599237829) (lf 121510599237829)) (node (lf 1720444884563640382) (lf 101166881308680) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 116558702747794) (lf 125351439925259) (lf 1071975465952673824) (lf 116558702747794)) (node (lf 16644513974) (lf 123158187999296) (lf 16644513974) (lf 16644513974)) (node (lf 12913288357932668928030) (lf 1130514568150859812) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309863) (lf 6493947545257412608012) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 126454307012636) (lf 7969903260431649685546) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 9371954912317672259668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911015) (lf 134706147819630) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 6272586620770541846548) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 94567060045864) (lf 972859988789952534) (lf 1409359877)) (node (lf 783720904639398026) (lf 1117015860944044072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 134703730999304) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 101165404733448) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 1117002667811340360) (lf 972878684917268506) (lf 1695883)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 1130514567211335702) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 891817184522125320) (lf 3260675) (lf 3260675))) (node (node (lf 5972877333) (lf 1008892084880736284) (lf 7969786163542802956324) (lf 5972877333)) (node (lf 8523341879) (lf 1026926275271098432) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517664) (lf 1103490771497566246) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391797) (lf 972854491231813644) (lf 3391797) (lf 3391797))) (node (node (lf 999903581552459926) (lf 1144000075715657756) (lf 882809992917844030) (lf 999903581552459926)) (node (lf 1026937276495052932) (lf 15033253984) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136354878750920) (lf 1130517868967493702) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539301) (lf 882786895388737556) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1105927) (lf 139646432772107) (lf 7453277321781414592534) (lf 1105927)) (node (lf 130304007577771) (lf 9371765739143089799212) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 1130494775330652172) (lf 16040714439) (lf 16040714439)) (node (lf 17114783975) (lf 114354578259976) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288604689) (lf 15033171979) (lf 909818389160312864) (lf 3288604689)) (node (lf 34638307581975) (lf 9150539923744552026166) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278171) (lf 1130514567479771162) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162383) (lf 972888576092618760) (lf 3162383) (lf 3162383))) (node (node (lf 87421711769747) (lf 100066027552796) (lf 828755801064947750) (lf 87421711769747)) (node (lf 1581121) (lf 126457259802696) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1103492970789290026) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 7674611223571009454092) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 954863182198259752) (lf 999910180299456586) (lf 15235063971)) (node (lf 44535120453701) (lf 1144037459110920282) (lf 44535120453701) (lf 44535120453701)) (node (lf 893029) (lf 666609712007053320) (lf 893029) (lf 893029)) (node (lf 3375481) (lf 828753600833699860) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1155211) (lf 94567328989228) (lf 7674737329858134196246) (lf 1155211)) (node (lf 1433647) (lf 954857685043019820) (lf 1433647) (lf 1433647)) (node (lf 12470404363979179180050) (lf 1130488178797658132) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056429) (lf 792724797103849480) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 123154631229530) (lf 909831583300042784) (lf 14161191059)) (node (lf 105015642841239) (lf 9371981917422762115126) (lf 105015642841239) (lf 105015642841239)) (node (lf 794717) (lf 134704670638112) (lf 794717) (lf 794717)) (node (lf 3440925) (lf 7231790286609372577804) (lf 3440925) (lf 3440925))) (node (node (lf 10478164980977407000588) (lf 8265042150715703230492) (lf 7969876236634862157862) (lf 10478164980977407000588)) (node (lf 5033730115) (lf 14227816532) (lf 5033730115) (lf 5033730115)) (node (lf 130307497681093) (lf 1103503966308384816) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293515) (lf 8781559983183671934988) (lf 3293515) (lf 3293515))) (node (node (lf 94569074278532) (lf 1144019866924613672) (lf 8781623061066245931070) (lf 94569074278532)) (node (lf 14027399367) (lf 1144037459111002208) (lf 14027399367) (lf 14027399367)) (node (lf 16040911055) (lf 693635708220506120) (lf 16040911055) (lf 16040911055)) (node (lf 3359103) (lf 972878684514615316) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 10470121500) (lf 7305604289999667413014) (lf 1204359)) (node (lf 22542605918217) (lf 868392) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436432397) (lf 134701583253512) (lf 5436432397) (lf 5436432397)) (node (lf 2023669) (lf 101165136265224) (lf 2023669) (lf 2023669))) (node (node (lf 253959) (lf 1026926274868150283) (lf 6493992588950267789338) (lf 253959)) (node (lf 16040583343) (lf 9150593961442522431532) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 1130493676490096662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310257855) (lf 936845484885409800) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1237015) (lf 1144040757645852683) (lf 6494019616045590200356) (lf 1237015)) (node (lf 21072691242) (lf 136352327729216) (lf 21072691242) (lf 21072691242)) (node (lf 139653010940110) (lf 1103503965503078436) (lf 139653010940110) (lf 139653010940110)) (node (lf 3195179) (lf 7305604284502109274124) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 1008892084881145884) (lf 855785096081817648) (lf 2080595991)) (node (lf 4899512325) (lf 9371972926716181774420) (lf 4899512325) (lf 4899512325)) (node (lf 135805726941383) (lf 1103492972131467326) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 7231817312605183361044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 109960223064104) (lf 828752501456273430) (lf 2483134469)) (node (lf 95668988559498) (lf 1117018059967332392) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 134704670638088) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 909811792090447880) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 14228217940) (lf 7969885237237047148570) (lf 1433759)) (node (lf 12953460909) (lf 864791191127326774) (lf 12953460909) (lf 12953460909)) (node (lf 123709622493385) (lf 1130525562327777302) (lf 123709622493385) (lf 123709622493385)) (node (lf 3514795) (lf 891820483057057800) (lf 3514795) (lf 3514795))) (node (node (lf 2214764553) (lf 1144000075715117084) (lf 909828290805055524) (lf 2214764553)) (node (lf 106115691372703) (lf 9371981922920320254016) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025212121) (lf 1130517866820010022) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522869) (lf 828752500785184780) (lf 3522869) (lf 3522869))) (node (node (lf 6509830173) (lf 900814488306286632) (lf 972881985465417790) (lf 6509830173)) (node (lf 56630151028807) (lf 15301689444) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076801099) (lf 1130517869235929162) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 972858889278324756) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 954857684640038923) (lf 891813891356016662) (lf 581639)) (node (lf 103915728511141) (lf 8265006130714777223212) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223433) (lf 1130500272888872972) (lf 6510223433) (lf 6510223433)) (node (lf 2039929) (lf 747687700647411720) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 15436144742) (lf 972870983906312224) (lf 14026940557)) (node (lf 1396180759832092694) (lf 126456051843126) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 50033349713947) (lf 134701180551200) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 999913472794427400) (lf 3293455) (lf 3293455))) (node (node (lf 85772310036618) (lf 819740901202378780) (lf 7969786164642314584102) (lf 85772310036618)) (node (lf 175926222913568) (lf 1008916274136957000) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 1130525563669954602) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 7969786150348663422988) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 1026920777309929512) (lf 1071971072872398928) (lf 12013887651)) (node (lf 44535120453641) (lf 126450951569498) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941677) (lf 738667307118723080) (lf 1941677) (lf 1941677)) (node (lf 3473785) (lf 8781397857995132813332) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1155085) (lf 864791188308672523) (lf 7969903249436533407766) (lf 1155085)) (node (lf 7449485359) (lf 11543461932) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 891803990382395400) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 7114276875) (lf 972885277557686304) (lf 12013756563)) (node (lf 135802505322647) (lf 7822320312737077985344) (lf 135802505322647) (lf 135802505322647)) (node (lf 761885) (lf 1103473179177041956) (lf 761885) (lf 761885)) (node (lf 3211553) (lf 7969660049559096819724) (lf 3211553) (lf 3211553))) (node (node (lf 121506572230805) (lf 9371846795140289593372) (lf 8191327237512327004198) (lf 121506572230805)) (node (lf 6644359235) (lf 14227947604) (lf 6644359235) (lf 6644359235)) (node (lf 130307497435301) (lf 134702926594110) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244369) (lf 6124994653782087483412) (lf 3244369) (lf 3244369))) (node (node (lf 1026915284114751620) (lf 1008916274136809512) (lf 7969930296323065118788) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1117019159479009382) (lf 14564270277) (lf 14564270277)) (node (lf 140203773452495) (lf 765693303332175880) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506559) (lf 7305793440084505690132) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548869) (lf 774704906874748956) (lf 7674737328758622568468) (lf 548869)) (node (lf 88859811084653856798556166) (lf 116554273030184) (lf 7969930297422576746566) (lf 88859811084653856798556166)) (node (lf 7181262915) (lf 137998641561608) (lf 7181262915) (lf 7181262915)) (node (lf 1958065) (lf 891794094777597960) (lf 1958065) (lf 1958065))) (node (node (lf 6346382602072256233604) (lf 100064886997046) (lf 8781623039076013375510) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 12544200348022960848916) (lf 1130507970007253012) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1126034063100707004) (lf 792726996127137800) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 237589) (lf 139647305891930) (lf 999907975236206624) (lf 237589)) (node (lf 9076626847213796245654) (lf 9371846814931498893376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1130500274499485732) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 6272568601973985820684) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 8486457122796149047324) (lf 891813892698193962) (lf 846763051944411276)) (node (lf 14161584323) (lf 1035944469373599828) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780391) (lf 134703731900490) (lf 65428391780391) (lf 65428391780391)) (node (lf 3473749) (lf 7305586274501646270484) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 85771235967004) (lf 792716001010778134) (lf 1597579)) (node (lf 1333091880732491784) (lf 126450683035688) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436383245) (lf 16845832200) (lf 5436383245) (lf 5436383245)) (node (lf 2023651) (lf 936831191234035720) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 13422911560) (lf 828755800259641370) (lf 1187979)) (node (lf 26941055115281) (lf 9371972904725949218860) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777753) (lf 134702523662358) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 108863999754248) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 819742003734659206) (lf 774704900767809564) (lf 7453250307880231714852) (lf 819742003734659206)) (node (lf 12953559197) (lf 105560230543424) (lf 12953559197) (lf 12953559197)) (node (lf 139652943691934) (lf 1130500274633703462) (lf 139652943691934) (lf 139652943691934)) (node (lf 3457325) (lf 747674506507845644) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 8412724189696705167388) (lf 1071957878195994672) (lf 6375858207)) (node (lf 125908377215173) (lf 15301640282) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040039) (lf 1130534361105285182) (lf 2040039) (lf 2040039)) (node (lf 3490145) (lf 8191048004439824875540) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 123151745089547) (lf 7453232285785140805654) (lf 10000375941)) (node (lf 26941055082509) (lf 136347495776296) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1103463281961631756) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 91262015504392) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 116557561544788) (lf 747687700647411744) (lf 1140957193)) (node (lf 12282388627) (lf 8486403093894271664182) (lf 12282388627) (lf 12282388627)) (node (lf 123159866671304) (lf 1130496975293464602) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293449) (lf 1071964470836232200) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 774704903854850076) (lf 7453340379872779288612) (lf 1269787)) (node (lf 140200551833759) (lf 8486457146985404858440) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958095064) (lf 1130534359494672422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391803) (lf 8781388846397831544844) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 1026915279751708712) (lf 999906881764573252) (lf 1335331)) (node (lf 113812943986883) (lf 139653412798566) (lf 113812943986883) (lf 113812943986883)) (node (lf 13355938164705535279146) (lf 1130525566220091472) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3309935) (lf 7231862348601457147924) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4899282953) (lf 94564040146955) (lf 7453340372176197894166) (lf 4899282953)) (node (lf 130303739076749) (lf 9371810775139363586092) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 1130514566540247052) (lf 15101206729) (lf 15101206729)) (node (lf 16712130777) (lf 882795691481792520) (lf 16712130777) (lf 16712130777))) (node (node (lf 1812111379) (lf 16644104312) (lf 107764488110112) (lf 1812111379)) (node (lf 105015777091751) (lf 1144014369366687798) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 16443179040) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 666609712812425228) (lf 3326231) (lf 3326231))) (node (node (lf 51129505521691) (lf 864776896402423836) (lf 936849888703545382) (lf 51129505521691)) (node (lf 869299194305118384) (lf 9150593976835685220424) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1603340847750594628) (lf 1130507971886301232) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3227975) (lf 972878683977744396) (lf 3227975) (lf 3227975))) (node (node (lf 3020234789) (lf 12885426216) (lf 7453376422963449479230) (lf 3020234789)) (node (lf 48933703852041) (lf 1144050653250650202) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324303) (lf 882782497342062600) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375485) (lf 7453277320681902964756) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548899) (lf 900805696441352220) (lf 7969903248337021779988) (lf 548899)) (node (lf 127005875298467) (lf 116555346772008) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263322349706) (lf 137999044263944) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906513073) (lf 999880487445102600) (lf 15906513073) (lf 15906513073))) (node (node (lf 774704907278172292) (lf 1116992772475125814) (lf 101165404782618) (lf 774704907278172292)) (node (lf 12819243183) (lf 1035922479141044268) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785989) (lf 1130517865612050452) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975096895) (lf 909820588183601160) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 117108525670533) (lf 123154631311456) (lf 1071967769371164704) (lf 117108525670533)) (node (lf 12886417590) (lf 9150539929242110165056) (lf 12886417590) (lf 12886417590)) (node (lf 69825364451407) (lf 1103489671851704356) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 6051225687487578062860) (lf 3211559) (lf 3211559))) (node (node (lf 8117414155484147122316) (lf 10469720092) (lf 7453367404769078444074) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 8412724220483030745172) (lf 15235342531) (lf 15235342531)) (node (lf 15504007367) (lf 134704671424600) (lf 15504007367) (lf 15504007367)) (node (lf 3391835) (lf 8191029990041315360788) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 1144000075715018763) (lf 891795194289324054) (lf 7158066364012550996100)) (node (lf 7181017131) (lf 1026943867054456872) (lf 7181017131) (lf 7181017131)) (node (lf 1695823) (lf 138001863180296) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 84664543035400) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 1035937874518523976) (lf 891813891624452122) (lf 1695889)) (node (lf 11215908654132681342992) (lf 1144008871808679980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865737) (lf 1130511268676403222) (lf 66526426865737) (lf 66526426865737)) (node (lf 3219847) (lf 122058139484168) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 954848888546983964) (lf 7305703376888051138596) (lf 819742003734659206)) (node (lf 4362592311) (lf 1008911876761583680) (lf 4362592311) (lf 4362592311)) (node (lf 53332689952801) (lf 1130507971215212582) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244337) (lf 882782497342226444) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 1026906484061798428) (lf 7674737344151785357360) (lf 12819095703)) (node (lf 954873085387358340) (lf 17046683738) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876169) (lf 1130525565414785092) (lf 1876169) (lf 1876169)) (node (lf 3424613) (lf 792714901499150356) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 9329000488) (lf 7453250300183650320406) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 100067101294636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972619) (lf 137998104789004) (lf 14966972619) (lf 14966972619)) (node (lf 17114800375) (lf 107756703186952) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731785) (lf 737291) (lf 972867685371379744) (lf 2214731785)) (node (lf 20669825044) (lf 8265096208204882935862) (lf 20669825044) (lf 20669825044)) (node (lf 1117015867454554312) (lf 1130511268944838682) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244301) (lf 999907975236206600) (lf 3244301) (lf 3244301))) (node (node (lf 6107160603) (lf 9150359765465805717532) (lf 7674737337554715590692) (lf 6107160603)) (node (lf 1144019871287591070) (lf 13422510152) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859683) (lf 1130507971483648042) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 828755799320117260) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 1144008871808172072) (lf 999907981276201030) (lf 11208532131)) (node (lf 1035941177416278150) (lf 1026943867054456922) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742821) (lf 1103512765085892696) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 7969732111551181389844) (lf 3391859) (lf 3391859)))) (node (node (node (lf 221195) (lf 1026915282100977708) (lf 7674728322658879438870) (lf 221195)) (node (lf 8707709976289488486540) (lf 9150485875051465343020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 1130534357749841932) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2089211) (lf 972867685371379720) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 17046683659) (lf 118759604551712) (lf 10134659219)) (node (lf 135802102669479) (lf 9371954895824997842998) (lf 135802102669479) (lf 135802102669479)) (node (lf 761947) (lf 134703730999328) (lf 761947) (lf 761947)) (node (lf 3162395) (lf 6493920523659648335884) (lf 3162395) (lf 3162395))) (node (node (lf 51129505521677) (lf 9371810766343270563868) (lf 7453340380972290916390) (lf 51129505521677)) (node (lf 106115490054320) (lf 9150620998433449492552) (lf 106115490054320) (lf 106115490054320)) (node (lf 1603340847750348836) (lf 1103496269726875696) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3457353) (lf 7969876222341210996748) (lf 3457353) (lf 3457353))) (node (node (lf 88255274378863047984037892) (lf 1035933474257109032) (lf 8191264200311683235902) (lf 88255274378863047984037892)) (node (lf 119310502125765) (lf 9150621011627589025888) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584176538449985582) (lf 972854491231649800) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3473789) (lf 891813891221798932) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 954848888546885643) (lf 8781623037976501747732) (lf 1204357)) (node (lf 1035927981531652230) (lf 15033172008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436432453) (lf 137999715434504) (lf 5436432453) (lf 5436432453)) (node (lf 974931) (lf 738672804676943880) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 12885426187) (lf 909811792090497050) (lf 253963)) (node (lf 16040452267) (lf 8412724198492798189612) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237781) (lf 1130488178931875862) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884563509310) (lf 882802288551657480) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 116558232961156) (lf 1117018059967332363) (lf 828753601907441700) (lf 116558232961156)) (node (lf 136352328261814) (lf 125357211287616) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357382577569822) (lf 1103496268921569316) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326247) (lf 828747003226963980) (lf 3326247) (lf 3326247))) (node (node (lf 2214846487) (lf 10469851164) (lf 8191264189316566958122) (lf 2214846487)) (node (lf 1613893) (lf 8486529211176512684116) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 138004682702958) (lf 16577781959) (lf 16577781959)) (node (lf 3539291) (lf 6493947549655459119124) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 94560953106443) (lf 999881586956828694) (lf 2483101701)) (node (lf 783720904639398026) (lf 1144037459110920232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 138002265882632) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 855768595756695560) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 1144024265575612488) (lf 999900282681540634) (lf 1302663)) (node (lf 11879702701) (lf 864791190053584950) (lf 11879702701) (lf 11879702701)) (node (lf 6510288969) (lf 1130517865746268182) (lf 6510288969) (lf 6510288969)) (node (lf 3318163) (lf 909831583300042760) (lf 3318163) (lf 3318163))) (node (node (lf 2214780937) (lf 1026906483658653724) (lf 855785095276511268) (lf 2214780937)) (node (lf 8523341871) (lf 9371972915721065496640) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600452128) (lf 1130512369261789222) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424565) (lf 6125057699778824273932) (lf 3424565) (lf 3424565))) (node (node (lf 2214846493) (lf 9372062967922403770396) (lf 891817192172601406) (lf 2214846493)) (node (lf 1026937276696404100) (lf 136354475212896) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61030211084363) (lf 1103500669249847366) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424615) (lf 891794094777696276) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 864785690750451723) (lf 7969786155846221561878) (lf 73735)) (node (lf 103915460059301) (lf 7822284272944942678060) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 1103475376589717516) (lf 16040845519) (lf 16040845519)) (node (lf 17114783927) (lf 118753161641992) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436088337) (lf 15033524320) (lf 972868784883023904) (lf 5436088337)) (node (lf 65425170161687) (lf 12214550582) (lf 65425170161687) (lf 65425170161687)) (node (lf 51133398212635) (lf 1130517866014703642) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 999910174259494920) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 819740900128636956) (lf 7453250308979743342630) (lf 711654513434574986)) (node (lf 35738356162593) (lf 13422641224) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 1130514568553513002) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 7969759128750899150860) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 12214255656) (lf 1071967774337515594) (lf 11476983971)) (node (lf 48933166964805) (lf 1035953265466703962) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 675616911396012040) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 7453232284685629177876) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1269899) (lf 1116987274916986924) (lf 7969885235038023893014) (lf 1269899)) (node (lf 3288719403) (lf 8412670155297269645356) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 134700106776596) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 101166210138120) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 125353386082394) (lf 972881979022753824) (lf 10403111059)) (node (lf 100617327796375) (lf 1116992771199942710) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 138003205521440) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 7305577262904345001996) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875768844) (lf 8486403079600620503068) (lf 7674737338654227218470) (lf 10478164982626875768844)) (node (lf 5570601027) (lf 123159530176596) (lf 5570601027) (lf 5570601027)) (node (lf 15906676933) (lf 1130525564072607792) (lf 15906676933) (lf 15906676933)) (node (lf 3457357) (lf 5682272796012252938260) (lf 3457357) (lf 3457357))) (node (node (lf 125355869642914) (lf 954873077803057192) (lf 7674737355146901635140) (lf 125355869642914)) (node (lf 14564270279) (lf 9372063005305799114848) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 81366008102920) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 7453340371076686266388) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 85767946993675) (lf 7453178242589612261398) (lf 1335431)) (node (lf 26940786663433) (lf 16643981352) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315480645) (lf 138000118136840) (lf 7315480645) (lf 7315480645)) (node (lf 2056437) (lf 855766396733407240) (lf 2056437) (lf 2056437))) (node (node (lf 385055) (lf 105562445267008) (lf 7453223280784909303834) (lf 385055)) (node (lf 8781505959783715651750) (lf 9371954890327439704108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406036) (lf 1103473178237517846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773386943) (lf 972874282441244680) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3691175955) (lf 136347495776263) (lf 828755800930730020) (lf 3691175955)) (node (lf 21072691226) (lf 139650862661696) (lf 21072691226) (lf 21072691226)) (node (lf 123160269275294) (lf 1130525563267301412) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 7453178237092054122508) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 1026906483659063324) (lf 882806693846089776) (lf 4228112411)) (node (lf 55531042054213) (lf 1117009263874359380) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 1130514569895690302) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 7305604288900155785236) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630618117) (lf 1105960) (lf 7453223278585886048278) (lf 4630618117)) (node (lf 1417261) (lf 1144039658134208552) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 138003205521416) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 936833390257324040) (lf 2007253) (lf 2007253))) (node (node (lf 1695903) (lf 116554273030155) (lf 7674755346455666966554) (lf 1695903)) (node (lf 11879686289) (lf 9150449851752004452406) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930389) (lf 1130534358420930582) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 909834881834975240) (lf 3547567) (lf 3547567))) (node (node (lf 5972959253) (lf 6715389547731715719196) (lf 936849888569327652) (lf 5972959253)) (node (lf 140200686117047) (lf 1116998268758081600) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025212113) (lf 1103500667102363686) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359031) (lf 7305649320498383061004) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 954857684640038952) (lf 891820490707484740) (lf 53330676293661)) (node (lf 12027628456416746422278) (lf 136354743648356) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076604459) (lf 1103500669518282826) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 999880487445200916) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 11543830572) (lf 909828289865531414) (lf 1237127)) (node (lf 97318390243469) (lf 8412580083304722071596) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 134702523580428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161176) (lf 765702099425329160) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027202705) (lf 15435874315) (lf 101166881308704) (lf 14027202705)) (node (lf 1396180759362191382) (lf 12214681654) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12765570287955625001034) (lf 137999715434528) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 999917870841004040) (lf 3326223) (lf 3326223))) (node (node (lf 86871821664394) (lf 9150404801462079504412) (lf 855785095410728998) (lf 86871821664394)) (node (lf 106115691421881) (lf 1035937872303833160) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 1130534359763107882) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 882806691430170636) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 1035927976698888232) (lf 999917876880851032) (lf 15235113123)) (node (lf 48933166964745) (lf 1117019159478976602) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 747674506507681800) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 6494019607249497178132) (lf 3506553) (lf 3506553)))) (node (node (node (lf 3020136461) (lf 900819990092513334) (lf 8191264178321450680342) (lf 3020136461)) (node (lf 3154468903) (lf 123156845821996) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 1130496974890811412) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007229) (lf 909818389160312840) (lf 2007229) (lf 2007229))) (node (node (lf 14161240211) (lf 9329000538) (lf 999906875724562464) (lf 14161240211)) (node (lf 135801968320663) (lf 109964048269376) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 8191020978444014092300) (lf 3244321) (lf 3244321))) (node (node (lf 103914386186381) (lf 116558702215196) (lf 828759099868315690) (lf 103914386186381)) (node (lf 5570650179) (lf 136353669906516) (lf 5570650179) (lf 5570650179)) (node (lf 9003074083391570215076) (lf 138001461477438) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 6272568606372032331796) (lf 3342673) (lf 3342673))) (node (node (lf 125355869642884) (lf 1026930672914726952) (lf 8191327254005001420868) (lf 125355869642884)) (node (lf 972891882211819716) (lf 1144050653250650218) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140203773452463) (lf 792714901499052040) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539327) (lf 7453367392674450538516) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286731) (lf 774704907143184412) (lf 7969885233938512265236) (lf 286731)) (node (lf 88859811120685952419553286) (lf 1008922871206674472) (lf 8191291226307494019142) (lf 88859811120685952419553286)) (node (lf 7181393995) (lf 134700240912392) (lf 7181393995) (lf 7181393995)) (node (lf 16040730801) (lf 909808493555515400) (lf 16040730801) (lf 16040730801))) (node (node (lf 702640716170477700) (lf 1008906381418037302) (lf 738675003700281370) (lf 702640716170477700)) (node (lf 7449600047) (lf 139649520484396) (lf 7449600047) (lf 7449600047)) (node (lf 12544200349672429617172) (lf 1103489670777962516) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2089087) (lf 101166478606344) (lf 2089087) (lf 2089087))) (node (node (lf 696341) (lf 1026943869403299936) (lf 936859778536783904) (lf 696341)) (node (lf 9076653869361651826838) (lf 116561118134336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034767) (lf 134702523777060) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 6493929530858903093260) (lf 3227941) (lf 3227941))) (node (node (lf 990878240020267148) (lf 954848890023739420) (lf 909828291207708714) (lf 990878240020267148)) (node (lf 15235326147) (lf 116555346821204) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 138002266783818) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 7453160227091591118868) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 1116978477548142599) (lf 101165136347158) (lf 1335443)) (node (lf 1400875) (lf 7114276904) (lf 1400875) (lf 1400875)) (node (lf 7315431437) (lf 134702925594632) (lf 7315431437) (lf 7315431437)) (node (lf 2023635) (lf 972859988789870600) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 109960491647048) (lf 7453250302382673575962) (lf 1187975)) (node (lf 35737416572945) (lf 9150620983040286703660) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332287332425) (lf 138001058545686) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 111063023042568) (lf 3162371) (lf 3162371))) (node (node (lf 86871553228934) (lf 819740897712603164) (lf 7969759141945038684196) (lf 86871553228934)) (node (lf 12684992669) (lf 1116998268757950528) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 134702523793446) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 765688905285763084) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 7453340386469849055280) (lf 10671579287)) (node (lf 117111478853765) (lf 15435874394) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892553) (lf 1103490773510832196) (lf 1892553) (lf 1892553)) (node (lf 3514795) (lf 738671705165398036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 125351036780555) (lf 7969741119849947774998) (lf 11074117765)) (node (lf 59926672416805) (lf 139646433312808) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966989007) (lf 1130484879725854732) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 96760244731912) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 1117009264881107028) (lf 792723697592205344) (lf 2214731789)) (node (lf 100067571941522) (lf 9150485880549023481910) (lf 100067571941522) (lf 100067571941522)) (node (lf 136354476007636) (lf 1130500273828397082) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326217) (lf 909835981346619400) (lf 3326217) (lf 3326217))) (node (node (lf 1946378259) (lf 8264916049926136627228) (lf 7969849213937586257956) (lf 1946378259)) (node (lf 864796144030826654) (lf 954873079279550536) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095056) (lf 1103478677137915946) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440955) (lf 828753600296828940) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 1035922479140667432) (lf 909835988728627270) (lf 2617548835)) (node (lf 927851487757353094) (lf 16643981418) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355929156955920744490) (lf 1103512764549021776) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3342703) (lf 7305649324896429572116) (lf 3342703) (lf 3342703)))) (node (node (node (lf 79791760605864921497911300) (lf 94567328858156) (lf 7969849206241004863510) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 109962706092076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 1103496267310956556) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130745) (lf 891802890870751240) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570207763) (lf 16643981323) (lf 108863999754272) (lf 5570207763)) (node (lf 105015777091735) (lf 8412724203990356328502) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 16845832224) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 6051198665889813790732) (lf 3408153) (lf 3408153))) (node (node (lf 15944730714125) (lf 8412580074508629049372) (lf 972878685722574886) (lf 15944730714125)) (node (lf 106115624304824) (lf 9371954905720602493000) (lf 106115624304824) (lf 106115624304824)) (node (lf 1603340847750594596) (lf 1103489672657010736) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3260743) (lf 7453340366678639755276) (lf 3260743) (lf 3260743))) (node (node (lf 55528357437477) (lf 105559156588584) (lf 7969885257028256448574) (lf 55528357437477)) (node (lf 12101460473106039095304) (lf 1026943867457142880) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826438324271) (lf 891789696731021320) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391869) (lf 7969786154746709934100) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696709787676) (lf 8191264177221939052564) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1117009263874179112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13826089098) (lf 16441933832) (lf 13826089098) (lf 13826089098)) (node (lf 1712305) (lf 1071938082556772360) (lf 1712305) (lf 1712305))) (node (node (lf 139275) (lf 900825487650652224) (lf 855768595756744730) (lf 139275)) (node (lf 16040468655) (lf 94565114265644) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785941) (lf 1103500665894404116) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826438225983) (lf 972870983906312200) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85771907383428) (lf 1117015861950873696) (lf 972891874627551264) (lf 85771907383428)) (node (lf 136352328261814) (lf 9371900858127027437632) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451359) (lf 1103490771363348516) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227943) (lf 6125012663782550487052) (lf 3227943) (lf 3227943))) (node (node (lf 990895282651824268) (lf 123155772080156) (lf 7453376411968333201450) (lf 990895282651824268)) (node (lf 14161633475) (lf 1008922871877861460) (lf 14161633475) (lf 14161633475)) (node (lf 15504007335) (lf 138003206307928) (lf 15504007335) (lf 15504007335)) (node (lf 3440987) (lf 6051225691885624573972) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 1144000076588236828) (lf 909809593067241494) (lf 1089541)) (node (lf 7181033515) (lf 1035951066443415592) (lf 7181033515) (lf 7181033515)) (node (lf 5436465227) (lf 134703462531080) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 747682203089190920) (lf 2056371) (lf 2056371))) (node (node (lf 1302667) (lf 109960223342664) (lf 909828290133966874) (lf 1302667)) (node (lf 11215908654132681310224) (lf 9372062976718496792620) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5973385289) (lf 1130512368188047382) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 130854232637448) (lf 3227907) (lf 3227907))) (node (node (lf 2214780949) (lf 10469310492) (lf 7453277329477995986980) (lf 2214780949)) (node (lf 8523358271) (lf 9150593972437638709312) (lf 8523358271) (lf 8523358271)) (node (lf 53332287299617) (lf 1103489671985922086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 891789696731185164) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 9371972895929856196636) (lf 7969885249331675054128) (lf 14966579351)) (node (lf 1026930679425286276) (lf 125359358771296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16711983305) (lf 1130514570432561222) (lf 16711983305) (lf 16711983305)) (node (lf 3457381) (lf 101165002129428) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 136348502523944) (lf 7969759134248457289750) (lf 13221798021)) (node (lf 97318390292645) (lf 8264961094718503436332) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1103472078054785036) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 108856349032456) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473609) (lf 1138778) (lf 792724797103849504) (lf 3288473609)) (node (lf 20669825044) (lf 8412670160794827784246) (lf 20669825044) (lf 20669825044)) (node (lf 52233044189259) (lf 1130512368456482842) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260685) (lf 1071965570347876360) (lf 3260685) (lf 3260685))) (node (node (lf 6107127827) (lf 7379517370382741323804) (lf 7969885242734605287460) (lf 6107127827)) (node (lf 9371810785588483047582) (lf 123158724870216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040483) (lf 1130511270018580522) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7010528436916257636364) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 864791188308672552) (lf 936859785516154954) (lf 11476967587)) (node (lf 1035941177349128326) (lf 123152416637018) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893035) (lf 1130534362850115672) (lf 893035) (lf 893035)) (node (lf 3424627) (lf 8781388850795878055956) (lf 3424627) (lf 3424627)))) (node (node (node (lf 352267) (lf 1026915279751708683) (lf 7969876227838769135638) (lf 352267)) (node (lf 8707709974640019669132) (lf 9371846803936382615596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1103464382010146836) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 1071946878649925640) (lf 893021) (lf 893021))) (node (node (lf 10403094675) (lf 17046790270) (lf 122058139484192) (lf 10403094675)) (node (lf 135802102669463) (lf 8486529194683838267446) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 138002265882656) (lf 6241869853) (lf 6241869853)) (node (lf 3195163) (lf 828743704692031500) (lf 3195163) (lf 3195163))) (node (node (lf 10478164982626875818004) (lf 109961632350236) (lf 7305793449980110340134) (lf 10478164982626875818004)) (node (lf 1597507) (lf 1117002666804592712) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 1130517867491098672) (lf 15369789637) (lf 15369789637)) (node (lf 3490121) (lf 7453376395475658784780) (lf 3490121) (lf 3490121))) (node (node (lf 125905692565667) (lf 105560230330408) (lf 7969930293024530235454) (lf 125905692565667)) (node (lf 13490512069) (lf 9371981940512506298464) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538181550126) (lf 1071933684510195720) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506557) (lf 909828289731313684) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 954848892238331932) (lf 693636808134836246) (lf 1335429)) (node (lf 8486322024707295297670) (lf 15301640232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787979) (lf 134701314785288) (lf 6241787979) (lf 6241787979)) (node (lf 811091) (lf 747680004065902600) (lf 811091) (lf 811091))) (node (node (lf 385035) (lf 105559156588555) (lf 972862187813208090) (lf 385035)) (node (lf 12819226791) (lf 8486511174787770613804) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 137998775877654) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884026638398) (lf 891809487940616200) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 954848892909928580) (lf 1117019160485757030) (lf 7305658340891777351716) (lf 954848892909928580)) (node (lf 16644571321) (lf 126456722931776) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862863) (lf 1130517866685792292) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408169) (lf 7010456379322219577356) (lf 3408169) (lf 3408169))) (node (node (lf 4228128799) (lf 136349911810076) (lf 8191327239711350259754) (lf 4228128799)) (node (lf 5704851525) (lf 1026937270387376212) (lf 5704851525) (lf 5704851525)) (node (lf 15503777959) (lf 1130511271360757822) (lf 15503777959) (lf 15503777959)) (node (lf 3162463) (lf 828747003763834900) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630585349) (lf 94567328481320) (lf 6272631657866327261206) (lf 4630585349)) (node (lf 95669055742090) (lf 1035953265466703912) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 134704133701640) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 882790193923571720) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433735) (lf 14228185172) (lf 7453340374375221149722) (lf 1433735)) (node (lf 12953460911) (lf 8412580088802280210486) (lf 12953460911) (lf 12953460911)) (node (lf 8120967257) (lf 1103500666028621846) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 936853181466918920) (lf 3350935) (lf 3350935))) (node (node (lf 5972959255) (lf 85769020833820) (lf 882806693040783396) (lf 5972959255)) (node (lf 96114251527134608588390430) (lf 1035933474525855808) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12986944728738332016672) (lf 1130514568285077542) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3473717) (lf 6272631652368769122316) (lf 3473717) (lf 3473717))) (node (node (lf 4362346527) (lf 819749693805658152) (lf 909831590682116158) (lf 4362346527)) (node (lf 1630279) (lf 139653010145376) (lf 1630279) (lf 1630279)) (node (lf 61030211084331) (lf 1130525565549002822) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 909808493555613716) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 855785094336987158) (lf 188423)) (node (lf 95119232770189) (lf 105564659515436) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 1130496974353940492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 122052099178504) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 15301640203) (lf 101166478606368) (lf 5436219409)) (node (lf 65424633159703) (lf 123157516910646) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 1130525562596212762) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 1071967769371164680) (lf 3244303) (lf 3244303))) (node (node (lf 711654513434574986) (lf 8264961085922410414108) (lf 828759099599880230) (lf 711654513434574986)) (node (lf 175926223028272) (lf 136352864600136) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 1130517867088445482) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 828759097855049740) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 100061598367784) (lf 972891881070067792) (lf 12013854883)) (node (lf 40136939708425) (lf 125351439925338) (lf 40136939708425) (lf 40136939708425)) (node (lf 892973) (lf 693631310173929480) (lf 892973) (lf 892973)) (node (lf 3424633) (lf 7674593213570546450452) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1400971) (lf 1144008871808172043) (lf 8191246163922941165590) (lf 1400971)) (node (lf 3288719399) (lf 954857686116761644) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 137998641659924) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 855775192826560520) (lf 2056381) (lf 2056381))) (node (node (lf 12013723795) (lf 125351037190155) (lf 891820483057057824) (lf 12013723795)) (node (lf 105015642742935) (lf 1144014369366818870) (lf 105015642742935) (lf 105015642742935)) (node (lf 761941) (lf 138003608223776) (lf 761941) (lf 761941)) (node (lf 3522845) (lf 7453151215494289850380) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 900805694495195164) (lf 7969885243834116915238) (lf 86322065875085)) (node (lf 5033746499) (lf 125358553464916) (lf 5033746499) (lf 5033746499)) (node (lf 15906676901) (lf 1103512762401538096) (lf 15906676901) (lf 15906676901)) (node (lf 3490125) (lf 675621310113693716) (lf 3490125) (lf 3490125))) (node (node (lf 1026915284114751620) (lf 13422362664) (lf 7969885260326791331908) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 1117018059967381604) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718415) (lf 738671705165299720) (lf 17114718415) (lf 17114718415)) (node (lf 3408255) (lf 7969849205141493235732) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597575) (lf 85771235835932) (lf 7969687076654419230742) (lf 1597575)) (node (lf 26940786647049) (lf 17046683688) (lf 26940786647049) (lf 26940786647049)) (node (lf 5033730061) (lf 134701985955848) (lf 5033730061) (lf 5033730061)) (node (lf 2007267) (lf 882787994900283400) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 1116998268757737483) (lf 7969732114849716273178) (lf 647199)) (node (lf 1450033) (lf 8486529189186280128556) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1130494776001740822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555360443678942) (lf 1071953475719790600) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3691241495) (lf 136347495776267) (lf 7010528450110397169700) (lf 3691241495)) (node (lf 172627486654490) (lf 1008911876090445888) (lf 172627486654490) (lf 172627486654490)) (node (lf 139653010940062) (lf 1130534359360454692) (lf 139653010940062) (lf 139653010940062)) (node (lf 3309867) (lf 7969687071156861091852) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 85769021243420) (lf 891813893100847152) (lf 6375596059)) (node (lf 6778691653) (lf 1144030862041235540) (lf 6778691653) (lf 6778691653)) (node (lf 9076870067985174806694) (lf 1130517868430622782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 7453178241490100633620) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 327691) (lf 7969732112650693017622) (lf 2483200005)) (node (lf 26941055131685) (lf 126450951569448) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 134705073340424) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 972862187813158920) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 116557561413716) (lf 7969903251635556663322) (lf 1695919)) (node (lf 12953460881) (lf 9371810780636921724982) (lf 12953460881) (lf 12953460881)) (node (lf 136903762026697) (lf 137999044313114) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 936856480001851400) (lf 3383707) (lf 3383707))) (node (node (lf 5972860937) (lf 7379472334386467536924) (lf 972878685588357156) (lf 5972860937)) (node (lf 140200686117039) (lf 1144019866924957760) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025179345) (lf 1130522264866586662) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 7453223273088327909388) (lf 3424567) (lf 3424567))) (node (node (lf 4362346513) (lf 11543085096) (lf 909834889216999492) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 139653278580836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830516477995) (lf 1130525565817438282) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506539) (lf 6125057704176870785044) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 11543085067) (lf 936849887629803542) (lf 1368199)) (node (lf 103915728511117) (lf 8486367059599694495788) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 1130507969470382092) (lf 123709085573321) (lf 123709085573321)) (node (lf 25233924214) (lf 792723697592205320) (lf 25233924214) (lf 25233924214))) (node (node (lf 114361021636748) (lf 15436177510) (lf 909823886718533664) (lf 114361021636748)) (node (lf 105015777091763) (lf 136351656640566) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287955625000986) (lf 137999849668640) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 1071975465952673800) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 7379562406379015110684) (lf 882806693175001126) (lf 1286173)) (node (lf 106115691421873) (lf 109958277054536) (lf 106115691421873) (lf 106115691421873)) (node (lf 1035953273856082082) (lf 134702523875376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 891813890684928012) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 1116992771199516712) (lf 1071975470918910040) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1144040757645852762) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 765688905285599240) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 7453250299084138692628) (lf 3539321) (lf 3539321)))) (node (node (node (lf 80999653353768227677749252) (lf 954863185889493046) (lf 8781559988681230073878) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 125355869110316) (lf 4228243499) (lf 4228243499)) (node (lf 12544200349672429731908) (lf 1130500273425743892) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1941725) (lf 936839987327189000) (lf 1941725) (lf 1941725))) (node (node (lf 7748434236364146507923) (lf 136348770959450) (lf 909835981346619424) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8265042170506912530496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 1103475378200330276) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 8781316788803793485836) (lf 3277089) (lf 3277089))) (node (node (lf 121506572230797) (lf 954848888949997596) (lf 7453277332776530870314) (lf 121506572230797)) (node (lf 6644392003) (lf 139652204838996) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 134703329247300) (lf 1892455) (lf 1892455)) (node (lf 3277139) (lf 6493929535256949604372) (lf 3277139) (lf 3277139))) (node (node (lf 1368103) (lf 109958276907048) (lf 8781623064364780814404) (lf 1368103)) (node (lf 1663051) (lf 134699569741832) (lf 1663051) (lf 1663051)) (node (lf 1144045712428351662) (lf 101165002031112) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 85770966892555) (lf 7674728321559367811092) (lf 85770966892555) (lf 85770966892555)))))))
set_option maxRecDepth 524288 in
private def p39573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fc6d747698ed61ade05186b70db91ad638587130d521ad4360876926394d3e358934d8dae028a9a5c0a30da61b5c35486b10d821d9498ed31d00cd4d263e88764a68f095c11b534580b2016c69a5343838a08ea9a0c1cb04094cfe039840ea67b19dc336862f0c460c141b68348a67719b42925339a5360a4c013823aa66f016410192c5038a352499ac29304754cce21d843f266335ac9298d68a65f16f41bb84d908154c9e9298db6a603038407492d719890246969809126024c9a994cccf24a6334a992d325086a30e2988c42d26454c3e03f82a90d964c2e3f1872aa6034ba4963829700be19dc33a866d05ca0d241a8820f06a602bc05e8191036206a401581c5039a062c209930b2602338c6638c5b1a0a35246ba8d6b02c613641218944a603015c98a9301261e08fc1208c50a603015c689931126014c5633b86750316315c6808cc519c235546ad824502c613644a2530b835a02bc963930b1941024614b805f0122073498a9327a64e06b4994532d8dbe4cae3e886d6a653329c612813519cd4c9e14b86770cda4a9a992c27b26264c8e05186db055a1cbe35a872ea6434c7c66b81a319294c7e0cd819f19754c7600283bea63301b40378cc4a627035c0678c38a61b073402381f281230a5c33b866d01220d341a882e506d94c1e662819b19410246983829700be06b49898091041e0b9498653139936337409a8c14812306b40488ce3194604d46104091a5a60a5c03992ff260e4c4c0e481a9035a06c40c880bd0cee19cc134805f047e4c5498c80730122034c987931b881e33ba98cc28100de4c6439486a90da6329c6c880570882028a98cc28105554c5e14b805f262b0b941075313852e017c10782e51a954c4610f823f186a4c3e140806f087616f454782310e361ab436a80a301a632fc26c8cf6a61b358410f8c24a617009c96b802b017a06c40d684131946326c64a8cb3197608fc2de84d9151d4c1e33b8673052e01cc97f8269260d4c2633b866d01524a9a983c01700e619cc982c61101b60222981c66d139227342f089c6a6030a040378d6b1a2633bc6df823f01a6110496052ff83aa08ea97ec1e9175d4bee336836105ca0d2297cc2d106a64bba97bd24b05514bd613b80590cda028c96086d706a61ac41a4870f05a2080a979c35305a20d22978c073010d4bbe154924b04054bb63f0870aa5d71f8c37752e98cee19cc973c26d04e201dc14992e2a5cb09c4971c1cf04754b862268524a5bf1f843b052dd8fc61b52969d2d31b294af605192bd0df14b6603a8158a56b18bc311805d00be0c1495a52d3a5a602dc96c52db81520b02969d2d325b333e462192db035a4b6296dc66d06a20b9c96cc13519794b5e0d4929aa5a702ec9698cf9188604ec09a8c93197a4b560768124a5a70b9c65e8cf9026a310a968c7c30e214b1e03b92c6a47701e491d52cf8d6a1c4a966c7f70f731fa43dc52cb85ce0492964c71301461ad436d52c7852608da0fac1f5002e07f2961c0752585026e04e809b258b072c10152c381ea0572960c2a9257f028c39492bd8fc21b4a95dc04501094ae621e8439256f36e49298dc0a56b19b405a80b706a14ace33692b1815202ac1a852af80be0a5c956c1cd041d4aae24b8114a553017c14b81cd04214a9e1b6834ca54b19043499217a42e1972951c06107020f2a950c019005607ca94fc647253b1a4c35fc7f30d7e1f963f28670a53701d40ae521988a214921a5c64124310d261a580bb06914a66336829b0bfe4a5e05e834c8e8317c435046bd8d7a1d0294ac31d0e861afc3e9865ea4eb49d43a1529383ae076431b529189021e1c33086bb8d761f72947c14b02dd4a363208694a4d749ac3a1528b85964a263ea87338fd21cca93dc7d50cc11ae63eb86b90eae0d5a29ac6710a6a49ec3f352878ca218e4185866aa50b074401652838c921a52940c1c106b149fe3a9873d8fea1cf293ec5310f0249ee3f487a0a4f306f41ac47358e6a0d6435c8756a4ef1fcc93ac7f50e6149ce16581d38ce2074c39a527184020b623e7c7cf0c311e0e3ec8782a4df19b432686a08dd71aec375526d8f261e9c3a4478b8fea1e2a935c7f50fa51bce37992698fb21cd2933c2bf056e0302932c6010d09498e01380290abd49861928684a4bf0a4411a525d8a621f5c3ec87a2a4b7192419882d8a4b3005401483aca4af01341da4233839e0954119525581e2043a929c07908960e24209525181da043a927c10f004e07e2926c2ab24971c2c3f08728a49302a4056851ca48f0c8c342524580c20f1a921c3c90b2b16342ca8636a48319c43d681d38fb21faa0e8c1d103a618da91fc06108960f1a91ec079188248ee2268412a473193428d523788aa030291ac0f308f11e5e3f08796a46718e4326866aa4631f843bc522f986a1364620440d80f20e0c206451f888a01841f583810791146e28f80bd0a351036221840ca45b19c41ab87e70fd21d52915c645096e1982914c3270d09489e27684070b9e1374338878b244b1fd43f25223852a08da910c65f0ace487e3ea87ab8fd21eaa90ec4ed0bae092c33887250f921fb290dc6350c4e069c0d4830288cf13b420384e288bf117c23380c0a433197c34992178fa648563fa87f282af03f40ab52138c8a1982908c47508ee00b2907c32d063548360ea8291042d) (ReplayFast.packedGroup 6 0xcac33682a125a609ec04a89cd1382272441a8831272a17944e58641252a05349ba92bea67b33142de8cd2812b0a7c1508091012a34a410e8c24a54f48bc60642a1854219b414d80950cee0a7c953450f829a143c66b42a185360254963829f0cee19b405e8191035206b40d885ff26320db499e859d06920b4452b8d831b2226fc21e82a1054e329c66480e926594c0622480c0a57709d413b8d20a49b015c6ad9301034604820a9c377001d025614f809500d20a6c97b92bb012a0a7c0348153249a0a6c97b936d258e4c64336834906a20d4c05e81b10bfe164c64f8d21271a350c02b827526464d5e21e843926fd4bde33681ad05ce0d42926c29f00d20a6c33681a925ae0d44013801505ca30640f9821f19f9054e14f809500d20a6c3368153249a06a41a892c325770b949c4524d938219dc33a8189124a052c3368cc3181a32fc172813506a206b464a450d81de4b5a0a9c29f012a01a49ba8101106220d44e0866d139a177c19582cb0e761cc43ae87f50ffa1d0c18d831d04ea053495f850d0d2d026e05480af2575025604d8095258e4dd40a9801525ae4c6496592f7249a08749c98c111812012c0fec12f1809054e0a981fd259701740d692ca83fb4b1c0a992d72632025414d9375013609dc02c92f7249a08749c98c11181204dc61e866903fa0c5c1a985a1262b19b4988d3110bfd4bde60e92f5a70a3382926c29b04ee016433681cb25ea10b42ff857f249a4d020a9c09505364dd404d827703fe0164963866d004e008401493a9015202f40d885ff082615fc0a981a9010a4c640f99393262a27044e492bf08124d5a0a9c021005202f4209802704ee07fc02c8153263207cc9c989c113924afc20492f6a75300a40108027012a0a6c9ba809b04ee07fc02c92c70cda0d341a981f3272627044e48835258210b420485ff082615fc97bd3571aa9026e04a829b04ee4b1c336819101264e8c1a8834d05a20b9c1a9936d2536009c00a81f327264bdc04d532588264c0e2218610a47b33bc0ca8cb2812b1ab404a819104ee0164963866d26062a3c4e48aad043a4e4c0a6850f183a30340e5929b0462009c00a802901c203bc38e81f7247a30143e88579186a1abc61683730082003a981c6ad03224b4c13b81ff00b24b1c3158623274616f4981936d2536009c00a81f327264c929b6d36d192a064c64b5303a5a64b1c35693a30b7a064433682e725860d4405f9303033e064c2928cf6a60707fc3158623181a334c10e92530b3e4c0a9d1c19119c2064c0ca8cc525863282992d3030afe4c162cf925326ad1ab614f86aca5e708c405192dd0e351ac60d885248d5b4e8c969806927224ea4356843b087e208a356d2d300d24e449d193a901a6016413d93ab183a01bc05186a90daa1b5c35686b10e361c3c9799325048230040399304a64b0164969827b00de028c36b86b10e1e1b54356871b039619b411885bd1046161c10482d126460d4c1a45305a72619cc0239304a5e7072c037805904f619b411e92e9046216f461a8823267e161c99292f304114eae03b8293046e08ec11e92e904ae009c0e2939325ae4bd40368c0ca753034c10e93a900ee0a4c11b823b25d20074013802b25ae4eac9d2806d276304d464a53ab885a10d421d8441082636ec6df80db036203029d4d3ab275210b421d9377275f04d465953ad9aaa494c6a853ab80de4e129d4c21d01a61aa49c2c13519411aa602c827b01461b5c358870f0da61aa43949384a74701a402c92d304f60244315862326ea304410e93a319de494c2cf8ceb087e161c4258a3f274a33849d3c22d257d4e8e02c827b00e210ec05186d30dae1aa435887290e1e4e8c67093a580ee0a4c11b823b047a071497a53a380b209ec9c2c66d270a4b129d0c1cb0b0e08229cfc059258a081c2c38d50a73b4cac962539b8fa21c3a9cccca118fa04c460e5397819e032460053958b4a4c0a9c9c219043a30529c8c1ad271f0b9c99c538b8fa21b0a99cc05d0255208e61a9253186101a6969827b012219b49c68069271601740d682e706920d441a980b1017e0a4c69081252586330c66f8193270219dc33a866d005203b42098c7b031234dc0b085bd1046267c05184d90da6350c35485210df2149c0e1406980d201b40378cc31a4206a499c538d819e30629c5c0912713327c66f813518314e1e2de8d36a70b0b441a4938386a60aba9c0c43b087e4dfe69b92531a694cb602b80a3265a04829bec2c924ea0c729bdc7f50e854c4e06780c926264cfc6005379817a0d429bbc079081d4dd606980cf18214dce1649371a512197a9b7c07301114db60ca819b197d4c2e38d930b05554dae69b85871b5d1b2e3f186caa57f4afc155536985a24b129b3ccc319a6161c9298ccea44b186433892250f951afe35f8694a6cb36cc9ac8dc4a6c7011c042536180e24d8402c81ad26b2356c336819f26c6028c96086d706a61ac41a4870f05a2081a9b1c1ad26b2356c26c819f00e201649af80a326c3033c60e535f847a01c402c866d0daa1b5c35686b10dde1c3c103820505a20024959835102a202c40af807d0116315a9aec70d26b71f8c38d532ba6561c3a9acc45126754d5e69b8c352682033c92653558da61f843645353809202229a8c0310d6a019c10286c1001a1aa43b083bea67f110c99f531d8876)) (q (ReplayFast.packedGroup 6 0x16f42078cb295db02f405d866d10f7164c2ff4405828a018c0d581a92586064405d80af00aa50c45768c97195232ec0668283286a21eca1c943b0146312436986d50dae00c43f087e30fa21b24355870f2636086c64d93fb1942072c202815b02be08b403f531b817602bc96282032686328243dd2c303522bb46548283192e0334a18862f0c4607fc18480550cee0da4651821d06aa21eca224aed95da4c6ca19c0cd26ea338a98dcaed2636087409a8ce2a63750c40d592c3032202f4057805528660a0c9ec813518ee33dc4188c4d00d6515498d8712a8ab02ec05792c50406514e9a18ce095db06ac5769451826a33daa24c44125712bb6576943328624b0c0d4862f0c4607fc184866d289204d4a2889e0a6574cac1035451a8624b0c0d4862f0c4607fc18481ab0cea1a3c2848cf90c0e151c56b544995da50c496181a90c5e188c0ff830913ad2bb60a280630352086ca248aed026a4fdaa27c66d065e2b92576c21b287e051403180bd035650c496181a90c5e188c0ff830915da072c03780af0b7a513c2078dbea89f0a0ca18819100aa110405186d70fa21c3c1048587026a345e677925319d52bb633a866d2896513c33a866d1a3a18143078d1f15da345aa27d3fb1ab618143078d5d1aae2bb62a3868f0a5a2bb2a26c7c30e99512e67093fb19b950fe06680d10c1e33c2a18d431287d51266859447a7f6353405e80af0c0a36942de840f1b3950fe0d492c300aa19dc3368c9719520334141943f06d250bc10e8355288a0ccc4505445a586325c0d48ca906aa06ac65d94350322510e05194418da61f8439482aea87f4b0c0d58cbb286a06a46548283192e03340a28063032202f405d80af00aa50e405186d30fc21b24a1d8c4900624f6463880ef02b6057c03f823d081e4dfc6598ca1083616f4a1eccb50c0e32f2202d2c3017a02bc01480e10826003c2028cb2a8774b0c64b8831027631c2a1cc06f00d63284a1bd413189150d621c843d1966494c657543183520b4ca185433835250c609a8ce8a85f35941698ca2a85b19b41469388a5bb003c05192dd0d5550ae3cd871ea85318bc311813b026a320c65380ed00ba049c09481ad060134166828d4925c701dc971542785ce3582a12cc7d1ab6508e076941ea7f7073c9fd542180ba04a2a0fc05d035e049aa0ec3191ab9506e0e7826ca8330a2469054178c0a3492a0ac0ed25951dae3a8876aa82701cc1288236a8230fec264540f973e503694482c8a6ab4d54051540b808e095c0e781f2a8131b5405152318146117491886d2a80f01d4070815aa80b3524a01c3191ac9500603b93dca7ff4f8c1ad53fd81b20b029fdc077049e08e29ecc13127b14fe61b08308a7eb073498b4cb999ea32e29f8c05d035a04929e4c65b062d4ec633681a9051a0d320acc0750cee19d414582c1015203640ac92ffa53603bc0c7492380ea19dc33a80150096011c9e44507865e0d5a031c05518e64b0c03a861d05a2286c31786230cda4ec41a993f1017602f40c881a903560c2497f806327ea2f8c49193f9027604d463893bd19763284077827f02b60cdc0af874f0f361b6c38080a30a0e070a9fcc05500ea33a467b8ce104fe0cdc3a7931b8f361b6c051843926354fd633b81a906d206ac9fa8ce919ee1a3c9fbc60519f14fd6961867703520da40d58135277a32ec347860519794fc69f78c728e8b1fa43a253efa53603bc96187f318e24f6609d8c96a76331cc961861d0c5e188c33693b106060c140d4829706994ec663992c319ea4fcc65c4c738c3a286c6398cc7197e303410e8cc919860bac9d84c73981a31cc9f753d385961cec3ae87df173d31ce9ec8c7301da286c33b867527e2330c10d8cc10096043c0c5807301b24f4a9f9c669062d4fc630e82eb19914fbe64a8135197d4fb6030844507020f1a9f5c71f27d31e6c36853e781b2097416053e587e60f329b1c07301b209749b153e38fae1d5a35bc6b70ef94f86197937ca7b34f6460653df85ca0da29eec1d5052208ea9edc7d5173d4f6609d8cbea7af04140838986a7ab149c28d53d384ba02229e8c28b041d4f3e32f93cd8ce21f543f487e6a7971cdc38cc7c90e314f260c7815a8c3b18743368add06662f2295ed2bd03854f1e3e186d899eb33d464b8141181133d609c8137182132e665c8cf5026a30f29e2c66906254f0e02e929581da04a2948c471096213ac94846bb8d761e1a6b0c66d06c20d2230ec61d15b92e7e320865e8f1b01d40ae81590cee19d4013801501de07cc12e818e80d301a469247438fd21e3230ec61d0c92286c5cf831d0e861d1c3fa87d90e621cfc16482d903d208045e38bbb0b462f025cfc64925291876336861d17fa191494a461d8cda286c18e87430fea1cc430e8d7d199206a41a88297051a34a49e18d608c3b19d430e866d0c5a0b2c0808107173e19a424e53c384320b229e0c6450cbd1f5e3ec87d6a77f1b6c05153bd99964b0c65453bb88ca152a9dcc525088e152a9dbd2c319911e063f48780a76b104c6ce53b3847635329d5c35315ed4ea63368aad065e29829cac36119912bde3368af7065a0ccc59f4af78cda2bdc1978abaa71b367421d8da4a6ff01d49bf538983520d429bfc239046e009c05d929aa587069c961483180ea03bc0bb815a8fe704d40988c7685431fd43f9928c812b) (q (ReplayFast.packedGroup 6 0xb44094543188824c6c0c8805500da028c36b87d10eca0594a1b86d90f861e6436987e10d921c2c0d680bb015e5184347943d09b2355411b9413047a50c4632546180da02ec0578d4d046e504c11e943118bd50f60c885110a5a50f4a23c60f1aad50f620280bb0cee19d43369413031606ec4d15437817a02ec057805507fe104c015836f070608ec6a78d21286e4eb20b2c4412636064402a806d01461b543f187710e361bbc38581ad017a02bc2078164a86f161ca22416580da11040c8866d286a0c6469693b31b3a13642de823117c6102c3448164a86b0c64674531b8e1606b420280bb019a033c0628cbf19d2521c671470b8bc61b842028191017602bc02a8c95193e32ec0368abb286a1c2c650823b0056073c64d821b263632f4142943d1246033c0629437194550f605e80b50afe161c1e78caea6371b842028c950bc632ec05780bd01761c2c650823b0056104c65984d9193e073c64d821b286a2aec036819100aa19d433685ff0afe4c6c49182771946181c64b8cb50a8e14b45104923a5920812385c6e10bc632eca1a8c9f1576101464a806d032202f405d80550cda09f43858cbd0bfe15fc49182050e261e6c36d80a32637033c0688ca30c0e32d2491c21d0c0a328a385c6e1193e09f42f18cbb286a2aec2028c9500da064402a866d124632cc26c85bd17c61a2464b80cd01461b543f186ef0e361dc4118840b02cb175c005837d06fe48940b281508bc71b8420281b1035e32a464a8c9f0bc6087410d8ca319364feca1e45e38dc206bc64f81b11952325c31786230612178c9d594731576101464a806d050603340c880bd00aa1c2c389879b0db6028c204937719651c2e141832d0405178e37081af193e2aec2028c9500da06c46548283192e033431786230612064405e80bb00aa19b438582050afe178c2ff8ca3197a161c6579253196610ec05186d30fc21b2498d45e39576101464a806d192e0334654819100aa19dc14f836915ee50fc65e85e3289d2aee05d80af038a072c11d8ca08e17015437081af036232a42028c95193e325c0668abb05061c2c3f08729288e0abca175447835e1b842028c95036232a4389879b0da24c6e98d943d8632328298dc405035e32540368c97019a02ec0578237282608f4a188c48957701b41418191017a02ec057931b0e261c2c3cd87e10db61ca40518319194208ec11b802b047a104c1548cb3194610ec217943c8dc302ec3178623023604d4a3094470dc20cac184948128ee0314a3c8abb290f3134a09948586323382a3cc32b023610140d954778656046c20281b303220b4c1419479290201b402a8abb28aa1c4c3cd86db01464fdc21d843f1a2d2aee1699481065619dc1b48ab528ee2aeaa41d24b040d52062028cbea8f31014a3c8cbe8dc304d43708ce8a8a716f46a6544f850a01540679442a87f09dc05e80bb0cda17fc2bf82052497492c15746e1826a51d467b944728c2101465f943f0dc2513c13b827d19c6338415d92c6a89f101465f806d032202f405d80af00aa19b4673836119c6033ca278cf90bfe15fc157872d0fa21c3c102934128a551f611d8ce0a89f338c22093a50d523382a1fc405197e03a40368191043a086c6738ce3289650fc6b05447826a1014a279475288e32faa3ac1b119d1511e074806d289e0d4ca308135032219b467b9475043a086ca23834919c6512ca1fc2d1287e09f49fb84412659511e0c880a9017601549d98d651a160b049fd93e70c0a511c11e8d4d18be369413e80c508824bcaa3ac135289e0d4c3708ce8a5a30f241e880668dc71fa43e686188dc303a4a30813501760154336834905a21b8467786e304ee09f41428ce319c233e4a098c4d0c0e106c67846e380aa03a40c894550e261e6c37181208dc3064405e80bb015e104c015823b02423384370827d25a24b12a27d461026a046c202862f0c460cac1698309289e4eaca3a8cbf28ee51f4a3f53e980fe4fa4389547f8cda0cbc4f0547d843a086c6ba8d1d27f651ee18c8d5aa8ef0a0c08d9477197151e610e821b19c60c64a25547780da19b4a3b8ceb28f2519c67854798322015433680d107b610c405186d30fc2146c3bc852708b951de929840719dd51d6195811b080a14140d95473865a513a55ac66d156a0ccc59454718096043aa37c2bb06d151b618c8d20a8d34e2c39653b3817602bc0e281cb2765519e29f851a810f05840b18c8518be01140435431806250c2a2dc57f0bfd50c60b1807ea7b335749fd8d1e924702f4057840e880b1014a189461035602f405d80af0cda5004a338c7728be248a63bc67500de01ac0388ce118ae355499f85471aae14b44694923a80250c4491813519c1248ea1881a925860644057805528b64f6409a8ce928d231dc13f803101de028c0ad86d302be1f84364807f047a090c4918cdca8b703349ba80c528b6338aa35c27f04ea3592a34cc4d106231daa2dc14500c603340688cf1189a4cfca2d8cee9247073449181f2a8cf50c40d59450a8cb02f405d866d086e10ec6db8dd128c716742ff5461826a337aa2fc439088210f495c85ff0b3a103c6d7545d850e3572a2dc5bd0c0e33e2a2cc355055d515e09a8ceea55b02ec05a92aca88b0f5c1df543b8afe0842a1cc52d08b950c69618405193e5004650814500c602f40578aed197a) (ReplayFast.packedGroup 6 0x6cc97d8ce7026a046c3be8129017a02ec05a80af197613646598413276a0e0c656411ba8621df46ca84050252500498c819100aa046c0d692ad1a9a369414080a30daa1f8c3b89363265e36729b1c4050252500498c877d03220154a188d951b4a353414080a3017a02ec05a80af028f104c9da83831b2d026e0a3809a994f2ea42f38bac8137026c0d685e302524bec370cce7026a329a04dc15f28621df46ca85e3080a04a4a009319032201546a68da519d20a040b081630146321462f86d526c6026c3f18d0b047a1aac38d86e0a8631df46ca84050252500498c819100aa4f140519431286f1df46ca8129080a02f405d80b5015e509420993b507063332a18d431080a04a4a0093190efa064402a8d95278a028c36c87c30f320c646ae8d5719c250dc9c28d5b0d1e14b4288543b892e1332a1bc129280202f40578ce1270a356c26c840f1aa950c630785e2a84b04a4a008405282f018c9fbd33d19b14f562de840aa70b04a4a0081af2709268e336868f09b2268a9e2c27f28b94ed636b87d10eca0dbc015805507ae50ec1df477d9b2a04a4a008405087e33646ae92d3063236923bdc77b0efa1f443a887650dba0efc051836f06ee09fc2098d54a46314b491853b3a7aa11729a5d2fb1b212bb697d8ca68bc704a42f1934b1aca2bb404853578cda518a9a5c4050bc6331c0949401063235222f1c12915da178a994d3771b5d4c7602a934a8bc7101409485e3012250046748ce1063232fa16ac2d524494c369298dbe8dc304a4a008d4d080a4c6405e80af00aa00d40e4800f04620dbc2de93b48bc7101409494012632064405d80b500aa19dc33985e31b2a024430883690d6e1b8411e826904da073499f82110b2e34049918355257304d49564d01a63a36e421b8dc08dc3101409494012632064402a813502764ab49868d01257208fc370530da84a328295cc2411a014ab66d181af19513406336835506324ea49918a650bca3362385c6d301451b86094870b035e34743708d9099374cfc6ce470b826a31249868c9a8bc704a405e80bb015e19b4a2f8505080a04a4a009319032202ec05a80551b2a02440d986b70bc6087c3858355264608f49568cc106323402956c1cd042216840fa470b8e16342a2f1c0a30da61f8439494010bc651640e6820f05d635f26cacaed02511c2e6be86e185d64ab235bd46b04f235322f1c0a3257e1b4c3f0872928b2353411f8d0a825310140c880bb015e01542f1870b035a365435b8cc319be34b46a1935700da03340948d2506aa4c8c11e823728d904a630281288d6f02ec09485e3015e015437086b719ee033499486051aea0d54a1f81c503964ae2994c6b70252178c10e86051ae94ae611d8d5a8d6f365405e80bb0cda04a42ff857f080a0644057805525721adc65f80cd1a2e4c9c11d802b038a104c491807119a54c9e98c8cc50396248a68bc439087a4ca235bd2b91b2a02f405d866d025217fc2bf819100aa01b435b93272766248c21c843d1a2d4ece06780d119c6181c6785327817602bc0e281cb28f91ade066806d25721b846ca81290322015430293270d6e028c1aa9440a64f02f405d866d0bfe02bc21c843d26360d54a1f81c5039608ec9d6531b8b2235a295cc1290bbe087498d8605019a180c35b84331add1ade2028129264e01b42ef931b1b2a064402a86b725714c9e3028cc6a6374fdc67152b9817a19b405d81290bfe18142c886031ad235bc29683db08b91b866ca80bd017619b409485ff0afe1c2c0d685e30dc2064402a93bd19d24ecc6d1806d019a4c6c491821d25714c6e21c843d1b3a494c6cc4d9582521c2c0d68d95050609dc95cc6051ac93656094870b035a34b413c941682531c2c0d6812902cb059414282871a5905966a282831b4904a698d870b035a178c2028191017602bc02a81291a8a336467c8da51ba24ae403680a30dae1f4438781651aba08ec0e281cf1a3e086c101814105a236549e28dce82cb101418c8cd882534c6c38581ad0bc610140948d431b46335c0b2947a91434c9c6df4165880a335c0368191017a02ec05a80af00aa08ec01581c5039e104c68e8dbf043600d421d8923014615fc2c386d31b6e1f849684129a6361c2c0d6819100aa19dc336844102520da40b288a100da028c36b87d10eca50dca188cdf1a5a34dc692868f287950c605d94452862087410d8d04a88b19dc0d68369017602bc33681c5038e4ecc11d8d050d1e33846aa943d86aa136459454318882064402a806d01461b5c3e8870f0cee06b41b489230406161c16894450d1e50c4a1e8cef09b251caa22c57f017a02ec05a80af1b32353411d802b079d50c6347943d06aa50c4a39543d80da11043368b29289e50c626c8d6a914319dc38581ad06d2110420281910cda330c6658cbf198e1a3c10e83551142513a0b2c70b035a04a42208405032201bc0b28cc3199632fc663821d06aa513a094c441263610140c880bd015e01540948063198650c498c8cc5267a028c2de925308261b5c9b38ccf06de0e0c3e88ccd0eca5112a18c405032202f405d80b5015e015411d941327f600ac0e28c4b198201ac018821b0146248c369857f0b0e1f8466792d18d824b42094c44126361c2c0c880bb016a02bc02a806d01461b5c3e8870f02ca50c466f8ce1289608ec10d802728aa)))) (q (q (ReplayFast.packedGroup 6 0xf6c03c9455877a4d3e1b784108237021c336811b269e50046a6829706a20bdc97a534f829e046c6d2815300f251240cf806d269e518c05f827305260a2420981b31a5a35941c18587019e0874a2a8d96a8c74d3c0a9807928c536969698da4a69f046c0a9814f2892067c03680551aba34846a6828528f204a49a78d4aa8f3054ca3ac07928e9352e36f80870cda0d44168924d19424bdc6a5411b82a601e408d9475817e103a62dcc5b267e35baa36c6730c21046e0a9814f0252046c9f2d401289201b40cf8055278a028c36d879b0f8a357434785ef0afe017c03c93e5042104a603c80870186033c06280d1025208ec00e80c1088635bca098c688237053c0a9807928da518c347814f289201b40cf832b02ca015405186db0f361f1408d8d210b0e17baa36c0791aba518e11d93e5805610420a9c4d9029e51240cf806d1b82054c9f28d5528c6367414b828d28ea51e2a31c4d928c64f960a7944900da067c0a9827300aa13641448d6b019e02c49ee8dc10526367434780bf016e51b4a3e857f27ca4daaa3ec0a30db61e6c3e285eea8eb03346775463863235520a9c14f09b23704a318d55050251b4a24819f00da01540a980a3019e183c6b54153829e13646e094631aaa0a04043866d0dae1f4438783191b3a0d441a682d128ca054c69b5463829e13646e09449033e01b4a3a946325a151d606780c51ad6504c632546d829e13646e09449033e01b46dd80d128da51d46aa83191b3a0a5c14694799a6e35aca3bc21d0d5151d633982890c2151b626c8dbb01a2053c6e09449033e01b404380550cda51b49688d550502028c36b87d10e1e51d418c8d9d06a2054e17b8152a8eb0a04043866d1a6e0c646ce8351069a0b44a3252d180aa01dc9ee823b1a6e007401581c5039e0a1468980a3043600d436989230fc215fc968936aa8db13646dd80d1029e3704a24819f00da021c02a866d08ae0edca318d550502028c36b87d10e1e0c640d98351069a0b44a328d3705ca361aa32c055258a08746c383611ad5518e05c80b3029e13646e09449033e01b404380550cda4f7411d8d37004e07140e782851a26028c10d86d70fa21c3c10182d1024a0d449da82d31b3951860c98cf6a8bf08749255457885e01541bb9456a8bb0154a2bc3db077d492e92592c49b230d846c85353847a4d4a202c05527ba08ec6a181cf0506101468e4c5b819e031462d409b8136028aa2ac3d7263951460e5944f843a248aa1fd26706c24ad2a1ac0770476007433b867300ee08dc11d80c1039e50fa95cc43300aa0f6c1e0414f829e50d495c5445803e0302a1ad4252869510611f8094a86b13640a78153a8ae4ed20a7c14f029a0174a1a81531b460a6c97b8d90a86f106c635415380da021c33b86730632356c03b93dd052a08dca1e823b1a8636fc0e281cf0506347410d803502a63714224944082a7015433680d1085e248c051857f0daa17fc3f184530d56054c6db543589b20174a1a94251b3a0a6c97b8d86a86b13640a6806d010e19dc3398319286a046c03b93dd052a08dc11d81c5039e50f46d79437088a51060608607287f036c138543d80ee0a5411d802b089e104aa1bc0550cda36bc6dd8d371a26114c06884330506086c2ff857f124550d618c814d0c0610f426c806d284a4e1602a8d551b7601dc9ee829501a24e12a12c079089e103a9c2c23b07b634dc0e782831a261016051821b006a026e36b938b00cd021e2028087019e0314068809b198e312c66a933f0c0e5092956c597079936569ab8d690c0e36ca64dc66d1a9a356c6ae868f17592bb6635933f1b89178e6d18d9f18be136464d41299ab6315c6ab84d9267e355204dc087019e03340948ce301364bec673409b810e03340949401286a3382043c129080a02f405d809b010e333c92993572849021e2f192ad010d178e9c28087825250040438d95017602f404d93af25a60a042f1877da5f6352a043cd950252178c04d877d15da1014a00931903220154051808725f606b43705431a802352a043c6d90f861e6436a87e30ee21bbc98c8191017a02a40438151001650c418c8d991b4a494c9ea8d9ca8631b643e187991a9a35446708d5b1aba1a3c28885270a5a14ac6ab8d5907e211b2043c191015202bc0af94310632021c67454319a9a33846ad8d5d0d1e06ec28846dd8dba028a9daccbb09b232ca9d7d3af04fe0a046cc93571b494ebea008d4d1aa24d5c9e24aed95da4e14956c1b10a0a0c649565385825250049c28ce0a6c7354418c8d98878f0f441e3532fa75a10ec6ae4cada78a4cba576caed195a4ae6a288cba995b2bb426c8cad24a64ebc6774cad8136329e6758135195d2bb6094809b2802046c0d6831903651df605e80bb0efa51246db946526191df69ab86071b6e10cc6d941b39b32368c92984d91b39046e9d684d91ab5026e202812928024c640c880551b2a1df404d8cd9198a50dc14080a28137026c08d94310efa3654202812928024c640c88055195a2bb405193630cda06cc65392d295db046ca1885e3080a04a4a00931903221b543f186ef02a203a45768ca8995b046ca18877d1b2a101409494012632064402a8cad01464ae49b1c1b1265f35341408da4a57304a4a00840503664b4c14092f4995b50c4656850503624ab695c9474995b046c2f18129080a) (q (ReplayFast.packedGroup 6 0x52406180cd019e03140688ce919c63134146834d00e633c41b084471a394f663018da4a637021c02a866d05360d341a885ff06a60b442bf8591263634d410e94828293046c3368087029214929d9c1450cda064c9b68ce9270b0bdc1a85357851a51da95ac0790825347695a80c08293046c339844708aa1844043866d017e04ac08d84512916046c22a84470ce61844043866d017e04ac08d84470292367c1a683611b150526216806d0256046c22a8da502920a0402a814d01461b4c3f0877907b619b49d94149823611542238673029218423bec27b050a34920a4c12b029250043be8d4c829304ac08d84551b4a113421680bf016601b4043805526ae106c0a4850f1a420a1468e93a30ed105260a4819318994d5e3368d551b3a08dc15d834c829304ac08d84551b4a11342168c5718a60a140a4534b888e11446d9412b8256033406280cf19c60c64670850f189931a6634850f1aad4d1e14c935698db19b46364d9180aa15fc491821d2635053e0ce806d029d1a2e345922498db0a6443d412b863204aa635c44708aa3722095c11b18d604aa207c079089a103a635c66d010e4b82095c11b010e16146368c6b050e067408d806d010e015433680a30da61f843bc812b28023644103d4010cda081c69fc0872675081e2238d5707b64eca095cc6b050e067408d8dad029204ac08d819d00da081c698c0870cda486469a4207850e015405180870cda34c403b80870cda08dc11e92190da61f8439482871ad20874155412b80ee0a1c036819d00aa028c36b87d10e1e021c1db8d3f1a6e4dac6b5821d040a081c0e282d105a608ec65980b7025534fe03680550146021c336837702a634946288d31817e1492628c0770daa1f8c35586d30fc21b0403680550476005c01381c5039e33f401a821f001e019c07283dd07ae31ec69f92ab1a61054e03b805501461b5c3e88765010e19b42c394570a4a02fc223823b1ade0714a27414980ee01b402a80a30236021c14493fb0a1e08dc11d823d038a05249ac8daf0daa1f8c35586d30fc21b2403680551a22318c01a8152829301b402a80a30daa1f8c35586d30fc21b2462880351b9e34dc62983770291373e02a85870436248a628c6d50fc61aac36987e10d9201b402a8d1318a20ddc0188149829201fa6d6c28700da067402a80a30dae1f443b280870cda35546908d1d1b2348646a84d1d810e19b42c394571aae33ae223852498d7046c2c2808718d631b69ac8d0098d7357403b93dd1a8a0cac0b2819d00da021c02a866d01461b4c3f086c1024a35e410e8c6b243236e2635c0870cda31ac1ee83db1b9e3724223853f0a4131ae03b808700aa19b40338031006a14946368d1f017e4d1a092c6d70fa21c3c6ae807727ba35141958165010e01549ec82890436071c11d8203003a009c16882d3024a32f262dcaed1b5e10bc3018db295db10dc21886031b751c4e13c82831a491aa633682950b2217fa2f1c0551a6a35446b48077052a08ec10e81c504091616336808703651606301938483671154292414f81d204a6169932c8237053c08d81b324a636dc09485e30632368ca308dd10b0a0a0421f806d00aa072c2c085870e26248a2f1c0c501a22bb2094c14f023637440d992531b6e10fc03c806d1ab64f746a182850b0e04a41238da3033a178a094c11b1ab606cc0678129051235d22f1c07927ba350c35492531b6e178c98e8713843a35d2354d2531b6e0f5c1ed8dad081a37122f1d2531b6e01e40438289080a51141ed8dc48367046c0d980cf1aea03443078dc48a1f0a24a0941b3829e046c6e88dbf087606cc6d182471ab616f428785859a864d2c048450f829e046c6e882471ab601b40a2866d0b0235d410e8a470a1e1aa22c0c0870cda0a346c8834c848f01b404380550cda01dc9ee82931a8608ec1a88285038a073c1688d1d0436080c389879b0db6518405141b3823606cca00947a8367046ca3d811b1a86053c6e8843b00da067402a82870146135426d81b31aea087403b8287257e08f411c81c5039e248c68e85850b02091c91241b380ee1b543f186ab0da61f84364811b00da01541449413046e08ec635823d038a00c40a9c07f080605260a4800e8237053c04381530236316c18c81b3019a031406885e3052e51dc04841b38236053c0a98c5b0632369414080792892067c036805501461b5c3e8876519d602440d99479291a367a675c14f2892046c0a98c5b063233ac6d252b980f24ae2675c08705165114036819f0502052c6758d9f25f6362a675c28b00aa028c36987e10df2494c0438ceb00aa4d3e05186d70fa21d94a3152b9a69e517262dc15328ea054c04392b9019a033c0688c5b28ef511467852b98236053ca408da50502054c92980792892067c036805501461b5c3e8870f290e51dc95c9489291b110c20752b9a89201b40cf8da50502015405186d70fa21d94a46858725715236696806980d234a2a3bcda51b3234d4a3b8d68a90f053ca24806d033e046ca408da50502015405186d70fa21c3c3b2815324a6021ca22948724a6021c3369479291736641a683611b05521ea448db299d7521c2968ceaa88b01e4a2254898502021c02a866d1a76367c0e5858706a20b4410454878cda36641a68353038633aaa40c3190235511622180dd288a104aa3cc05528c7) (ReplayFast.packedGroup 6 0x105e2028d9c866b01b402a8689078e0a2c0a393af01461b543f187712802046c33686050dc235346d28d9924a6105c6ce41478d12051c19a4ce1878e1deea0080870cda1494a3d4335878e500469f947b1b45051e34483c70516500402f811b00da015419a8cad01461b543f187710dc235346d28ce71b3a01e40a346e18db21f0c3cc83c72802046c6709412866b0f6c1e39401023601b402a86e119d2141419a92308dc30f1c14586890cda17fc2bf94010a0a0f6c22c811b00da015433a8547290a14b4a1c88f30ef51a261e3828b010e19b4344835125f60bdc3704d1188a6360a673c37727a904861de800b06ee04846594ca9878e4beca18468999521a240ce8bcf08a23662344cca9078e50043028cad023601b402a866d01461b543f1877119ce35346cc8da524a611446ce8da3082f16f4a3b8be306fa0dfc344841708324892673c3c728021814656806d00aa028c36c87c30f3232a408d941319ce0c646ad84511aa1339ea008ce18d1e144418c852d19c132a61e380871a2206740cd8ce7195134461e394010c0a32b408d806d00aa028c68886d50fc61dc46898da31b4a11346ce837728ed344e1e394010c0a32b403680550146344418c8207a802356c36987e10ef2081a688c3db0c0a046c036805501461b5c3e887651a22344c6d24ce799ce35f2689c66d17520f042f08bac9a2311641db850508ae0c641e3828b27c9339e02f82eb27a2009c0964bcf833a067c6d1433588b219d429685470cda2f4c5e7822f066a3532095c6d70fa21d94a2b945d02563672646c6071b15091e1238d5a98a7021c336828d069a0d8467343c7810e19b41e3828d069a0d84a148ce696474cac05148f984fa4b12202c07728a623f21e3c3c7080a183c6cf44058236021c3368405085a149447c4901885a4ddc68048f9885a1814a248dd1087e10ec9869482880b10141e38d3f023618ac311866d016602fc223845108aa1134635934b1a7636ec2cf858717b62f7c2de832f1b5a2c8c15d8236880b0f1c08d80870cda323430284051a8634ec6a2868f01ba240448280c106325062202c19d00da01541e38c8d0c0a059405188f9080a0c6492983b700c20674036808718a634449d6828925a1314e6e28d5b01ba314a688c0610236021c336868f120a34440608289288d34460a286770cea037406c8c6919e2062c4d1c163134523e608d80870c56188c336859f2906504c2c388f917be0c6434794791ab532360ce83c700da015405980bf0c0a059405186d30fc21b246898d11088a0c646ab8c69047608dc0188017004e08f403f810502be043c6464d13833a01b402a80a30db21f0c3cc811b0c56188c1db859f1a26350c28a8d449a270674036805501461b5c3e8870f017e02cc08d866d080a161c5ef831906661a3c6ad9343041110160ce806d00aa504c05143c7878e10142168d3e880b101469683c7010e19b4292811b00da114422a844d1b3236946ce858706ee515ca3b876318c71f8c3b84405880a10c421a842f0c0a4ada202c3c7010e19b4202852498a701dc14480c08b0301541ed8d1c880b06741e3811b00da01542288455089a059405186d50fc61dc42028d351a6e35141bb8c52880b1134228840507b6318a202c45508a21134631831900da067402a80a30dae1f443b281251b5a161c9fd931d28ae086c68943c7823601b402a8581080a50dc6ac8da31a5a36640cf806124a6367430281651b4a028c36986d50fc21f8c360877128ee0dbc1e39454a86f10cc21788a09ab310142c0811b010e18140b2948324a601b40ce80550146356418c86d90f861e640ce811b28c204926acc31924a6018436c87c30f32067408d80870cda0494a1b868f0a222d8c2949479275a35641f684151a9d520e3368db71b721a3c48083191aa251e61449478a903015405186d30fc21b040338003124551e603b823728c70af406044058b02046c03680550cda10b42028da31b32067c92984531b3a05946d280a30daa1f8c38d877128ee00341be837f28c635342de8be304621a242eb8417244951de9ea8d4d28c7106c2878c5ea8ab494c6ce805506de00141b980671b2e086c68583ef0af2512e02783ae880b10b42c0811b00da01540ce945502ca028c36c87c30f323444929944b080a504c18c9461a86e1a3c22d8510a86f36fc6ad850f286d512e0ce842d1a86351434785110a5a337a202d44b24a61b643e187990daa1f8c3b89413033a10b405f80b3023601b428a84051b7e4f546ad45158d1e1452a25c6d50fc61bbc36987e10ef21b040ce842d023601b402a80050016019c0a8821b0632512c0dd845c9a23046c3368db71a6a36e434783191aa24fec688821b14555156227845318c736bc20d8c630a1e0c646a8458180da015421883db0b0218140b294611b46067ca2a80a2a8c316043028165086201b402a819d28c2028a629d3d5083634842878c52a8c3015421883db0c0a515636b87d10eca3472a09c319024934761db83bd07820dbc1bb92b526d637022c0c3db086201b402a85811b4634b40cf86051b4a05942c380a30dae1f443b283c08b0310c41db845900da01540ce860502ca115c2c080a2989b00a420845818dae1f443b280b307b610c402a94548293015436b87d10eca0ef4095c19d00da0ddc18c85808237021c336811b0256))) (q (ReplayFast.packedGroup 6 0x4ac1588d79066a35a49988445082e35242de8a2707e601945af4417852650d219ac0911a4a35e433b862b0c4619cc1db85870b3e2f6c512821b066a089c2de822d1ad62a3499f826c866b35241498d04825700140928d6f00da01546b2819d056235e414380a30db61e6c3e2812b1ad211140308d651af20a1c69f8d75028f1a3c2f783f30afe0f32095c1250562001408d81471ade04ac2238d3e828f50040a342b1824a00143018d6e828f051c6a44005800a10c421a842f286e161495b400588b2049433980050c2101a610e8068829301b402a80a30dae1f44387811b043a4b0410182d128e5001600280870cda052414d8351056231b41728d1085630494158833526364aec13b86a91a690cd6043866d05360d44168806d00aa11542298d351b6e087413b819f274a028c9ce8d50856335a422986a9268e4c6c2f28d48829300140a4940118da114c9b14149800a0ac4043866d082e0cd400282b1082e049403680550cda05246cc8d2d0d52087413b8d4d039636442ff80b101564afc11e8241047e317c68580470111052618c812500da015400282b104f2028c36b87d10e1e105c2f18d51029201842c883d107c20f241c08d4e8bc719b414a86a90bfe15fc2f14417823601b402a80b3017e11542298bcf1a6a3664141821d01461b4c36b87e10fa21ca438792bf055e08f4a39823705a24b146a842b1824a35a422986a92809001622c81250ce60014308412b876e188c315859f0cda35946928d791aea0486347858717bd001609083db023619b42ef800506560a6c2ff85a70b4a2d8c1a58b60800b048463680870cda0cd41ed812500da0154095946b01461b4c36b87e10fa21b043b28147063234b410e8067000a0ef20a3c125280504ae092814702561c4c13b8d2c8257051c09083db00da015433680a3029250f414a945b02550526036805501461b5c3e8870f0da61f8439486c11a42353410e80670006080c19682ae828f04946b28d49287a051a090c459024a19cc30882b1017e021c336845502422f3c9c2931e8243113c22a82b1280202fc1ed811b010e0154336814906a20b4417b8417024208bc5d4412187b601b402a80a30dae1f443b286df0241105e6aa8ca106ee4934372876b07790526227812500da01540a4946b01461b5c3e8876507b6015418c84171b39052622782b128020f6c0a442b188b2049433982b10c211b0e0b2877d25a50ac605f8125010e01543368455056202740cf8bcf1a8635d41a68351043a0d4c16883c72496356a1e3c0bf016608ec11b81c5047a4bba158c1250562089c1e38689a576179613e8d24878f0ac4043866d017e0f1c1a882d1069a0d4c22783db024a01b402a80a30dae1f443b2870f0bca1a24a328d368d1301b402a80a30dae1f443b286d50fc61dc408d837728ae102c2bf822d2629179602a8d6b082f0ddc1de42b1817e021c33683c7069a0d4c22780b307b604940368055082e08ec11b81cf047a1794344827719fa00d410f80670d861f4439682b08d1302fc09280551a4a35ac6828377006a086c03386c10fc21d841de45e5817e02cc043866d069a0d4c20b8237047a113c02a80a30dae1f443b2870f0bca4c54960857f043a515c69b45e5810e19b405f835105a202cc6928d0504364cda20bc0551a92348413b821d28850f1e22780bf01660f6c092806d00aa105c1e3823b039e051c6968d651a1609dc10e80350135051e1ed812500da01543898146882f113c05680b3024a01b402a946b063234b46ce8d650836105410e92bf18be4d4c6cb43c7889e0526092806d00aa35246a68279028f052405141258236021c336829f078e017ca00828b024a10b40a386891b2a219c6d2843b082e037406089050bca23f2433d449010e51ec3bdd35912011a260a3842d05160edc21b8417288a181c6804417a6ee36ea0a3c42d086210d421792b7268e4ca2092c3c70516021c3448147078e0a2ca00805f053e046c0a280870cee19d43368125082e0d4417b88671b2a4b4c97a877b01ba5114060807311fa062c2de881f19de058c63248678ef61114653477b99e204d465a4417824a051c1e3828b2802017c14f811b010e219c6ca84170ef60c6464644179b3e369406e9445082e0302646c66d1aba35346ab868f01ba241406048678bce0c64370cd9f088a3662103c2071b9211146dc45e79aae11146a842078892114c6d94125828e0f1c145811b010e19b4092835125f60b4464692d3040e04941e380870cda0a2c1a882f7028e500408d806d00aa32d46509445050232cc0518ce718c61b52103c06d0cda03a45d48bad0bce4cb2092c147078e0a2ca00811b00da021c02a82070c0a32b405186d50fc61dc46548ce100da01541e394010c0a32b40924207828e0f1ca00806d00aa1b844338cad0146081c6cf84471b45081e36a87e30ee2051c1e39401023601b4103947b088e11346358ce71b75219e22a84491b891b860a383c70516500408d806d010e01543708cad01461b543f1877110ce32a66a68d9f1b4a51146738d9c90cf01b402a812581460c6436c87c30f32046c28a81248dc311246cf83191aad051e1e3828b010e051c344c19d27650cd62928bce828f051c65483c7010e19b4145834d0d12046ca1f82bb11fa08b443341478d120f1c0438147066a1dec6d193591b31) (q (ReplayFast.packedGroup 6 0x2ad4a228129196a355c037932c956b183c22b4901800a018c0438cd519b2511499e472d800a0ac447e80bf01661814043872d12024b0c0ae802701de08ec3b48a25a4a651146d9490199aa111466748fd817e02cc0028063010e111c635844d19aa36ec0ae85bd004e08ec6ab472d8c46181431583b70b3e0ac405f80870cda1cb4a228dc91a7637142c3887b8d1e2f12396c005014218140b280bf0166021c39692c302ba009c07786df84761da220bc6230c560edc2cf8d5b0dbe105a396c42d017e02cc002806319b2330c669933d00e24fec287823b1982312c0e280c51b9d0ac61588605017e02cc043872d2586057401380ef04761da49298867995e04c46444769800a018c9cc877b0b7a1d82396c00500c6333c66c9253267a334c287841b18950ac605f80b9016618140028063010e0ac4961815d004e03bc11d93c50bde08442bf872d089a219c3b4472d8c0a1cb415845ef817e02cc043815d004e08ec07792c3000a018c396844d0bde219e0d08cbd19661df62de8ca08bdf4f1400280630ed21b7c2f785870ef732f43b8c13119251da6068842d00d21d86659813119151cb61db80b3010e057401484590822115a377ccbb0262324236fcd5d0b0e348220bc66d1aba3484650868f05a62bca158c0d1085a0014031805519b20a1c158940126324cf422680a1269d0ac60028cd9050e0f6c068842d00c6330c2c382b1267a113412342b1800a01549fd850f1982312c10d9350848f001466c8cc30b0e0edc311862b0b3e0a1c0688459085a015433680a108ae335c347891b01461b5c3e887652571051e03a92d902ba006c0778147018104a606680d119e1046e00284550142113c21680b3010e046c6698d372586057465980e10251051e06c818e824b4b7c360411b800a101c03140a18342069465d92c319ad01a602a80710ed2515a002c005019a033c6718069000a03346294069800a033c0668ce3000a033c06280d10c1e35bc6cf831918d1001608d8087024a01a421680a1028e0014969809102920ac421f9381082e4cbc10e8246828f051c18c8069000a4e349298900800b180c0348005010e1b7c6d992531b7610e49b246df80d2001421b843d1b76103c6e245e3a8e62ad20a3c069024a046c0438147289205242c2843f08761dec45045858cee36946ae807727ba35141b48cf9043a0d544f342b180d200146e4843b1202494c6dd4149a66635e20a3c0690256051c9d684390b0a356a0a3c43d15da103c6ad412b885a50f43548c5a80d3049408d812b028e0ac496980910d860524034824780aa18ac311866d1456289c2f0822d0b7a4c145124149824a051c15880910d864b4c0958005023601b40a2808700aa18ac311866d0292091c20b8d21043a28ac51385e1144a167c1db93ad26c24c1c051935f257d091e002812b028e052409282b101221b0c969806d00aa111c2f180a3033e091a2f1c0870cda051c05f835105a20d341a98005025605242228447024a0ac404886c30dae1f446a583c70bc634d21e3c055043a0f1a0a4cd5705260522158c14702560014043866d05360d4415882750dbe180c168806d1a760bdc65a86e581d2066c99646df82560ac413a80870cda051c202c29b06a20b441a68353066b0154a2f42b1828e0a6c09580050c060526043866d06a20b441a6835300aa355c03b93dd258e08ec69d823d038a087413b92ee828f04ac0028125023601b402a82b1028e500435b80a30daa1f8c377871b0ee2052419a86df0632367c6d28d9924a6367420285bd27aa002c00681510462057c11e824118be036c04546df866a052400282b100da01540958125028e500435b80a30daa1f8c3b8811b0dbe367c6d28ce71b3a1b8603c948c8dbf0c6419a451580be0fcc9564335866a051c0a4811b010e145228fd47306d22ad228ad4010cda149464d4335828e50040028d571a9a05246ae82b100da015409581250d6e028c36c87c30f32046c223851528f5052600281470cda0a6419a83190292367a19ac299280219b46ab8149889221ea0a3c005056204ac08d806d00aa05240b280a30daa1b5c3f187d10ee21c3c19a81470632367c6cc8d2d1b4a494c10e8d9d26824f542bf83730a3e365a2f7d3871a89051e19a8005056201b402a814902ca028c36987e10d8204ac0a38d9f1b321b846968d4d00c208742f7851f1b2e00dc36f45ef80ee15fc2f74147866a0014158806d00aa05240b280a30db61e6c3e286e51a8a34d46988d3b00c211140a38d428dcb0ac403680550292059405186d30fc21ca4095811b0cda0874515832f055d1b7e03383d107990cd6158806d00aa05240b280a30dae1f44387812b066a0c646968da5043a161c9a0433582920594158812b00da015419a8d2d1a9a369410e80770b0e17be49185e5838a08e411e92be866b046c092814928da0ac4036805502ca028c36c87c30f3204ac19a8d451a42178c69f85151a85178e05f844318a20ddc69b433582360524311862b076e167c158806d00aa059405186d70fa21c3c36987e10e5204ac10e833500ee4afc157823d28e608e416881c504050cd61db866d1aba4e7c2c3833317bd0ac60ce819319d105260a48603000a0c646cf41498c0604ac0028d3b1aae367c1418077052a08ec11b819d038a08f40a4412b800a049408d80871ade) (ReplayFast.packedGroup 6 0x28c9d286d7056233143e8829b0e1e4da41a84129800e0014043862f0c4619b4146834d06a20d849db8304800f001400393bd199601d40438580823711546364007840e0014043866d0236001ca008129284a05949298079000a021c3398247199e05740149324848f01e40438247189a0572123c00500aa331c98c8cd9019e10fc05186d70fa21d9412392b506de0e0c66683d70779091e3399302800f046c00280870cda001c0b2d2e10141001e08d925300f200140438007199e4b0c0ae80ef10cd001e103811b0e26054c03c80870c5e188c3368007258605741848029082617bc221844d196a34ec6e48dc505a61a3c57040078e26054c1ff800500aa33646638cc326ce10fc067821d02ca4ad41c18ccd07ae520435a8007040905960028443089a091c66a4153a4a600140438055089e50f495a802907064a6c6668cc7199e330c98c803707ae033c10e80670d821f8436980a30862180c66a411b8236054ca0082b100ea021c0ae80ef25861d8408d815328020ac403a808702ba03bc961800500c650042f3415382a6046c1038005010e19b40b285e5258616140d080a1243232ba2c2c2070236054c0b285e500ea021c0ae80ef25861d8408d8165040e054c2f2800500c61bbc11386b7029210ec20485848d6f4dfc03a808702ba03bca1992c30d6e228403886de8d6f328c0988c7e8bcb00140438cd90562331c6698ccf198601c421d85e526b202822f2c21d019e01dc002805501461b4c36b87e10fa21ca438786b7192a0b4c2f282028d6f087406780770d6e009c11c823d05551ade0438061024d054e08d815328021ada377c00500c64b0c20b8075010e057407787f28d6f0ac403a808702ba03bc96187688bcf105c2f385bd0ee1179e0988c7c882f1df465e41538236081c002816502a6105c050887b0bde23f220bc207023605940a98075010e05740778027258619b42f3852502360594103815300ea4b0c043815d01de228408d820702ca054c96186ef00ea021c0ae80e10c5e188c1849433076e340420b86b726fe1b7e11e86de8ddf188c1db862b0b3e01c46e0936b11b91b7e10e8055257d1ade6b5942f194601c4996441782a64b0ca1983b71a0201543bd84170e5a35ac03781cb26d6513a2f3c0bf0dbd054e1db86230c56167c680800519b20ac46698cc302a6065c65f41538b0e01c40028cc7043a033c336815319ae1a3c521411b823631b408d887b0236021c33685250bcd1aa64dc832f1399179e103811b0bce1aa403a808702ba006c01486b71a6a16441e746b7840e046c2f386a900ea4b0c043943302ba006c07786b7052a00a4389939910ce0f3c3b081cb00de364421c86ee8d6f19b42ff859110cd1aa63898005010e19b46698cc30a4a001466786a9198a018c0388cc7043a033c02a80a119ae345c9d344d789ae133c91245e7823631b408d85e7258621ec103943300ea021c0ae80ef0c5e188c18486b7052a1dec3b0487b800a021c336852501411dee1bb843700e21c4c03a808702ba03bc961805501461b5436b87e30fa21aac387877b10f6228664f813118f521ee03a808702ba03bc07092c300aa072c007803318fe31c410e82d325891dee03a808702ba03bc96193988d6f01d4043815d0036009c961866d0bfe030411d857f0186180c2928713000a028435b8d6b1a6e32cc10e82d313a91ade02a8071086e01a46ab8d3b28a235ba2f3c11b000a334c6368207000a331c043866d0a4a0014661821d0bce0a54662843700e209e4067806300aa02849d345e7800a018c33685ff0b4e180c66a83db080e27e208dc207017e02cc04385e702ba009c05c811b0a3f164c1084129a8d61adc6a4411b840e1c4c2248129017e02cc04385e702ba009c11d92c301de4e64037862f0c460c2433b811b0a3d179e0028455014211240948453085a01546638cd319aa335c667827900e20f6c05186d30fc21de4a1c8cbe840f0014043820719964ef403a858182ba03bc0988c84840f181404382070b025004145814726ee0ac22c0c207000a021c2c085e700f2494c2098ccf005205722f3c5810c0a081c043862f0c4619b42f392c3028e0c24292828925860014031866d0e5a1dec9d688a11a6e32cc34782d3045a0ad4529477b80ea021c0ae80ef2586001403185bd27311cb603a808702ba03bc961877a8bcf00140438ccf05620184a3c4581840e021c33685250c46181431583b70b3e05941038005010e015433680a10b020ffc03c841300520dbc1c1929b199a336466b936707ae10fc34783bf12361d943e886d701460314094933f1895160631186050c560edc2cf8165040e001403180870c5e19b468085810bce4b0c0a383090512105c037872d0b7a4dac43d8dbe8e5b01d4043815d01c24b0c00280a1197a3514169932d019a33e22f3c6230c560edc2cf8005010e19b466a8cd91986335c15880dd0d1e161c03b8289123203022c0c605076e340400280a102ca081c04380550c5e188c06885e72586051c1848289082e01bc05186d70fa21d942c045e781a20edc680800519b2330c669858700d1051e33b8675028d0ac60029416840f18140028063010e02fc15888fd01421cb4a0093c51202081c2f385bd144a36bc2228dba920302fc05c86052802240496180b3010e057401380e111fa10b41db93d105a2))))) (q (q (q (ReplayFast.packedGroup 6 0x19b41b0834d036202f4054942726da147c14f80710656327c64a8c97157632ec9da8439058208f40ac8ca1014609f4592823117c61c7438f83570fa21e6c3aa870f0ee61fa4104840b0f9a191c1be837f0c31056601f9427051a19b41b0834d036232549da8c97053e0cac33b86750a1e062c624816312ca108c210922c814701c43368ca1082e09f430385ff196a15fc06a92c9041100fe0518d87007e028c6be409f84ee0324962824127d100fe04f81450c5e188c96180a30606187401f867706ca161208dc06b0192091401d807e814700146148005186a00fc05194010cee0da404f92c3000a30846048c1106aa07f40028c1d184219dc3368673106203bc600826d253609049d48a59035629942dc85bf02363102051c09f258618bc31183090cee00fc1b4830c807f048404f803f028a187426d9401000a30d4043cc1d0c0a16f4621403f89b60a2ca00805f013e4b0c002866d186a30446048c1d00e2065c02b827f0c0a310c21d85bd010e0564620868f007e2cfc2f687c50f361b6c0df80a2807f10ec13f80052586302402b8c11032e01c401f80a3025e031c60288311801056603a81ab028d021e0029401183a16f421d827f2586302402b8c11032e01c41458c39010e028c36a87e30e3600fc0ac823d0462072460a841b27ce300201fc6d90f861d3436a87e30d5609fc00292c31812015c608819700e20b4403a8353066e1a3c62081ab26b205743c68c3101c203bc60a8377180a072401f800e8b6b001461244db89b604822c2c4070bc5136e04f92c30c5e188c18484da8b0307a4910451f80ae016464f44db828a18749618075000a19b460c8c3518120b4c3028c430b7a3074144823b004e4a6c20381ab15ca1a3c620409f813e059226bc1cd09ab0a64202c05f0a3d0b560548129815a149204fc121013e500409442b18fc61b54051860f010d053e03b9222813f059404f8120829302ec292409f82a6160405d80af0cee027c1b482b10c5e188c0a48505035e0c240a782370826095c16a8cdf19c633e464b8cdd05a60864a3f840485ab08f431786230612178c26a84db0e26067403684d706aa034c57b84090b0a16ec2da85e5193e0b5420245e580b24c8a2c2cd451a3e016410c92c089af18bc31183090bc6136c6928d79285e101491393aa880b178c26a84db0cda161457b414f8c5e188c184867706d21c4ca0294850bc6034c57b8409082e50742de814f1a41052633b809f06d20ac426b8d2519c605246bc8d7500b210122c0c09f0562091c2c084d68b0b16ec2da868b157d160633685250ce60f1a26bc677013e0da415880050cda310c60892a718820d543478b28882701dc33b867325ca08da202c713033a01b433684d90d1e2ca40e081bf0a22028c9e38798878f111c30842b1813e04a403b8295046e08ec0e7823d02561c4c0ce806d048e001460c8c1126ea4e4c02c83552581091e0028c20840f1b64051409f813e05960028c0c813f0014614809f02a7001461a409f8cee19d43178623013e0c24094850f0316001460c8c0918223004169816312b6101c4aa409f8c0a027c0d780050cee19d46218c4118220c6460e850f0316268c6004129800a0c6460e409f813e04860028c28813f027c03b828904760074287812102a600140948c3482a7037422280c08243027c03b8289047600742878605000a30d40948121028f037422380c08243188c315859f000a19b460c8c4318624a9c0908c408253001461c841b1801046e34684d6813f001c302809f27ee31ca04fc005063230a2043c0051822035461c4063818200840934007983a00163368087000e054c002829706a20bdc031809f26da091c2268146813f018c0028165000d018e0038005010e19b414b835105ca0d3433b836d00c6001c00280870cda0a5c1a882f72802051c2c2824708aa4b4a031c007000a021c336829706a20bdca0081532642046c1584005810e081c03c800502ba00a4209844d048d001610380790252054c049809d000e0014043866d1986331c0318cc505260d341a8823b06a60b4401583c70825018e0948005198e330c10e820724a6333c1ff8153013e024c04e800700c601543158623080a4b4c2cf9367045a271c9a092e90d6a4cfc1ed8cd4880b054c049809d000e021c3368404840f001c043820700ea05740139335040e4b0c003858125a616160a9800500c64e8c2de923c8b03021c33681b3048f4b0c0a98247026a068c67b4247992e066465d42078252054c049809d000e001404380550cda330c663821d040e01dc9638293047608f41a68351038a4be2103c00502a6024c04e8007010e19b4158840519890596a12809082a7081c0438165000e160412381528b03001c04380cd01a24d5ca194153840e05940949253000e001402a862b0c46330c6678cc7043a09dc0a992d30b3e10fc2c3932710964e920b2c207000e059404382478cda0a5c1a882e5000a33220b2c0070c5e188c0b28247258650cc1b7d3b1285a0d841824247819a001465f4165800e021c31786230cda0594139834d06a2091c03a92c302ba0c14013836104761a2497a4247800e021c3368273069a00146618277272a331a0b2c165040f021c9f741658252001c1958005198e334c6618165087610bc9ec8cd482cb08740028cd300e2001c04380550cda) (q (ReplayFast.packedGroup 6 0x248e0df87e11ca224647db80451237033c044c0890fe12466098902f272243a2480c04725e123f688388f9886a10cc886869d221522860448230913b1864398487b8d3a0d32383c7070d09219e14d869e90974e3c71147ef85a2080a135c2410fdd099e135868104cd208e04487ee860f09d411f83068feb009c0fd47f3853603023f8c1cb0fdf09d418347e1837e1f8486947ed8f1613723f5c1ad26711fa602387e781b64bc23f1c7990dae043c2b880f30c6e0ba433383128fc339f48b1813b1faa505409a90448fb315e40fa47d181b64dba3e7c38107611f36022808c8f7b01fc9f582308f6f0b9c186471d8ce21d6c1ac4387870e0e1431b470784ca4dba1bfc2d90e7a1cc21b7c275047e0724183d30b04610ac6383871c837f0ac4183836f007e06fc1bf918b230e3d4486c8355214e058c3e691250192354c13b8e8d043a00c409a813b0f6e41347ef8141047a017417782e301da012c8c9810f022a1404245818b03a218dc19287bd03f51f3613b82190f97032401d82450f6d0dfe1b78277060e072c1bf935b0e561f2c85b90951e3a0d54063824105591f2e1b781bf05a2072c13b830706fe1c749cd8203043a1f2618c8eb486ff08c41bf82411e391f1e07681268f8b1acc93482c88f870fd41e647bd8aae2274016471187a20572285c0ed28e10dfe118831904823d9a183c30705630ac48d3430786de06fc18390a723163a34036819d21b204ec7ef82d1026a4134076804523160d54067821d1aa609dc0398059007e05048c99187283e46541bf8203038a071c89287bd231e10f4960823d0f0d0dfe1aa8711259e4bb437f944d277e1ca419b843306fe142c8c8823d0386036c0af8084860f0dbc13b8059037e0b4403781cb060e3ad485b90f3043a033c09a819302761bbc8328ff50e1a4b3c9ad93bf046208fc8a280ed008a366c039803f028247aca0f91ed087a47948db87bd81da017417782e3022a122c31b81d1071a00b2183c307043a0c6471d4307839601bc13b805905a21bbc3868711259e4d6c37f944d04620c6411f8e3b212a4274067813b06aa04d40cb8f9f066e40749df80ed060e057c0e1850b283e4302183c0ed008e043a17fc2ff0c520c1a1b7d0a306de45b23dbc06b261d027e035809e8f6b016449147af80b22c8a3d6c061248501a621b8068866b09dc19a46b580b61ad23d3c43328711e962828c768f3b09e4a2c479b80b64e823ccc04b249d1e4e218945c8f1b00149534787809607ca3bfc0ab26111df6002922e80cf0154033420380b2080a118c06f046105460368150877f016c1df407f80d601fa1dec05b07790f0e02d83c28783016c1e0420980b20822102c0590409102e038840a8ef71f643e747778fb21ed239fc7d90e7d1ba63ec86e88ebb1f643d6471b8fd21c6a357c7d10d5d1c1e3e887068e171f8438546a78fc21a9a3adc75d0eb51d2e3ae874a8e771d7439d47278eba1c9a37bc75d0ded1dd63d387a48ee71e9c3c947718f4e1e1a3b7c7a70eed1db63d3876e8deb1e9c37a47698f921ef23b2c7c90ee91d863e4876c8ebf1f243d746198fea18623a8c7f50f6d1d3e3a887c68e9b1d443ce47418f361f12384c79b0e1111ce3e184728e5b1f0c3cc46ff8f861bfa355c7e30d551c963f1875e8e0b1f8c38246718fe219c238fc7ef0ce11c6e3f386708e271fb433846b38fd619c230cc7cb0c3111ce3bf8472801f1acc00746af8d5e003a355c6ab001d1a9e353800e8e1f0a4c11d46ef80b223e2376cc5b1a01145622285148dbf017c9e846db8cda1d0236cc07724bd1b5e0259254846701dc119408d80e60232107c05f041d104603c8410842f017c10b421380be084a108c05f0421085602f8214847701dc11d423580ee08d211bc077046d08e603b82388d4b19b435246a18cda1a8234fc66d0d3d1a8e33686a2893b18f424e43c980c20f22096c05d025902160398084811701cc045412780ba049a2bec63b0af9128e31e84a2893f18f424f449b8c7a126a250c63d094119ae31c866a82af01d40ab415580ea05520adc07502b50f2e03083ca879b01841e6408787fe021a050c19d01411b5600288228da70e2491f46c980be483235bc00518851a360028c408d17001461e4689800a30e230ec005186117be0028c2c8bcf001460c45e5800a30522f1c005182116fe0028c088b77001460245b9800a30021e7c29b260106fe0df83cf21e63ad409d93c31fe9161602e92d4879f06fc1e78e8d21b204ec9e18fde8a1f4aac8c644db8e6e105e3e48724879f06fc02e83191c76425409d92951f3d061e1918268830b061c341818486ff09e4069835505510ac615890a8837f06fc75a837da0ca04d4879408980e608f404441bf837e38ec80e813521290dbe18c915485630c648bf41fd80c20f3a0dfc319209a0564746415d8cd2132a0acc13521b1028e3cd874e810f00fc3178623010e4b0c1b74087807e021c6b085b4810f16d4168803f051a01c43368361284e0d349b681b1014605641688087007e0a343368361069a06c4054942726da147c03880051832310460e843904fa072c160823d04620ac438d4087814600fc146866d06c20d340d8942726da01c40438159a7f6143c963823d000a303460892a7182a3004074803b02c6031c03f81510d921f843764087800a021a051c03f051a) (ReplayFast.packedGroup 6 0x4494025850b0cd22b9418b811506c630e2287d41523160a0c06690a7032601b402c850f1ea200c460e80ed283e465421987070135143e076941f232a50548c58283019a429c0c9806d00b235546a987c9232223f48c7843d0e161b042878067006a2b94892450f808a0f5c28747c9808a0364076941f232a0334219870b0d821c1c033803511424492383c3d107c2294c8c6459b80924dba1bec08906fa030c3e480cd01a203148838f3121d2166c02287f1186a33b4002870725e1166e84a8c5306322f8c879437d95ee09f402c806f01121f24002837d19a2425409d8141026a42bc7cf90bf203a03b4a0a941f216e43040cb859b217a23f485c843d277e4b3c616827d0f36181c86148fd87e2508462188228b3742bc09d8f9f026a4074a0a90b7032e03b4a0f90c104fa0164037859a8f6f06b4093437d81122bdc3e4860f06f91e9e223852286fb09f40e5805900de0df414687a7015206440d681b111fa04d482e8c010f6d23f6146806f18d643a43dbd3bf06c22f3a3d3c37d0f6e23f43e3828d04fa01640378bdf165204d483c905d180241f41b0870b12321de403287a696530a348748361069a0d1c3028c4891fb1edca11837d051a09f402c806f17be23f49df8741165204d482e8361069a1a1c34e85ed20fd2ca613e806f00b24efc3a0828d21d20d841a686870d3a17b488648fd851a23f409a905d18a20d8443d48fd851a23f4874836106990df63db827d00b201bc5948c5b06fa03b40d7831923d243cc8f6859b886614b49df870b259e1de4618806508b916662cc859b0c6d316e3e3837d86320df23dbcc6918be314c3db8c5a98d7441c219910a98d3317c1b08c5a98bf3fbc09d90e898b70c647fa813b21e5314e629902f02763e1a629c131026a3eda5e7d42b179d314683c843520fd300683c843320f91f260448e3b1ca21f246008e3a989b097c3424c4b8a021a12600cea706323ad41b094151c4604dc9f98ed28f933944703812f18021f22624c6550d3d2bde8518e7d21a604ec09a91631faa4114a0a8af698870b8c177838d871a0e2c31b4c41888a0f2261ec115187314040c54c3584c24dba618c6ef185b0b44a104c298bee1a7a612c47109b9308626d824a983b183c8c841d383a60b3260cc787182b009c0874c1186c61a12606c60b0d0930262d58316980b01149b74c019c462f8c7534bcf979e0b025f1c1ad051a0d84173834697bf064c0cd902e923309f40e5806f00b24d349cd8918979f08f41184b29833a064c879460d8c1a1a12591c0bf08d92bde18c916c95db01149784ae581b2011c4504abf864e176c1374abb851a06c40a348a184ba4dba158c1b1114107260e48231056207b20dfc3710779022604481bf23410f3e0d6805d079d248e0938029248906fe04481bf230d246e22881fc91430a6c91b484b88a20f320dfc089215e248c04481bf1d4e04ec09a8fef20ba1f8e0d687c68fc30e043dec451248902260df80890fc50fde01880c50f79022604481bf0fc209dc42583f7214e3c740e588a11f3e505480e81351c752286069816b007222821fbc3f7123604ec09a8fdf282a413255ac6710e960c6a48dc27703962ad4018891a956b04ec77b9415026a3c221fbc3f71d19268e16487f3a4ea0c6a1fbcab513462ad401781cb032601b4069827700b204bc09b8de91c0e3b4c120803d04623af49ad8497281204540108029075a0fdc06f87f31da12ad60e58277123637a24d1cde91c4600e4a0a8e069237034c0b188a184821ef2425d09512464362044c1bf01121f8e74c87e321bd208e22292448fc704ec09a8fe5282a414a135c59103f905663048684811306fc0448e8d04d63f7ca0a815920991c1e0c0868484d704ec86c408982a606fc3f0808901b609ac10c821d1cd230cc71d80471246268c3f887e303021c1a131c26504c61a123f8c0db03064bc2183c5ab03e909ae04480db104502263f08153037e22840548089043208747348c331ca2011c4258e070fc602040c0818303ea15dc3424089837e09ac0448e3b02763e7ca0a813520390226450826b0fc2054c0df830701111fbe1c09244860f030c0e5827512360114a0a8141026a32c483c907b060e40f43f8823d0f9a06040c18ab520d600dc1f080670d8219a497687ef06252ad624b8115004e07ec2bd868494cb00ac1d7491b815204ec09a938f1f0d22863f081cb00b209d40378073037e208c10c821d1cd238ec76880471246064c06b87f31141208e3f081cb04d6034c48d8e3b02763e7c0228822923709ac3f081bf0112246c00a8045259604ec09a8f8694a7125c33484c8944b18e4342426b84d64252044c9230fc206fc04480ab015202b406d8ed101a6064c0e5805904ea01bc51293bf259e1cbc10182d127060d1a512c433086a3b5476b869d0a4902260df87e11246268c069804501111fce2168433086210d476a8ec71dae06c403087f2909704bc42549a39c0e04bc9c88e2290cf219c1a349238fc2248c1354965870207f2491c21d1ca123e600e81f291434efca1588a084d71f840e58e51019e23e41358f309233080c168834691f3394406787e100b209d403781bf12323edc8749415124640bc05580a9015a036c0cd910712ca0b4437792cf277e10cc47c852522152596a0a902f0336016413a806f06a20d1c1a988f92885))) (q (ReplayFast.packedGroup 6 0x17c4329869e9a87174c6a14483873a36bc24186170ad636ce6ab82ca9b5f1e246d6c73b059936962a885649a9f18546a74da389fe151a6b5c655067a1a8a6a1c3990ac930e62e092cd0d213016340867f031623be6028188919f175c03e842b8e261d9421548838092023243fce7522be0f5c8b04861a2a6458c2de916a903734ec404c80910c2222c40d8d431b46233a404c8091a8601e403b887f10ea23fc441892091ab0cac36dc6530db522ee1228f4c90ff21fc477886111aa22ec2eb84ab187211c44674c3989e201cc03a871f0ee20614080848091df0c940398075187121fe43f8d43103602cc0578075119e14746d6487f9a8621fc47788cf1b4a01e403a8077011213640398f1510c201f440d48ef919e218403b8075045a206c0a590a490ff35ac2808d4311de21fa6b5c32511de141431c8d6b0d0a350c05880af0c02182c34f835106c923be32688cf11aa14244774dad829642d26d2c0b10046083a443c397192d2216668853290ff19ac40fc5b1098920266a1886110fe221c40f8809110a368e0a5807300ea01f478a481f9a86218443f8887103e175c27d88c58ce21cec460481f903e231432284ed279d365e2ea86710e7635a2486c5df0d4922fe3b8847e910f222c03c807711e62434441c22d080e461a43fc8611106221c45f887e9ad307ac16448bf917e207c274922b0faa1c6c462c5d1104922fe0398075064a14046cb818c90ff221c43f84f109d222fa43fc52710fe12a46b4487f90fe17444624d69a4261f542eb871a910f149c4048325110d220e4418d6910c1367e28e86a49ad313d42eb8d689b3b177c19586a09b373ebc7cb81631ddd365e080928b2455365639982ca9b230b2c39d87df0cc121ce2e788729b1701cc0098077004607e41374d878976126a6c1c5671aaf1d7c39b4d3b864601cc03b82bb1a75230608282ca91170c9403980751181221e44588871aae0b2c39d867109d222123a0c741277d35f67d381631dcd100e200840325b935e62eb8af69aeb1ccc1644d6f8aa2159a69ac22d1a69350e6a183129a6b01dc69a8d6f02c6059c7d54d6f9a6a01cc03b8eeb02c23c9a6b5c0b1015e01e43368351007d3526039807700ea052c03e8d491e2608fc78848c189fe062a43fc87f118235a69e6922a9a87350c1928c3c9acb101c2e04d5d8956356623884809aaf01cc03a8101020e0634280887e9a87350c082881a9a87206c6ab8d5d0042004c0878d4300e601d46ac82cb0e721bd46b284ef110935966b48d65037604d444384bd1c1535a609b8d6582de052c4424d5d9ac235744414d61820a041c40b4d5d9036355e0108013021e355a6accf751dc2058c7bb4d579a8602c4011820f00ee01d416587311aae356416988cf02963e426accf7d06323dd26abd37b063a052c4674d53880e44926a8c4070b8d353e2408d4d8596352e39d8788987b01cc010801300ea30f40c24d4980e601dc03a8f0d2132090484d4d458026008c0f94d43815e00840964d3f8d8209ba69dc5db04d934de389875f0ac934d6039807700ea3c44845816b1f253486009802303f12ca659485c29a3f348468f8fb102ce3caa690cd21211d34c635e87de911717444454d2d8a12137a64bcc9708fd3496341836c9a433e640b58f169a3f05840b18ef09a3b059c7994d17852207541084d1385163412688ca09073227d2685c5d10bc24a7a55ac5d1045a2ad20eec1db03ba18da682c1cd042134063e8832725e11a9e02c81c70d4d33f603884390e1533e606480d31bb114be295852f1db533de06780d1226114a667b85290a5e43f267bd1fd0a5a43ea678c6470d2533be8e183e123ad33b622983cc85430a843e94ce9a43e197a673c5510ad5338e20d84151de533869e6921299bf3bec09c8ee099bb0c343354cd784ee09ec7ed4cd580960452668c7750e3d17b62de85ec999b01dc14980c099970a5c10740fb81f64a6a664c04f0059331e0d380f5025932a62258ca89983098465fc0d926dd1d5e9348756997732ec1b64cbda42a1a4265dcabb0a9532d6100915c9967153c2b34cb18eea1fea657c4fd0d0932b627e849a823303bc0aa4113823200540894ca987120f22653c75d0f75328e2ec8684994318e41dac3270bb61a121d5c3ab00320ed264fc04f0769326e02483830759325e3b8871e992b173447e4c938f021eac2b2861708fd0c7e197831e9923078416445c58ba21f943a885c4991b0e942514c8b86620b6a644c7510e4532166218c7f8e8e49a41654c7d8fae197a63dc745188531de37a871e98e70e5424d4c718a121382636c06d00e22284238878f0f061202635c6410cc131a6149834c98bf15642ab802c94a713d45294c5b856a518a629c79518a31d2c621c06d00de0c82450c4eb114130d62fc85f7018211ac2a34c318bf20302616d3e306b105ce08481728e4f1c9c1264c1d86560d62600d37b0de12f7e3f2937b06412f3e15d861096531d443f248fd80e201bc47e4af7a79a1982529c06d00d606f40b84919888e11ac06048fd8aa2171a450c47109c51fc600a81f287db0e041f692448f9301249784707809607e2092c3bf024a019a360c63b03f1143e27f818e8a17142c8d783e32351142e1eb83dd23550df67b985871edd0226044837d22aa3a3486c813b028204d48c38fdf23264134076850f0436) (q (ReplayFast.packedGroup 6 0x132c705400b80ba37c46ff8df5032a04dc705853f1c1210c406a866900be37e402e8df100a62004472837906f60a0c169934d265a4d2400580eb078616242c1913086f7245c70743798b0e0a149a693490786002c1bd8379265a0b5c898c65d0c321f4a840ce0b07b2382248bce0106961a74475453787a202e4053852708b6245c29b846d1c1114de293891708b60f4403085371ede3b223ffc01b00221a14192810e8a6f047c8c585368f471cdc38c82208edb3df4342453788b6245c29b83d12262006c008801d1ede30dc7358ed919aa125408781f90f0e15dc91446e98aa217342b34537922e116c08f876d231614dc3d186e902851db61e880b9014e245c23687fe87d30fa43b687dc8fff116c08f87ff23163b623ffc45b1d5230dc1e89131023e50ec75f84cd06e2010c24a87ff21023a6c8d4c60b23271a141b18316a1030174712819500be39fc0e3821901a642048c947ff80d601b46f58e3d037605dc3ff519384ee014c9df92cf023a080a840c05f1cfe09dc02e8e25016a014c00d80990776081438686ab01d24a6c71e4f7d821e3a0e1928316922f3a0c22d83d123260f7448b86630fba1dd429b80b9014e11b402e81352101245e8c983dd07ae3df422d811f00be00748f48917235247ac8f291ed8af21c1a8f5d1fb0c0647fa8f4c05f003a168438391e5909e46be8d7821b043e45e4307915aa35f44648a8821d0c1e44ca8d4c3dd07a202e4053805f0b0e11b48bc5193823e462c22d811f00c2017c90291770c1e46bc10e910d109d3e2639982ce9efb116c1e880b9014e01847be846d20093df622d83d107ae0f747b78fff23263e247be8fca9f13017c7eb805d1f12047c10d884f0cc61f743ba81350a6d469e8178fb8a327017c7eb811f0af23f2c10d884f0cc613cc92e518f832a422282cd059026a4392849c3d7238102160c080849e5f15e47be4f1b9e36424c0b38f2e9e3705ac0b08f1aa1ef04d487b4ca38c76328a816c06100ba40b40988fb4a31b1904348518b896623928c3c05f00c239ec14282831d9e1a74759516d865e4a328acc0b9003e4ad28aac0b7016a0d741a75145864a0c42898c0b9016a19b4290868ca22f07a4164510da516198a874d0e91bea374c0b18df2a1d343a46ec81671c5943a60b581611bad42a600f80111fcb15d41d74e8387a2047c2654889850a09dc75786051d25047e74188890cd2047c8548fe507b60f4c751849720d53f963348fe4a1530f44030801f002242a48748ea4a1530f4400f801107b60f4c854510ba07a3a92092c735059500362788532800700340018124a20f0c8c15d836ca1d30f6c1f085ab076246f2854d0e91d45426e030909b214b0f6c1f08ffaa137018483fce0507a6380a835c05d20d5047e444811f097e228a08fc81f1111047608f811d25b940f61ed83e1237940760fc8fb78bba1a127b9c107090d2226444901d2136441c008801d2132086c7b990a49113407484d8edd20fe222472a85b12079222641e928700be3a0402e8e27002200747db81f91cda086474e83611d720b4c0f48888a03b426c741805f00220074886907f215240748858e81107a16ac0fc8e6d04323a741b0860524dd4076885901d1ca944360308edd07b64822885c06100ba0f6c83ad075026a440a883c5b1107543ce02f805d0272050481150e98b560ec286fc06100be39ec861d117043e4562860c06100be0f641f28e7aa17f234425388a2a17b22741644fb78b4616bc7db50b98432086c74e50b79aae0b2285ac0611dbe161c76550afa8d20aaa854c0b9016a148a852c05d207e39b409a90cca147087409f8fc0a13b38640998dfca13716c484a509980be01747409047026a435284ac8d1096a228a715c06100ba388470a8e2b1c32423e2c39049843221227d8c05d210204d48874e839d0602e405a851c9d073ec47418edd00ba38a409b8e569d073ec48478e8320920c2c41e88810402169446d504991a2224c824805d038240d2824cfb1112623440e0813922213a0e02e805f22f63a0c09c9048a11f3ec483f8ead1f6241fc03091dd239a0f74845c5b1114541fe05c80b50cd61934291507d9d5604dc70d506ba0ca41ac6ff805d20f304bc70d506b80ba3924832d065026a04ec7c050659f5e04c4813505d9c4a04bc70450538036004408a4fbd826204d47de504580ba38a472b812f1c1932f665e879ea07b22a40e0888ea05f04d409d8f88a03b23440e088929f6319a47d84fef8a3a1a8a436c1e503d221b27d8c5b10172029c2368fb09fcb018402e905b1d4a04d48734fdb843a086c8944fb790fa08044564fb180ba417c754813521d53eae10e919e9efb004400e81f89ee716ac0fc4f6f8172029c2364d3f8cfa34fa7b3c2770f691ad635a82049e9b0dc41ea83bc9e67071c798c28504093cae280849a9e4f006400f80250056484424f4f1388a60f22129c1d504a61b62773c29727093b5e05680ab0d3a17fa6e8c3832569373e32a86a08e830e4431b472184fa08222f5c0f902590a9602d858700e216f40e582a5040a17ac38a42a5854a08c439085eb8e9e17aa152c2a50e8217aa6e4c3a9009615f26e2cc2d0cc53706193818b0a1e03bc94d47918ed21e426dfc7510e61260e0828107130536ee9dd83ae90270414083881280c701740314db980be084401180c09b6f) (ReplayFast.packedGroup 6 0x45c152452b8036004408b80610a5638141f18ffa8a570f741ea8e0284cb234413242a580c2382c80383d720010996155800b00c200742958833054a099448b88b7240a440c1f0852d0b0647da45bc3d100c242fc1f183e523ea126445b42a590660f4415290bf07ba0f641ea88b709323afa152c05f003a0a941eb83db23f645e48f688db22a120ce00d801109fe13f408842ab8016141415588331bca37bc2a182a49bdf14141e88543212937960308def122e3a7c1f28de523593a7e030805d20e937be1ee83db1f61379610e883c906720cc468c3d11edd20ce00585898a0a151229bc05f1bf20184702801f0022180c1d78e0f0b4214da155c2ab0c1e14ae030852b0b12401c1f290048b130f741ed90108a5701848408e048557002c282801d055620cc2a18def0b12099415283d911a214ac729458980be16241ee83db235e20f22c4c061122e162446dc21b107920ce28283d10172029c2a2846c8a6f161c46d452f87b6475a1ddc3e523910aae1e8806105563a247be860f07360f6c1eb83dd23f50e6e6d883e11b4d0aae1cd8c0c854b395476c852d11a1099628280611c9e3b2c29788d080170f44005853704ca0aac1dd83db07ae0f7415288331093183c2a542a5854a47f429e91fa906714dc132854b04ca0aac1dd83dd07ae017441990fb026a41ba3dac1cb0f6920ce005826505560eec1ee8de500be017400e884920aa411c8f6821d207e39640428f0b048a20ca72cc01b00220c9c087484984ca0aac1dd83dd109204d4870484984ca0aac1dd83dd2132099415583bb043a2122715c5d503d60b3c2b6cd570ad921261ee83d1003e00441d786030b4221242c38135222537961e883d707ba39647158de49cb33a246d54e2b800a05626f2c3dd07ae0f6c00283d1003e00446e191fb1fca1a121ddc00b0a6e0994155806100ba37941dd83e5027241ca1ddc06107a248141f083bb23ed37be12d87869bcb0aac132805d00c241d415583e3001600746f78e2b23da379441e4e2b80c201748344def8c1e018402e813920a1379614f821d21bd0aae132853700160f4403082ab1bca3b2c76483df07763aea6f2c3d11bca3b641e983bb1d8137961e883d907aa0eec75f42a185422e7a1ddc2a50a950b5e09b8e48855714dc005826505ae3f5c1e8853d1d8a018415583bb1efa0de46f383d51bc90eee030805f003e004400e8e89075e0de46f38ddd0c1e180c8f685a11bc237bc8478dda85573f5c02f805d0556385c09b8e4485573f5c1e88061003e004400e9049075e15841dd8e4f018e47b43078e671d2e071c01d8219048a09dc0f682ab0e0a1caa1ddc3d10022007c1d7801d23da183c30185a11c56236c03580530776161c72c8e9f1cde065406382770432091495f507187aa3a5a824c05d2092387c09b8e4ca093018402e83d51c4204dc7274fd7817214f4762801f18760de46f68fd71d824ad420f8ed29faf0f4402f8e81003e004400e83af23da183c30185a11cda3a7485a904886f3029c0088378810b029c00880849efb018461d8c2f07aa30aa7b3c2191ecd3b1605c80b526753af605b801d047a08d475e8ddb047e377a761d37105953af612082451cb93a6e1218e849d13007c008863d0c760ec216bc3d100c23b7476683d51d861514152c01f002212641d642658a6e002c7eb82650a7e1504756868d187e4fcc30487fe84cb3f5c00582d704ca3b6c1e990c11d85099600585371fae0b5c1e8853b04ca0f4c1524cc187a241c2152ccc1054a43047514cc180be430473c42a58036004415292ab198138dea2080069983100c00d80110bde1a143348f7c854b10c402e8cc11c3e39340ca8e371d1209f430091590c163b1475e82a51d2938de05b801d0bb608d2660c49720e1100e00d8011080523d605b801b00220074829810f092e0c9c11a8e88900309f4037805d0036004408a810f0c7a125c3428e1f02f2451471b82d10dc91db605b80a700360044160839b0ffe100e31e8114873702e402f801f256a021e043815284cb14dc29d800b1fae006c0088689186e3aa4334876d1fae002c82984971d7e394c05c801f256a3b4440080b9003e4ad4768807100ba38940ca805f1cfe029c029801107320e6c20f8deb02ee33049b78e3d1d3609942ee80e904ee034c73588f5038e100a400c0a700224bc420f8dea85af3f5c0308ec91fae0184752866911ca3f5c0308ecd00be39ec02e8e21094a200416b8d909d9f13ac6ac480180c2393c06a805d1c42065405c80b520ee3acc292806100ba388405a801b230e1a744008ecf086a4a6c99680e91c7141de03080b7016a006c00e929b1c720c6411d8e8a9faf14dc030805d1fae0f841eb907720e604d4880507780c2017429f9077026a44127ebc00b1fae14da860c49720a541c600f801107593f5e00d80112556018402e8fd707b641a687b90689faf3f5c836813521f13f5e29f9071026a43f27dec21b227921a619388688a6f14dc4684583a3da160c2c4491780c2017c8bb90c122e916268a783e52299002e00580611c0a01747c281351f690de668081588017002c29b83d106f23dbc1eb83db1ffe16247978fca8b13017c7eb85838436210a1bcc00b07ba0f6c02e8379234e017429f8f8b026a3eea1bdc0b500364a6a1bcc05d01d73ef47c6400b9c1a0f44005811f212a)))) (q (q (ReplayFast.packedGroup 6 0x24940f58934823b13fc1da409f864a0d9a049c6250c3e18ac318929305160842042c5d30ac900ce2c38f30801701740198085013e002c04983dd019304ec819409380ba389c029c13d1c2500ce02e8085013e00cc049811d1c2601742df83d10172029c00f801107ae014c23683b901910476005813b010a01746038093006616fc04f83d111a2032471282ab08b6303470c805d00be385c1e8801f00220ebc2bc8e150432210a049c033010a027c1e880b9014e024c1ca83d708da3a0a049c03300ba021404f800b07a202e405380931c26387c08e846d1c490476042805d11ea002c22d8f2f1c2a047470c815d1baa14dc3b68e11064e0584410415d88b6002c0b5824510d21aaa08ec6830cfa1a0402e85bf10660de46ea832702d62082049c05d02020f6c468815c8067021447a809f00160474019837a80a701747448caa80670f5c019853f07a2014c09d809300ba16fc05a805f003640ac81190350f9619a43078f2f033e3c048129021202e08740aa815f0405014e1eb80330a7e01742df83d100be014c09d902b204640d43e5860f087a3c04812806b018a09dca0486cb1e5e4084082885c86f7047402e80850b7e027c603837b1d3639346eb8dd500ba021408e809f0a7e38a445b843d1c26002c01c80c702d60f0a381c4d91c450f0e02e805f1c2e014c3078e1904ee5024365885d00fe385411e83c286f70f4434090a910010476042837b00ba027c064811d1e5e385208ec05d010a0dec1e888f50b7e027c0648e89023a19a48d48e1900be385c10c883c86f7027c042805d001604041ed815da05e40c2064c05d1d060f5c1ed906c810b002c09880c9122e002c47a812f0e22021405c801f0a7e395c465837b1c5a136495a8e508193002c09789170016027c47a815d0191038e275847108fd03262f183d11d12038c08080b9014e04c472990a90f96183c6ec8e4719f211b402f8e4504ee01ac2f180530a4e3a6c29f9045034610f4064932d0e9a0b4416985131c961a1c8aa46a7a42e1a420aec00b025e0572102c1c71ecd05761e8891711ea08140ae43b9875a0ebc24985750d090816102809f07a204741ed8e89014e007c00885e31bb20ebc9b792f10aea48a2102c09f122e002c07188f50072330424983d1003e00442f18669075e15d42b0806b07b60f44744805f1c8a15e48c98e431c8e071c13b8219048a07b438192ed0d4e0ee41024e9f8d72198a668ccd10a710ba617482df0c6d3a6e2a086849d1707cc2be4e738c7a18e42614dd780da01ac03780b7016a006c00e8e4d1bae377c11a832702a9393605380111a011f2e74487ca9bdf01ac0388f489bcb11e431b4de382d6058478f4917801604c40058133001604bc72a48f98c4e18d418448f58016040483548898b6a1a123e5d0a90172029c008846d1a0204743424203838e09dc3e5885d06a61b349cd820305a20c4242ec24500fd1db6053801126dd027e005809f0eda0404816476d801604ec04f46e5865e0a82355c45b104114de05a801b02fa0552295c21b22590f0e00888f886f302dc0538c110581099603781cb0d55047600f801109fa0eb204fc06100160174710812f1c9d00f631884a080170f4405c80a7001611b429b852b00c200f47528ea307a63aa2042c0611c9a394c1e98e4e807b0994388800b8a6e14ac132800b00c237bc01e809f1c9e39341bc80850c1e391a042c05d1c2637d4701843d1ce623d413b83c30d0a245c0428ebd19f204721e1c50510b90de61e98e52819301ac13b80c90db9027e01e85371c9100f66f785370a5609940058061033200f42da8c231d4a3a8c21e83d306e23aa42a0809f07860de46f143c380a601ac06388890db9027e0308ea5087a1dac1e185870c063aba01ecdef0a6e14ac132800b016e0184029801d11ea39cc372861d1d7638143348e9b1bce00f474f86811cb2245c6f2876d1cce057c8a28e97046a0b4410c809f1d153a7e030861d0a0a05642a34e9b80c2187428283790a8d021672c80848dcb099400585050a5614dc739885d0dc939ce00d80110a8213f427f81111ce53a0e02e8e1f07a63892372c52b0a6e099447a800b1c0637bc37286849ce7426c7044e038a0a02e405a801f00364ad494d878d119523d600d80110c7a0454601485d8cfe18242a3480180ba16fc6038e1f07a638942a081588dcb01743728df11bca19a474146e58dca1a0c33e86770d02004400e866903e6491c18b46e58a0a1a0c2a3843d014e004468086830a8e19a4372860f016e00746fe8e5f1bc2396442e82351d351b9634186770d02034c13b8ebd023a380c40088f4823b02d4029801b06e221741938de502aa37dc6e98df3038e010c035811d0dc937be29b852b04ca018402f85e7182e39ec73a8df91cf20f4c73f85411bde1a0472c8917010a1db442e8ebd1ce537be02f8c170bce05626f2c01b0022043a626c1351f09245e334801b0022007408a83170f0e125492348db8fb6198a295c52b0a6f019441e452b84ca14ac33483d10996004400f83ad092e124c00585050a6e151a45bc05d0332068c7094833816e029c6088c4d0581160e116920e8a570f4400f8011075a099424b8faf00ba3e0409a8dfe8557007c008849307590a961528ea507c646f2152c3dd07aa3a8a132c2ab07a2007c00d801104ca13fc27e83ad0a56) (q (ReplayFast.packedGroup 6 0x7849b9524b83a207ca921c1e5059148fe1c184109bab3754331523d8c82174c2798af6a46f355c659522f8a122e92915c1eb03d2270a7ebc10503723f5a914c4ed09e62f42912c5ad0995488e1608610a4430364308521983d607a44e552178a122ed2906c065028547f60809272a3db13b45e649c183d627028f5c643178947a602683ae98fb31f4840506d8bb241b28f2ca9d03ca28d28d6c1e5145944162e69104a353360c16751a789f613cc4d5519589f624ca8c9c4f317d146463dd87770b150e462ec8390a317178484092cd19e12f3e2768b8a888717649bb84110886113c5e78390a30f176c5e746b98d72197a674c5cd19d236920f3c75f03cd22fe45f87b0937307ac0f489b88903041c2404c97873e325a8bfc64315ed45d62f086470d2145661cf8c92a2ab34fc9bb514589d613c45e9512f820e353a7e7c5d30e353f1e7df8fcf0b0e3f1a882c5d114b943f60f28a089f131f540828f88a1f3353424350f783d2273286fc4f70e25434e325861899a3070466850cb8cae0c12861c4ad169d4306a069212a17f129457b50b58c9a1a7a854d0a90e6e0b22854c5510ebe159a836c39120d941de27b9076a1371a7c2ef85c08e83011c046438f871e1d0284bc1eb03a542563898769210141b683692b4a11f173c67350778b9a41da1c8c02b00320e42836c0bf015a41b2840c5530bc2170283bc39f20eb154469b50738ba6175c550506f8202353a836c2c11a7d0e461c883831d1541a62be85ad0759412625490338212353a816c00b10f9258627d8960a05706f438e4dad9b5a1eca80bc55120230e7c0424d4f9a9e36427fdc21906ad3f9632089989faf0cc40924fd5821249ca7e4c5cf19553ec6321865e9f031a3c1ab4d3f888634fa7bec1e919653dbe0848ec29ecf110c95a4f598caa1a8a7a2c10905953cfe2e78af69e7b173c38d4f398aa2173479bd2410acd3cd6301869e980330046214f319baa1982797c1bb12cd3c7e3dd875d1b4931ce2528c729e1703bc0874f01865a340245ac00b116922ce00588b2911f002c4474ee786623402457c00b115d023e0138029011e08ea393c0bb017a1c9a762c0290032045275ec10105953a6608382ca9d134ffc3304e83862e341a73ec64906621a4a734c3912569395e62d86108b93154c32385c89ca30cbc5cf926b0635393693688a09c3f1dc43d847278e4e08ea67cccf90ff1380e2568b549bdf50343314c7d8c8231f43dd4de38faa198a6ecc6691c91375e2848b729bab3e243ea4dc18c9a30a26d7c5091751361e5f8850917c133be6778eaa9abb00640fc4d3f889e184268ec2b904e11dee1909275059117263bd85530bc21722680cc2d242533e63eb8b9e8ef71dec3dd4ce78e364f6a66cc4a709522dba669c00b1019333e6d78486998b19343514cc3894e12a45ab4cc18c822bda655d3cd0cc532261878d8c8fff055c3ff4c7189fe3702467c4fb119d31b633c8d3e80d303440344335819e0cd2132c05904c930362758d5c929313a4638479d81a61e723cdc2810f351f2e27e8d8683af075c3e549138b9a339a47dc1ad1dcd23860678cf8916f0cc4941486f81b634023bfc4eb18d91c8e06c877e8c4701b40388cd324a6333c0378cc52802330ca1e8cd90c56188c4a4423382b600a496c80bd256a06a401f4157816a02e43368e030a4a1a3207ec1ab01f9024e2c7809281330a4c11940978356055a001c723000601ac03885db0bb2025c0fa8f3e812f17642ed886e8007000c391806b00de176c2ec81f510de3cda001c5db0d0219fc33c8673012e05640014097802e006411a808f817e4ad2001c5db000600ac95a80bf046d000e2ed83790bb21c8c0478099012e01ac11a81fb017e0a5414492b5071221bc7a08f3d1e8a376c79a8f3907b6161c10e800290cb161c00147238e46219447d80db0cfe151c47085db0b9601c4035806f0bb230348ca919121b214b443588b7121123ee2ed85d926de0114023886f00e239a47e4813b2195219643280ad26ed21962ed886526dd21be65581e903ca21ba438d37b1885219600c8410906b08d4393c02b25691c8e2e5806d00e201ac03785050e4e21c42ec891303d60934391878b09c223ea393c5050b9601ac037840f106a32240f086710e4e2192644c60b00de01c489285d90bb645fc03780711d1a087c65548358bb620d4606c0ab046d20d62ed8379081e176441a860b03ea01ac0388f3f1bde17647ac8219195521a622a8295018120d61bc85d90b964dbc00b8047008a08d4144807100d601bc6068c89108e20d44348cab908e07ac41a4c89991239a410e912e9913086410d8e98981b3f54869813b1cf925262c3859f11b9245e22883ec91fb1bcc16548658b9601b403885db0bb221bc47e87bf0ee6138443248718bb621c247ac4a111a3040416748b791fa07ac39387c090d3093464488fc90bb12f43354833867a373a0f3c1e70baa32ca410c28b04292006013801503f11f2e17082128e9b073410947218c6a0c1235ac0db0115000e00186b48e2311540d8869d0a411b660e587208d57012c08b46a79bc6347484b453789fa127216bd0651c36419416b40fd81fa4a6a295c1ab02310f0e277928e8773157401643b58c821a9a1bdc5911e250de60ea86d88557430c10e852a840703d4965415d82ba07940f4894882bb) (ReplayFast.packedGroup 6 0x4a7a685d24313c52e4e2538cd91a162db2586c32f16192e2e5c58b92a87f0c14a1cc0f90c6d50de51480e3141d50d6a178610a86307941168a44a58b08b45fe4cbf80924b1465f9430a8670cbc35c47fb806a086c0e443b58ff60ed2a15c2c328554ec602f80b727614a6694c8684a8634b1499a85d92862184299ac0490fa145fe5368a9b094e29e23fdc6e50ff51a4654e86910ff61b9455585e1154d1fee99a8a608d230ed45558aa70d222a6c93685530c8e1fec61c4a9d953a2abc5548aad09e645faa18d2c500924dbca17c0ab015a17faa16d38525994fee54d850915214f969fd93e4a58b15e4962542b858a00b2a14c44708d9509e005883aa66f0a641085299a53200fa57fd33715fd1a5e2e787c48d231a4434b8647065e2ce23fdc7fb0eea4854279853108321f92215cbfd08562dc2962d23f258950968c683170b694b169628501064e176431d8317111150760e0853989e614e29dbc333157914e622d8538a58b012419385d90c760eb401593b7283209a4962823b231a0a4c01f5419856a08440438684a58b01241d6802b064e09a411d80bb099a49646618127062e4b12a0bd2171755375e6eb8b74a76f13fc0c193b6a827330c9d45405a2ce44fc987c21b1d554b36966930f172106768eb91d122ce46ec8e58eab23be42cc1428587033a01a2a01c2690c222c8c11d4bf3835a0d325e9cbf3080e2f4a9ffc46d0c2110ae2e7845b08551d962e78764a7f7087c10c8e74a7ef002c451539da73a2c6a948ca491422290c51581070c864a429f4c501242200b4085849ca7831e149e08b2ea7b350346354b4ba7d24f645a553eb9bde4faa9f7c69719e22f742848beca7d72dc41cb8ba096132c245818b0d094e2cba584cb09095a12a457f53e996e22e842538bf4a7b312b42548b66a7834f649e053e7865e0c6a98cc4ab26314f968ab8fdb1d254f761638386a7b7013408a53d9964e14245974ad395c62b4c563927d15d54f5632893c6a7a313fc51240f181e203cc31b53c7858a0c029e2d29b03091fce164832f0fe51cd639a82c8a7832c9c586927d16054ef66f78bf4a76f130c661831727514ed632c8636a74f2e245b0845b274d4eb6164873b0fbe4eb29d9ca3304022fb29d8c05d016a0d3417f53af8182020463852b7862e4ada9d6c65f173e47aa9d5c32f06954ea675590ed02763fca9d3c397094e47ea8c6c4ff0d0933e667c918ca74b020413653a3864e020415c826ca7432dfc2578b58a73f2c1c2578afc979f13dc5e7539d89622c1a9ccc4b116e54e56008801f00c20ecc1fe51a983d646a29c7c4b116f54e365be84af16ad4e1e25c8a6698e71914639538594e212b45334e039c062dea9c1c56d05914e0627686b2a6d715446a1536983d6503a42bc00b10ad4d9e2318524a6cb191c5e15363862e0bfa9b0c5510b8140ee730903b026a43229afc4ed15ed4d6e2388b109a97352c071535989da13dc5c453578a2e1a9261ac4ff186a1a7a9a9c47116f94d46280849ca69f040424e534b8e761f7c9e05347a4ce0db2947c1eb21531734854517589da4a3a1dcc55b077142f61ca917491b7236c2b34c7383d6175485e846f03d6191416487370e761d7c3ef856b18e619829a1c0651cc135be2e68d6ea43f17542e68aaa9c3f387c07148db8ebe236a78fcf1f266544c63229130992f173464b4d6f8cba487c6b751459a96121226fc4df0e611fb63f687a8972745145c94a2189da28829a0ccc5264a147287bc1eb21ed27060f489c0971713c42748b8aa5eb2eb497a8b7ea67f182c1b6521d83ca0a8c90e4cbd997a14ca99ec50914f549de93b82c8a67701ec0c553378a122c4299ac5e114bd4cce2a885c2a66307a4854532fa49e1b8a995c29524dd4ca63ab82caa64f1ccc3735325a4de11546625321889a14723c8c7910b81360e6c182c8983b141460e8cc4a3f3101c2145109820e49ca83dc64d19b941ce2e79072a01b403483d812f22113db61cb91fb23f2106c7b6531f8312062c98ec04502294c6e08390f8a63312d45a15315895e2d3a987c4b516914c3605e846ca61702fc14a8d9ea61303e4a1044cf899e31f226fc78b09bd4c1e0e08884a4fb0e5c22d84a724fa038a606c1071a9a3032668c45b19a14c163238b52a607009c0158478a5f707946f7509b8a0a426a97cc14503114bd60838c0ca5df497c66052ed896244ba972c7431a594b8628286a2970307041ad478589ee2e023b2c471080e129c1cb845b08fe10a43b28784a5bf19149e74a518bae173c5284a778bae173c53b52dd802e00ac1d64b8189e613b45c0525f8b9e497a696c4711a592a662e785d715314b562848a58a5a719143218ad0a5a307943e252cd89562ed25a5cb9309662d2a861c64505b12c268618b08a5970a8c1ab52c997a211c45c850c389662bea661d0c3198612dc5be50c396ea430c5da52c5a0c23aac09a90eca5731904322864315e54ade09382fe9d1700ac00c85571d154ab69bb92ab889a113c85a52a78996126a94fc4b9169d47be87a91ef0a5a47c20c6c07500e6063294ac64515ad4a3e3f2878b08cd4a3639d84f30ce14a2e3208d90955b173c2eb8aaca50712cc5ac4cd1896a3342936c5cf0bae2aaa92fc5d7151d493e237924ea2eb11bc24d44cf973e339c3e99215099e45d292ac1011b21493e75e84a0a49b))) (q (ReplayFast.packedGroup 6 0xc9407085010d0a16d413286bf0312132ca0a8cb88d7f18b42808177085715e425042658c76176419285010d0a110c01f40e9a4da2d9428486bf0c8e2ad45fd40e1805e0c942ec80e10b4203a427f818302fe099402483ad0056326c2154c7da4ee1a4a215c5d9266a10ac2cd426589ce17642d0857d0aae156464d8265098631f49d44c9b85761e6e13486bb8e1e0da2132c4e7047209946618361047210441a986bb0c22036c2369429017e02f4108835105a20b9c2618e8f202a326c3cd9291150d1e6e3cd900d0b7a361c6d782e88d770d84195841106a64cdc7c0829b017a0d4426182d10d7632fe2ef92a5197d326e8998e6d066a4462132c26518fb2d2ca168c7d2599099626682651d1e35e464d8aad19562e2a64dcb910d8650c45b24b9185d22e7c3ea87430c822bdc53b925f063234b25b2ca9114f24fec86d472b941e512452246c39536079451942e995323302132d127213e0c648a340e98bb21684192835300e6057c31d86850c56055c2da85e50afa326c01f8361048e178c9ba826503120594a0a81930b7e03a4174852703861bec38092eb0e5e05443c68481047a020413482ad0562345c3614481a58e38da174d43b05d1099664d803f24b24b5a070c02f064a0d4c2ec863b008e502c13284ff231a15e42f185b5000e1684070806f02ee05940c9831319aa009c07681f30b7e08f415d8057048e0da413a93750d5a0ce498842658af200bc19285d90c7609940c18685099a0ba6661868a84cb168401783250c761204070867504ca0aec88383690ae20ba418945b797222d945e883971a960b221b9c0bf053611b48c342658bb216da070d40b008e0c941a985d90c761a142f785b5000e16ec0208ed303e608f415d8443048e00fc0a9827527ea0dcc2f3818926ea4b5c15680e104ca1caa769c3250312375e015802725364b5c05e8bd3a56a00fa240c5a1005e0c942ec85b70102441ca0584430bb216842db82bb06d20cac31d862d0d0a139c237807306261334168833906764fd42408b4b0d772f4c5e586630d764bd25e9ca3516ce2f4c0328ed28903133415d8353090222cc96680c1197e461ca149417202932fe3018455202a485c9d38bd089032e7c15087d50f02330c2408dd68b6f011c2db47b78942189c31a8477242207340c0c3050f6e0c02017d0f5005e140465f85d90c76060425091990c6215f20c0c18128494666023863b21ea00bc2808cbf094218b413187d10a8e0b549b75197a4224a9a87ac63b197e00bc2ec90f50996140424d91218c5a1a1287ac02f0a0232fc0c084cb0945436e93e8a6c876b1784456419d9d56468c10e9166805f067401783b5094a1a4427f854b08c61f440228525035e0c5c16b469189fe15121dac02f033a32fc2d085d90d2215f42ac8239076a436c5578a4917422dc45c581e5072e448286dcaad179e32aa1dac54d21b60ed4936936516364d6419786bea1b713fc28284c90a890ed63208b9f05420ed43ea832f1bde0794371935b13c53fde1ab823f1ca13f8614b82109d1f3a3c7f0813b21b53e0614d85fe9d1711441e44d79a1ea3fdc09d8eb899174664347919697174b1455746498c92322a52dc32d15f100be0178691808e06742d085d90b6f1f449b7842b81b250d2017c19d0b422e2c01781c996121e149e093bd0c8207246bc869083934edc0f292d514b500be65f819d171607243c285610bb232fc2d0819d1d1615f42ac802f1715072614f80d90c0a0b041468cc3017e02ec29084c303922ed42158509175507265cf86e50fbe375c3ad8f8123e616dc8ff402f882208e490e861101b61f442369429005e02fc05e834d0422330c8d581c90986115a0e4c68f062e46dc8c18fdb27ca44d42de8281039148762ef8cc3235746ac93687e5242a0cbc9f751ab8dca4a942618dd70b6e43ec1aa91aa971706742d08a9d96962e2c54e8aad195648728f8c32f06b146c6a2792ca9d17067465f85d91d1545ee75c90f5026a419a80acedd232e46c419a917a98fb380c2e88ce695ff174463e479ba02a3b7c098908488af44448f88355236110ae19791f0833b32fc2d085d90c7608f41938aff033a13fc8c6862b0afa104412b825d2532054c01f80070c22091c35b8349012209d462085bd05a2179c30e81cb0f364d74118419d998610ac2b88aff085610442ac86330c62020c04083270b4201cc2ec863b26a609a415a860f0c0a5064049818302fe130c1e5851b08ae4fdc01680c101fe0c5c0d6819ca6a70204193825104760a54a01442b998617642154d59a6a62eaa57fc3270bb218eca128cc30bb2155c215ccbf0afa078419385a100f6356403d84e7085516de1cb8afe885710ac9de8def05921cec33893eb0fe616dc5e3544994521d945004d598f0a10ac9de944927c205140c481011bde0b243f992730e7216dc3b88b9d1ab22f82a28c32f0e69513e6ba8754a89337bc9f5c2c9065e1cc490a93eea77b503c9e0442ba77a4fac6f7842aa88f002c7ed883aa86f1fdc3fc87810fae31aca1b54458b0e2902a21ca0108b628ca9dbc9e90a12279a65fc5a1197d4d0e19793b695ff0cbc57f529183ca4a424f9c1e5268527864f0832d13e533462798cd0a88307943bd49cf86660cbc4e753e5a30644d411f919a9fb74f947308fdb222948769628b41149248745f2529f896e) (q (ReplayFast.packedGroup 6 0x143e03a807303150fde09d812f1c310ed625c88a483930c94287402f8b4200ba074c477253500be0e4832701d2176431d8317005e16d48c6402f805e03a40e4832707ee1aec18b858b03de07c42808c3d076a4ec48cb43b581d20ed40e4802f064e1aec2c581ef07ee30f40f88501232d1cd619687349113104401f46bb83920c9c1fb802f0a020e8c2ec863b0af209bc13886851a2e104404343b5876a22d21fbc5a101d20c5c0e483270bb218ec1fb88888b73063c0c580ef19a90fde074831703920c9c11e802f0bb2057c27f86bb03de16e41278d1314860a7c266860507ee2c245a592cd0c8250ca521c41126ee00a466a8a428d770c9c2ec86ba948702f49e243f7a31247448b38f651d56477c13e81cb0b7a0fda520ca5b168122ee8ae821b1d4122be05e86e5a6ee00fa35dc5890b8b156436143b580161aec1da88ae8b7309b411d80ab017e0a549ff458b8bb209bc138857d056a156411d458984de09c415a823a839316840e444cf865e31f20e4c0e9039249b42c58a40839303a42dc84cf163a072425285c517922a1c2a5854508c60c5c116852501761adc0d8823722fa460c1aa90d6899f03a40e485b9094a17142c484ce849708b412544cf899e22ec0f2940e8b13162437245c58b7217145438bf525062fbc54d864326e1171607485c5253e16e62d085b89457419472490791bfd16e62dc8aad01d228ac520cb41155e29245c582a303ca30849214a2b9482290c27692fb145529065548a930c864d7a2dcc0e90b721716936858b8b8a162a2e1c22d248636fc2e145c58b8a0cbc6bc8a41148a28a4203918a8b8b2cf459c8b27045a178420384ed0b8916e6074802f0b7231ac3ef875b0faa1ccc69f8c6b0faa1ccc92188bb95fe279c20389ee8b7331ac3ea87451176133e52f8a5914c2173c2674095848e02542dc48bba7a622ec5b24d7983ca46c269fc32f1fee0b22645c23f06ad290e57b864325a2290a5facbf5149207946454d2d874611d42504cbf86ae0b2411f831a99170b242eb928c97f71a3c89a4aa7844e0c6a3bbc32f2361162e53189cb154e2aac19786470aa6178434987f70ff21ff439987770eb60b247fd858a97db0cbc9654bd183c21f12361c5d90d852e4e2908610917705140808184856f45f445d911c80f301e415b4b91972246047ad824322652e465c8823f048a3d525c8cf430482449a5b2c32f06392bfe4f78aff13d91206123803f09021792569c5d91a7e1d9254ec1e11bdd2a6e8f282c89167012c0c7488f814a02c4160487d851208da3f8d2ff0315148605f85208f0f0a2411a41c98a0213fc66184ff01d2140427385a103910826054930c83932a740e4832f04111aee45a888f1166002c1a5833110f91ade05d92da8a4302b416040e9805e176419280e909fe062c0c786bb0a1a51ba074c32506a600bc2ec863b01d214043428787047a0aec35f92e904da07bc01f9401047650f404783ff24a61c9c69f934504e61adc94d824702421b54290843f0c464e5c05093228f0f176428086ba8ecb0e4495a4095a58e025412080068d7718ec19286850c560ba435d857c8e47073c11c46bb864a062c0c78dd70f0d03a60748325005e176439182bb03de1aec136472399861c8a395c0ab017e4ffa391c0e90b6e335407485b7005e061494d81a7099a03222dbc0270fe10dce5d58407178d03a6192802f0bb218ec07486850c5615f4174c1570316063c03a8dd701de1434026803f056f0e0c01642658822155c1c1857c81d3139c2ec802f064a1afc2d082b706ce0cac1328b4b06e60ba48bf80e917262e22132c265041316dc54c8cc117e2082454d45b78e461d945b242b799860ada1b9ca9919ce45fc5f88209a5922fb45e8822d04110ba62548a7719cd0ade01782b70bb20c9435f84e704cb2ab46558ba104ca2fd215bc5d9005e0c9435f85a106a616dc16884cd056e177c302836906563e04963871105ca0d2c65f901527f60e549b2837318f90ade2ec802f064a1afc27382e9099a0adc9368b6525a21caa15bc72306560da428d82b68e470a8428492ee856f0adc1b0860f046e47bc5c88c8a8d87005c01590688b6f176401783250d7e139c2d082e909ce1c8c5698cc1028a29dc837818485d30ba436185b695a71c8c5cf8cc10faa29dc972925e8e472d94391876581d22ad45f047238e4614241998ad28e470ccc57140c981923eec70586ed826a3e2a35fc2bb04e103262e480c91c4d172609781311ca90dce34981e5286d09965fe8b710eca2f92104c4070b9103861899106805f00bc19285d90c76038428086850c5608242be8049088600fc13283730bca14041928361048e12041348c9b0526375c97b818926da125c356842b8c06152a132c02f01c20824221802f0c76176419285010d0a00fc315857d009209941b9d1070e464dba132c02f0c76176419285010d0a054c038803f0c5615f41d185e50b420d4c1b0824726ea120411e808104d2326c1b98d171bae4bdc2f3936d0a3e0f2c13b86ed26450826017863b0bb20c9407085010d0a1afc13282090e462fea104c02f0c76176419285010d0a178c293940b000e01bc316835302be0d849fa82470bce4aec9ba8059039610ac0bb941506264db416883390d5a070c37e86f927361c2c104842d28b52fee023910726dd1afe017863b0bb2) (ReplayFast.packedGroup 6 0xd8c7e883791fb905b61e893ed0b76031c03583530a4e37cc7ce805500620f747d1853f1f4a066421e81c30df61be4365870b00fe08f489382fb1f320a0c13f8f9106f23e4a034c58f02da0f44034825302be058c2af816b0c7a160417d81351ee90bee0d687eb024e0b9c17b82f305f60054014943f0ade0eba626c199032a3e322c7c06904a6058c0b58df30b03057c2b9c1a925b1025e27e80968553090413a82a880d313f4034816d02be058c12984970a8a14ac2c7835d0b0215cc7194a6f8af207ea2b9c1630ae60f74856458f89fa057c31e806902c6157c0ac43b786be183204bc545012e1272129c06904a60b86307836a84a7057c0b1855f00d213f431e836309fa0edc2a2863d00d205b424b83d127da094c0af81630abe05ac1a992c307a24fb424b8489097a18f466b82e114de3132170c3130b660b84176858f0c6d29be2ba80eb14de09e402d8197018e01ac3858d1f0e5237c4032879c9a3f065c09a8df905a6501c9964cd7a58601d41e893ed001613f431e8d2d075215e42b78603062650ac31b82ed189a065c2ba805b14de03ac063806b19ae4c8c1228f79026a37da626ce01026a3e0a537c43d1ff638322bacc4d1c09094e0af81630abe05ac063807b00d63e946f98d1f1f3a066421e805500ca094c385872906c61e747ca425384f20a0c13f8f951f223e4c1298c10876f05b41e8806902d6058c0af84fd0a7e0edc24e93ed012e3e746f983dd1f450ede0af852b02be058c0b680690a7e0f441db804d0aea04dc0a0810f01da38422bac7e121750ede02683b7021e03b42ba4601875e00a408745758aea04d409b8e3e8aeb384480f83dd20350d8e1b1860c8abf08cc0b243eb87d64fb20b6c4fd02da125c2a2804d02be14ac0b1815f021e03b40dac55f036915ce0af8ff28abf050409b8e10836b38fc09a901e82db05ac27e863d0b76157c29b84bb02da491c300416d80d2157c29b853f097612940da85cb02da176c66085731ad615d457b460180fa299a2bac6451581157e0b5816302be13f42448545012e37cc0a08fa2836b05ac0b1815f09fa15d425e92870a8a12741fb8097224d01a627e863d0a9612ec25e849700d2157c0da85758bb601f453641b589fa152c2a38917092e18f425d84bd00d2157c0b1816b23124b0c063806b06a606d45378e051c12016c21886010c16383c6fe807d04f64c8a2afc16b0b76152c2a3891702c6057c34292470abe15d48c44a6f826a40bc1ed8f848abf05ac0b18a6d23060b2c1b1873126f60c84120917e80d305ac27e854b092e16ec25e8547122e18f48c080690d0a157c0af857583564b622b9c07d14dd157e0b58163018e01ec03583531f3a3e847cb805b08620d8c1ae8f951a3e09e40cb8207289a3a3c19b4069a30213f42a584970912151c0b5816d02c6057c03d863d0aea145c8c59183036a16ec48b8f9d1f4237cc893941f07ee009c01480f7067a195417586371cd2347c7c885730abe3e7c141857f00d115d62e58395217e184c16587370ebe15d42b28bbea17f172c27e90bf0a9543d600a90f4a317146496c51899f3a3e841ed8df2a30728ac9618f96a30305ac9e9517f9f2a4b0c07543f7835e4ce2075c0eb07ee37f2893cf75026a37ca88ec06f00da3c4287ac029075d436e015802927b9435e4ab89330402269a148c1d50522083a859cf5b042a03e405d812ca15f085405d93388713112c1c481fc8127024c689857ca1470e0c91d509f80ae016416e41878bb6061a845c299042941e60838d949fe705ac0b18ff30a5642ca837d3730c26360a832c10909f2353a822c0cf215e019a0fdc04f03f52d2e27e8b4aa07f484424d503586760daa80ac32328dd404e27d8caa9eff174c5fb409b80aa026a7add29304253d3603b807304ce20da472c43d1e990ef621b8377077916061f587e081cb03940c9815081d704ec09a8f7e81733d6c4728581062e03ac7ad88e50b0202e405a83131e8714746b545818b0212dc33187d50e663d0a806c33d06253b4e09a903e91d7459c16991ba91970cac970411f89e607a42e987c481d73b4c08f84a501d6040494588ea81d702e405a8523119603aa769c11f11ca3b4c9fb8ff78036004425f81149da7047c76988e481d701748228ff701d53fee09a8f8c9fef04c409d90349da719a48354e8f85a20c4a08fced3023e02e405a8523119601747474ed39da623947adc00b2115047e47585811196047c4728641020212dc6c84f55865a0c727a1cebd20d53b4e25b85809d1f420c76e8131202538de279871a9197160447585091195243e2809260890f13e4243490b825e0d62454c7330c321c6c273924e908739d42c38ea48b03210c2c0890f001616c44544907865a0b622c0c00b115216b44838e371216153c32185d30b0138de00585a7115136be2ee803d807a15f26d2c59d266d361e2e693609a7f17349994d1d8cda328a658c5cd1b4931f610d90a2986314c4658869485730ae415980c0985b013492c81109843193434f829b19892fd62648d8c969712ec2a245fd8ca617f43504b41a4ce4d1c3408610967301341d64b098a32151a57fc8fd07852abe616865e955304146c84a9b8bee30c2549c51718512a1e1a0833f0181296e99491f0948706f427a8532914b3fcc755813120c11aee138826f056608ea2c5c0811a39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3a483c10713110636080867b0cfa18f40c68d6090cb02cc28e4321845a0c82413c1e9281d201604082708fdb13e493947978c7a0c9c62547878c7a1df61808305035a50fc093470383d641ba380cc9324f50bc631b859f25260bc237fce6b07ba453237ec01714c90bc614b82f1041d1bee0f4906e8df30ccc32292711a622e7a376c3b309760eba367c0550d9d1b4633b867304d21202367c05700b63882357c19b0326384a2c0c67f0d02062a2bdc1cd0e0d15d685a8abb24dd15ce27f81548a5719fc341826c8843140481f440b808e1f42200c64119d10fa627584710aa20e7c04284070fd90d8e026849a80d30ccc18d403b86c600ec03443b78a0212821b1c16b00d10cde0b581611e1d0bee59d833315710bbe21f8864855b065c06a86dc84a70a5411d42298c96080448341c5888a0f320e1ca870d45046e08d816702c23cb208dcf1902d64242063c0c71de9027604e8ee882073bec7d181631f75031e7da81631f3902767c881631f5101a679481611e2900ee0b3908c80030d4c27e85270c7a031c0348001092e040c65c822b00760c9434281c5055208a41b082e10236091436786d10dfe1cbc0e1809d055908a60008497020613f401d8cb90c7a0c942a5822b06c60da20e2c04d0bb607120fdc21d208d07162bd81fb005636ea01dc001092e040c65c84fd00d20d4c293863d038a08f492385dd00761e64154403b818e00ec03f86cf0dfe070c0c88193023206d20e2c001092e040c0e28229055108ae115907c838b071408184fd0002125c2a2854b00d2149c31e83530076094c1218cb9009a0d8c08780270f0e08ac7434253818e2014403807f15761b3c37f81c3032e065470e814120cd07160e2810309fa000424b854b00d20b8411482a9048a0fe449f4229845200020e2c001092e040c27e854b0a8a01a431e83d104a64fb40e242e185c2050409a905485c30bec70c4253997201341b183b7021e14ac01381b504561e1c74383191d4107160e285450a4e094a154c2e102823b4a129c04d018e0d4c295810f036a009c0c981c30df61c04365872f02360bbc11c82a904a507160e2813505f704dc74e425384a6050409a904e85df01942db82e19cda04dc70a425394de3972115c141026a4182114c04d1831075610a821105da4a4a0e2d0551c320f74828416d81e2043a081c4fd0002125c072d4230a89028e192818a8073077411a400189fa000409e80390a9616042a24039800204f4063806900f6072401c852706a604bc0b681d500d6040c29f8917038a4b0c1fb941f004e08a40c981c30df61c0437c92eb0d96028c072807f047a175c851822b1d52106c753422b89da0b4403582e705d6094c7688eb7080208aa129c06b08363b1c75a843104570c64115870b066e3304413422b84e60a0c11a8e70845338e47198e3d00b610c417382eb1c6a38bc0cb828325790716712841b2146388a081c4bb0002031c034807b0392149c1a9812f02da01ac27e863d0a8e4fb40818e290b7e3884515819900b610f40e186fb0df24bac38581c51c2215cc70e827906c603aa0e2ce2901ca10343814103897613f42a393ed0912000406380690072149c1a9816d00d618f420681030326070c37d86f925d61b2c072807f045208ac02d870b038a3a9c26c8eac84573b3426c8ec68453100476a843d1d8d071611e877d04e608ac0e28e9109b23a320e2c235004e077417794208207031c961800102da00e4034806b06a6149c7208e391c76066402d837703861bf437d86f90d9633f403f8273047a040c35781c5045208d471841d589fa12f4943854507ee04f4713416d8276000204bd2892485000603484fd0002152c25d816d012e01ec0e48065125d025e27e8001012e151a0b6c07b039225ba04bce090836428c703400180d201ec0e4800102da13f404b81350a7e0de40a08f8a82db102c27e80978a8a12ec4b7400188b2031c03d81c900d20d4c1ca84fd0a4e18f400092c3012e129425e853f02da31340e181d50df238343cb843d0a26265c32083e90cc107560b6803100b64b0c2dd80c700d60d4c0e186fb0df21b2c03f823d026a3e3421e85730e16094c7c1416da5860f449f6857480030f449f680c700f60724034835309fa149c31e816d0326070c37d86f90d961e5c0008e05006201fc2eb81d50a8a402425284bd081a400c21c82e083ab14fc0a0900680030d4c06380690a4e18f40b6819303861bec3658c6325d6075419582fb0002102e29f837919ad0006706840d087a381c1bb84d9081605440008421156a01fa17dc1d506a6031c03485270c7a13f40b6819303861be43cb86fb0d960f442dd807b039200c41ee807f0dda151425e840d026a0bec2eb81931f1a3e1c21e82e08ddb0f7429f858186f203220eac0690c7a05b42c081d50a7e335c1ee86ec99af382c2c7c1371be11606034863d02da07541bcc4fd0a7e06bc24e8477024d075602d8353018e01a4293819303861bec36586f90b7601ec0e4806b09fa18f42a284a5097a10340ea8e0d1ff2403c018843700fe1c2c11e825283ab016c1a980c70326070c37c85bb00d610f4385827306f23804141828704fe37e47078dfb03aa10121bcc40d06a6031c0c981c30df21e5c37d86cb006201fc11e85d704a63fd4170c4d908422684660851084a709e4141827f05c2) (ReplayFast.packedGroup 6 0xdde1bb83bd841e3ba46718ef11ba608747778be31dd90dde4118eeb01ea3b8c1bb8ef508a2112c2298efd1dee3bfc26c85bd144d0dde1e78ef9041e3ba428988231dd610b402c80f51dc601b413983771dfe11542278efd1dee067c6d2934d26920ef21bbc1cb085a03d477182730066161c38a87b50ed6067c3c98efd06ee113477b43cf8a26208c775842d015a338c778820f1dd203d47718273004211141e784471dea3bfc77e8587033e1ed2289ce911df2144c77247938f26374a671c0f51dc6009c11d8cdf86323baa107cdc7041d10160c89338841f009c107427399c609cc013820f19c6101477f828719bd36961ed8dd2880b338c13980270809338e774827d1dd609cc411c02704751d9e0cc8e3c8e5b0fcc41143ed8322049a103c28f260106466e981911d063be43968ef5017a0f941f083ed1df506467418ef903221cb471841919ba63b940c8806d1dc6069c3b341919b4a3ba41038eff1cd2081c77f8e831df23a446718da51dd20644a40821d1cb93a4606a8ee499c7374c2bf872d1dea3a0c77c80bd1d220f24654838119c63bda748c3bf0e5a0fd477a472d9d063be46d28ee900b206443968ee1035a069c0d78ef11dc63bf4772828300da03546e983db1c793a3e1e981be9d07374c10386031dfd0fb61f68ef283bb077411d4e7187e20712717c0d31dc936963e180bb1ce23bba66fcda51de11f0e7728dd30ecf04d4770472d9d06374a289c0d30c1e3bb2288c8e50a261cb43b34207840e0efe77d81411dc9081e77280bb026a3b8477782071ce23ba2103c0bd19be04d47708eef0cd23a3c77a80cd032201540d68ef1050e069c771806d040e1cb49a69349035e3bf434787c30a220f441fd8e2f077d144677e8ee3032202f426585270a2213649bb8ef69d1f0fd41f69245099613241c58e8d89fa12823e1c57f0b0e1f0c77a4cdf88823a3477e81af19bd39c61758e709d1b10fc21a843b1dea3be477b83f10da53a167708e83826a3b92738c20f004e5082734c2771cbb18147764e4181ee50e271ec4332461065e0cb82790e1538c621784351dea3bdc77f8591071133261c38cc89c5f0dc477940d181a2019a6e3c2eb1ddd36961728eee8f6b01bc3da4d9b843a374a63fcc7f0639364e1f7837a878f030454d83c7185136066c08ec107b647ea6c0c3d307ae3b626bfc4b1096e2e3201dc03b1b352bce1978a1085f70bec1968af295e32bc41968b34956f0cbc1998ab69a270cbc17d4c93a1da392409c902694834d0c5204c87827204fc0a08f7698db34546868425189d317662e8243047e3c1a62ecf03048240e25fac105020e2502386d0591d451b366718ffe8d871b0c805841f1df11b0e21284151ded09fe13f911b04f2447a13fc27504fe44aa1b7c0d306dd076601581d90d860eca2cec4531b4a167401581fc818b390431c82bb062e03121e0cc931b8503160628e2f0c7a0aec98e8ce502763972062c70d01a203142ed867d18da00d431c82bb047a0c5c62e8bf500fe1b349a4938b00ce086c69386051a26165c6c9857f1b0210d41e04bf58c72057c718470d8c720aec18b8e68818b31b431d86390c7a08f41e8860f0c0a16cc2bf8bf518ce371c0628d390b2e1c166d886cb87ae38f2062c0c507a200d431d863d0436071c799870d0d961c1403f81ed02be04141cc83ab0226321a5fac63907a218f415d83e5062e2fd2636ce83057631747428e831ce2093c63682bb1d1a109431c8d7e9d0b3a0c738824f18da18ec31e8e851d060aec7478c5d8c720c5c62e4e8f9d0639c41278c6d0c720aec7478d85083e35fe18b8d7e9b0b18e418b8d849d1f18e47b383171b113a3631d863d1d0b013c1d94117809a045a738c2bb1ce13a0e15d825d1ce318e47414e2f8c720aec18b8e411c5e03b46528e6b826a3392734c60f1b1138be72082bb0c7238ba644c6391911397631c83171901390615d8e3a9c7f114c0fe4d139a2e344c1374e3d875636a271dc639062e308a636c02b003231b271cc7cf099236aa630c3ab18c11f3e02487ce9c6b18ec31e83aa9c6318f40898e2f862e339409d8c808bdb0a042f64985820e2612494ce2f038206ec4944e2f93d206e44994b1d95c20cb458e4d35937227aa426c01700560ec241bc5cf22e91fb608487ec900701cc03a8185100620dc69a884c9c53484c935920e8d4f08b4039807700ea01f40a58f1082071a9c081481789f613dc40b4e2789764eea712c4ff1a61388e27e84bb191923ce27684f311e52afe0398077157d1e4620385cf0f221372710c4f520553866871813520ad383e0988fe89afb35f47c741679e46421c0b38fa69c1b059c7924ddfa7960b22063cf1b018d35260398077120b377c4828ddb047e3782482c2410486397a43cc0b1015e20241a3482f920a21e46a4882e9c0f009400983ae9c0b07a47314dfb909a08b47a64ddf9bbe39741228e848f471e8c16642c7805600a41634df38bb628926f8c5cf09f61c6a6ddc5cd266135b66d98cb09ac319bc37d4d318cda1a12696c26f01b24bc268fc4f50e352aee31d8aba99af18e431e84c899270f6c6da4c638ba641ba626c0d1019e35b2625c64526e5306691591ad15292cee97e8a14957709740fa47038baa1c0a55cc3e307ca36a2557c54f1a6d29be2e6907494cb06c42a249178c8a2aba3e7c63b0c7a)) (q (ReplayFast.packedGroup 6 0x66e70881930336408a708d18f20311abe3578e2d032a3842707ce0f1d4121a603b88689f27153c0f485689f2314245ac4f8fa81a19727c6d41f06113e2e56584b115bd3e1e96b81849f0b01bc13a934c9f074f2c1124f79a53e2d5c25a8bb4889b06ac226929b00524ad25fbd21f154617445fb4f7783d248dc88b4f75864e265a7b4c5d303d24e0a6a1c54f1a853d4e1a185fc9e9725ac0e089aa8d2b191c2848694997b32f41ac4f418e663c92799c1bb020a0b2c9938f2d896a4832794c6a30eea14145214f0f865e3c3a792c7a10eaa070494088cb0a653c8e9a582ca9e3f08744524e019c0204e47c14f1b990e04f42c74f1980e6099a78ac29b06993c3e1ac93e3173d3c1e1088d170516099a782c021021d3c0e0dc8c871be923f62918ec2853b1d3414e44df8296137c1654721880a0a5c390416f89de23f40b74d4d9a9a3b3a483c105120d3bfe196871c956f041455b4ee98fca4dec5b24deb837a47c2678d21519e12bc63198cfc956f06e452d496992d22cb40dc89a88ff705848f8462f956e2bc2141c6290c4218bc31a81dc8113175c2e985cf0112108c20c8f531ed237ac7a58f4105061fea75ac6450c822b82635c5d31d691cbe0e08c6a8bdb1404397443b887617b2125c5d10495162e192858a8fff02ec3ff417389f205ca65dc4fd19753a3e30f8ee88fcf10c474742f785ee1f9a04ad2e90129061e15d818690cb02bc43246bf8bb61afa77ec06b22393bee06d87c89b333664929803e8f6f13f43db4c9b8bb6326a35dc3230d753be62ed85889def176483442e98cee0ba23ffc33f2615100e20187fe8b9304cc2e44ef58c8247aa35fc3230d7d3bce6e3938c9de3173478f4eef89f24122776c38107161282295c1f503f2073c2954ebf80964a1217ec02928420bd417e838c870701241c183ae86bf0d7c34247218c4e1c826c0c1a50d1e51f21dec3bd1b020f741ec83d51d7d0ef61de8eed07c60f7c7644eeda3ea0f9475d43bd877a47da775d10b23913ba631286330c561e4a1dcc10d02160ee2772c297042925a60dd81c112d11c06279839f09521c02635d1f127c631aa771cbe304e13b862ed87969dab17c44194c318a1230c2769c5db05762f8c35f400d838212ac0064cbb897a12722f5c4bd024e03b407c85368b0b17ac2c2849c813f13fc1928cbb013d3b4627f854a9d6f040497c4eb589ee4562443c4f7110d3a4631d8fb69a030cb418e81611a013a16352860706d13a0e33491069cd3176c9234e5d8a9e174c9208d42995f18f465743bd877a48121e7c323079d121e08484869c3338647504e3da1e2418c09a8eae9c6317342ea8a608abb157411d4e2f84a6099a6e9c4c708ca132268fc5d71a3d371e25c84b11685369698c931516e9366e24b925698bb01bc979407b80f631747824d938b6e1aaa6bac2c7071934461678d570dd133f61818305052e0642671d0d1208604d473a4cdf852e085a65ed27f05b1324e0f487c498ef07ac6ba4c6b896e31aa623c1450641301693381ec97c707d40fc85db283521ee14d81b10d3a2f8c602887b064a1436286818e90f70a6c0d8887a988b1a7422a8f80980b028c1a64be389fe1c425e4c593211517ee32985170bf61a7a582c64326e501ee03d8c5d206e09148254a2780f6090415b4985871a4912452cd11114a0e5c4fe48a5873e3442433c1051309208e43386a28fcf06b414b83468f870cb41998b048f6b174c2e78bf88f5f31dc1e147ad808a1f9a3c9c38d07951cbe5e489990b9e139c4624715865e2aca384c50919791bbe2eb8a908a2707a428982ce8d8b1b143778e470436433a377c21f04323912362d0c71c86087486245998bb63012291c643174e148c2d08ba48a47284c37d85cd1751144e6ab8568889700a400c810e887f041c082897e886f10dc25884b716e910de5da84ab16f90b5e16b88a4880b189c31a830287db42042a99190879f0aec1b243bf9dba3b7c3478eb8877b36041f08eca86ef08ac649430189f2042487c42af8bba15f214ac0d3257d01a611680688513132c24e4273a6de0612107c1b10a45081e3198625060107f60898a2a83db0c941b441c78fa200647b3403380661f0a068c59119d900d610d81c7006a03440f687090d890646949821081eb0e046c9403380660fb206ec0dd040d00ce6e980331d09030e34e82d48067030c0198eff01ea3b8c14d8ef1052a337a019c0f51dc6030c0198eed051a3bc41448cde806700cc7748eef05d61012019cd9b005200cc21a843f1df21cb477a403380b238bc0fe80c301ea3b8c03680f901ee09cc01493bf0e5e4b3c0198ef10f3a3b92019c0bf05263bac0e5803303223bd20fec0f50a263b8a0c8cc47188a0642061c0f901ee00a46238c4506ee030c1df41918b2a07f2061c2af1dfe0ef4010801b03220ddc06080c319c63bc41078ee901ea3b8c1398587087e112a157c2af06ee338c77880f901ee00a46238c451f0215fc2cc8ef5079e0ef4010801b03220ddc06080c319c63bc41078ee901ea3b8c13984370897112c289c1931dc9112e03687af05a21faa157c3bd0042006c0c883770182030c6718ef1041e3ba402c80f51dc601b41398029004e1a7477e819f256a3bdc21c8cfd277e1ca4967823b1dd61bbc168834706a6499c1578eec877f3bd43d683f5077e374a1e7d2b51ded) (q (ReplayFast.packedGroup 6 0x21c04a4837829620da7e5c46108d203027e2c1af26c53f061a180c096d3173c2e98b689f4f417c09a8ea89f2b09a47ca826c9f0f00540418f8686c70d8c24e4f9fa0e61c6a4c2c4b916b1111622289849ea706c4060445f9ea6117a7c9cd6b08aa20ca26fc4ef09bd1d5e16487570a0d117e27f8ed10a8a146422f4f63867603027b0c8eb0c6d25c627d84ed12e13d762758471228a0b2a7a0c4f722112b26195901495632d342848b4e813f222c04f86908f872b243e18ab095930cb41978ac89e4b0c2c19e88330c0a0daa215c42b24dd05be082814b037605ba78dcb511d8727dc6dd8b54921f18f44874ebf9e820b2a639c55118e501ee03d8139120934fe3d487511a7d119e0a5846692e713ec27989729c870aa472190cd02724082721c2a91c853a7674e8ebf083610547ae4ebfa37e10947b04e9d9ec6473c20f91c090f30cf443c8a869cb34b5c94d8e578a321a8a720c501093a128c23a83af0092063a70ac1ed201a0db2709c5170a3237f619f88be9bc70e547d44d658e363c926abc3951fe60b2a698ccc703110b1e163898499a714641b48cc9857e3322666c6070d49332642b8a9b26ad051e3488ed10a32051a64ec0d90115317e6ab8f928017002c7cf4869801621a262dc00b1d7d0ee600583b8813f002c04f4c058016301261ac00b1991037600580dc878f002c1e34c178016317a0e1c00b038515d600585748843002c21042b980160ae2543c00b150d2d060058b409537002c54d4079801601e23dbc00b0f6d2dae00593e89233002c61a48eb801650aa45fc00b275d228e00593469127002c66648818016316a436c00b12310ac600582b0828f002c0a348578016499a060c00b0181117e005845e805b002c016484f8016484241ec4f725d9204e35a92210115203600586550d460d1461a41258372041409247018d662bdc3ae86132021021627b839f0e02184c30a88bf01091db6635927a880712c4201470780162a4c48c8e568a5b101c7d3440398d6378a170c32306d9045e0848117006507de1d48dc90941055e5a4839f16d504467208126817313f4264400b801620f2053c1011d8501868e591670b0e477a02fc5d327010046192836c8017002c00888a280bb0c8c748401f8b9e359200ec219182d006e7248ead0a5a3aa2008c0b900c2055c02f801b0576176c00887070806491c02e86c4802301842d68323014e004427f92f11da5006e2d682e108ca13f427f876d0022007c1d9801d03ee006c088881310da3f147e5842500650b8640682e10022006c087801d03e601840ab85ad0c1621b4713881318f230447e142e18022006c406810f003a07cc2d6886d05c2389c409480d80c2029c00d80111c4e04549b781c880bb017c02e80eb101a327410e8c06901b04d40978c028e0f0184191815700220074360901c8ae7041476142e180be3efc6fb821d1f810b067e88dfd04363f0205bc63d016b13f4698406180c24fcc05a82c1109e0b8473688eb016e3a72170c2e1109e087405b8ff485c30b0484c41fb9c2e086470a40b5803a02d400881f903f60182160c0b500c2017400e82e105823c6c70942e1816e213c02f805d0d8a0b840a081370552086470b42c18e0e07ee2d78316816f02e405a860f0b5a389c9ca40b58172002c4498157016a029c00d8011016e07ec062860f023a20342a581b909fa15cc97881111c26040a0fdc1fb1c7602dc0ab811d19a507ee05b884f00c2055c00d801d058207ec09888571fea3f9ca38870711020c5a42bc0b7109e055c02f801b11d6087488c8d3d1fb2176c72c918d28e107ee02f805d03f64152160c84f0582087487942c18272050402e9024816f213c44980b7014e0174160885705460b847239025027243827fac84f00be3fd409c91330436456a7fac05f00ba40e410d90409e4724145c8813900f53c0e2ee8796909f3c0c791884e9c2701746438e13026637d2791c5b1284d334e449805d003600446694c8b865a322c9074f03a7920182669ccd3021e041478180c891d7017c10f82191d01231e1938268916b173c9e748ab8a9e144a440c3270bba4f42380c5d30e0108ae2e98aae80c3017400d801100c211ec455406180ba006c00888ab00c24fdc449805d11d60b5c0808f2300ba0b5c080822b0596017c02e87330eaa0d64440832b05fd01869fb8061118e22d4475c4bb017122d602e8376915b23ac83048ab822a28aa41dc49727b5018602f800b116a20ec0308011003a16942d588ad03f222ac80381e90c0a3fe265acff5227122d645a93b124663fdc83548b5912602dc05a85b120060d3c80585a5196a0cc445a4cb58016017c4568cb51075402e2d8902ca013193c335500780be511a801c0b9246612f4829906a9ff73a548388e9c9ff344e488a8ff58b0e450a7f9c10109453f7610f8e809c4f13f47134fbb8c8619144ee428385260a0a7dbc3f70fd63312667c66f199d3ea628084a29f4f32c4653cca71b0d35f61168be682cf059c6be416b8b7a46820b3c16702d605847864091812200fa7d2c23f1e750d4634f83509e3b01ac0388f1c9f4712ec7d0c4fd09453e7e90884a09f3b1a842924f998952285221ac431086a10bc9014f97892248d208bc6ab022e15f27cac04703f138b627991949c2311ac30842ed85da18da5efc5d317bd08c60e5827d0461) (ReplayFast.packedGroup 6 0x14041938315205908a600784b90c8a3c6c1148272862b18f4797811d16960d24207803e84e7003c25b8b1284532c540f1c65f0faa154467486e3072a08a2007c00f15ba078c00786450cba1f5439990870595078e0f1847d0c8a19743ef875b0fa61cf43ea87450e66003c1648315065a09ca18acc8b1391078e23e86450cba1f743ba87d50e66003c32d8e9903c60c5470685ad1e7e2e3ca0e8b4683c7191432e87d50e6611f474c800f0cb60c540f18b97222e28320f1c5db0c8a19743ea8733064e1f4c39e8f2f03c6160c139911706622fe22c1ca47146248f451c447d8c8a19743ea8733001e27bc23e924314c111f600786450cba1f54399865b08fa2ccc79f8e99161511f600789ef0c8a19743ea8733222d11ce082847d059d003e239800f0b9e160c33187d50e660b240f28a4c8b07198c3eb938113ad11ce00784730b0632ac33187d712a9160e33187d51be2256a23ec21f028511ce2e7865b001e11cc18a8e0d1e7e2b346554473801e196c18a84730b0611f441e8ace8b07196c18a800f08e6176c33187d5064e078c2e786fb1c6e2b9a239c6630faa1eac4ed85cd0e364dac2798c6b13a227644e984bb08e511f62a885cd03d2236a139c64505921ae410c90c2845311bc3e5400f801e08a4322865d0fa61cf43ea8733059619146c7812f1e0108a6322865d0faa1ccc846400f8c8a19743ea87331922003c503865b062a3834322865d0fa61cf43ea87450e6616842d6827308fa160c2648229227e4c3c15191671042468a2c1ce990b0626f223ec65b001e0c545038e0d14ad09ce32d800f062a281c70685a10c8a19743e9873d0faa1ccc52b8273248608a61148a8084e7281c007865b062a38342d089ed0aa613fc322865d0faa1ccc165847d02020ea41398a2a9dcf2084845861094af191432e87d50e6627949218a569c1b18ec2da811c940f312c0078e0d0b5a196c18a84cd227e003c2d085c50426459c9878a071dcd3d56086810b182d383600785ad0cb614042d085d91c1a0c547aa913f1f924c3c8b38fd190420854845872a9f93191432e87d50e661f4c4f6855321a63fe41654f55801e16b47e84f3f864e34062808d00989707846254e0d8cb6003c70684e71dcf191479f4e0d864e34062d6902c9913087470640e7843a466a007c0e7001e3224322865d0faa1ccc16587451a022642644cc89001e19142e7904b15ed363e19682da9913003c07386450cba1f543998c891b1e490c53f4d8f81ce003c64486450cba1f543a2858313893226322865d0faa1ccc16587d30e7a196c18a8f2f09a63f247739192808713d4655400f81ce191432e87d50f561ba465887b90b9a1f4c39e87450e662bdc021800e89a70c9c2ed81e288fb1ccc99744739912363c08e43758faa1eac37481e913c9078e2da8cae81cf2c546dd89e48087173490987d30c8a11f457b400f808632542a886450596078c898909f06ea039c007847309a63d525c3d381170d29c62c18a7084e74ce466393c3015209ca4aac4fb27022552846c8c112c5422646089909e5f19b4770496792ce06e47978b2a9f2f0e2c24d4085895202120ecc1cd03b10e161c28f9685d319d41744f1d80da3c721f6c5e107d91c26274870899370c8c64d4a27853e289a0cbc0d3032d076600b81d88a2310f4288479189da1e42177c28505dd325e27b8c969a634f0c698496792ce07044d250678b9a32c4833839509ce128a843c105132941f62ed8caea0eb13cc8f650718f0a32aa59cc637070e124459c506b91e632aa23ec55119d211f430c506996b212b45bf499f89f613b44cf506799564f3c25b9294a07313ec81c50638d664f3c3ae86130c8a159456c505f896e2eba82cc4fb135d281e27b84f3140d14dea1093c308ee14da82ac7eb06cd414e32289d4a05713ec8154fd989f63f62828c4fb09ee261a7ecc4f71fb1413e223844906a141163228ad89c1b09dc82243a7874e012c2514d13a45e2eba07fc6310c66189407f81af035a1a8a577c6450c862bba480c5cf17cd0cde19185db1202061a17dcd1305f5027604e83371c1a4222825c4f709da2e0a669c69d19a538a63218e28a09312c45cd4ad195d212a456850478b9e24da4adc5cf12b5119e2388466a087176431d9260a083490c52e4acd89e613dc566503f86260d924abc4fb12ad262e27d84f71315258627b89609b0311046c04e319c624414599495789e6255a81cc4f31351254627b84fb12a124d627d89349c53191456d49ed947e27744e38e2913d940de48082689f032a1c7c0502d9a3a00ba535c5d70b9e29aa623cd910cc204043ea81890e8a311a136c0db04d940ae276899ca04f07948604e29845a38a2773c649025e3b9a539c4f709da29ca71fc3271d212bb671f891b0d3d036606c8aeca04719547c68d6aa0430ae419183689167011c459501f8176044280ec3430bf2373a67ec4ff24c1081e31286330c5618c431d8cfd01da049c05d81ad040d406e05587c89f333e64501501986ba1a12103c5590422081a49fc5d7127d3c560d48f1492032404136500f85160752805d26301e1395e32a83451cad401e2588b76a007173c20390949ff311bc9a74a439486232c93c4ff78ba638da7fac3451f953fce68b8d0504d11016202819091df23bc0514fd989da25fa769c3231da53f4632d84ca812b)))) (q (q (ReplayFast.packedGroup 6 0x2a1c1b54069910613f4007865b062616d42ec863b101212947048e290cba1f5439987451d923f6c76f82cb020a249449d892700d224da76fced90a7e118c301846b150e1a9276cc61116122ca2764cf5b0cb20854845833f0c2214fc3524ac5a5be2ba42598ac486231f5c9c087d51be20c4438d4ebd8d0609c24a0d24312813ad62d6929e9d2f12249da46bb8d76406c11d4e938b5a00ba579c08b285e204a4f1caf313c53a1e32093cf138b174c2eb89c4917722ec89a4e858c060ef273fc073140e2e447a642ef92520bba594c605165139ee32a8f8d1eb1397672e86369cdb1f1c1844e5d83be213a725c3451f81391e05e92b480872e4450380429c6f1a0430884650b6508c69ae82309c1b281c7064e0f8d6a152a706cb911e9a26f44dd886d1ed93826318857d091250426cec449088e1a9269fc2ab1cf6086474b4b298c06037c54d47079a7e1ba234dc5db0d361a743834ab5967a101c5934a21845a2ad46ce8b28862b176c18a49e989e62882042c9eb13d202144f14ad195a232aa6f6c5f11bd937de2e78f7e9bdb169c9ff45fd867e17f2568cad1279d376627d84ed134108ae1cf822a963b0cfc1a08fcb230d248656f864b178523fe25b8a1490eb3e6450e418f831e2c740c447af89de1eba0abcb4f02ad20ae32a8303283e1a8a353c921105621d435388fe99bf12f4919482387ee208a371d02f20b9085e10b8cdf0dc536be3d6854a9b1f3cd42a34d8b829e4b1c3504d57a5b206a40d586a281d703ac7d68e4702624092696c1310065342e8898edf026a4212653c3871bc9322e27d8e5c91c3174c4704c7389722d42635c64317712b46321864515a12c760248b1c852b110414a4b998ba619c2597cb2f1e9523862eb8aa485df3954870911321aa440c87d88e107ae0bba5c7cb6f080e2d825c6cb8d028204dc70e4b8d9c9604e48144b87a8420b5a58ecb1d031d2d1e7248b4721c92c769b780a925351c5658e83330e292d2e2e98b4a96cf34b41344b4f87320e5c5cc4b4b8bae29d2439c5d710e52cbe0dd81b9165d2d1e1eb90e6962716d431b4a55a82e2f2a430c5d90af9216670790568b7f0e5c5c6416b82d621820cac5790b65064e52a885882cb064c0ca8165258616fa56ac4971859027604e90e892b7256c522411b818e43a41eb811b00662b540b18f9a961742947ff83d720092b9e21e84331d911b3683f8e088d871b0c3668ffc95ab3ecc1eb8fb4956737dc10c8df8876300a41d84043924a270c02189ca8aab15541034ab18a020eaa396c72d0b3d14be2ec85590af9059e5438e84813b059c10d809c87770eec2974a7189fa491a523cec11bda109476c49178a36291a152c2a5122d295e73d83d51cf1295652a8e7f07c645c252ac3e507be39e2297d1cb0a5e3aaa523c9d323b9281e50390b91cda08748994a07a2b63f7488c48b19cda45441ed914e914f46bc10d83e1229521665038e80901f22c442c880f0d4e229a503d17307c245e216dc33f078d05ae0b5821d05b505ae8be816b234927664ec8e8093db467c8ce83d71d25276e285821d13b345cc1eb917693a72ac45a68f9116cd274665386e88d1312941f183dd0a16087c8a445ef8d1217bc1e9861c92ab3bac4aa90931d510eee1dd8ea907b23a921ddc3dd077526064258ced2169256e2038a28922f245c8e14955a07a0f4c7514945817e4de248bceab07ae472a38bc7170449236e6ec8e5491ab13b427d898c907b13cc27684fb1335201627d84ed12891fee27685228f97190c58b47c396ca1fec16546e385321a822b9c5731b5d185e27b8b868b0718c424f44858c2e12122b9c1f1001515361ca854d0af914b603b807304dd11f62ed8d8a86b713cc9e74315957e220440280c0850718a412982830d4100f6341868100790c46279899a85b73a9c75785bd1d0d08a627d92de83c715442b290bd0c31003e0f18add001e12dc25881e30c8a129432d8bb316f614dc32f87d50e66129418882cb02020b5a0f1c00f03c608a425c82738b5a2b02114c22903c62acc4a981b909f62b642e693cf0e3a38a446a8eb48453003c0f1865b1f16003c25281e3097208a42808ac1191a04042e78ad509da49ca114c00f03c6129456c85cd045213b456a4229a0c649cc1ca81011f51078e11481e3001e09cc25886450cbe1f543a28a7084e7003c25881e30452191452a865f0faa1ccc68541e3801e0b6c0f1800f096e12e4589864515fa029c71141e384e613f400784b90452078c5338c7316a1078e13986450cbe1f54114907303c61c6c2768ba483c719140f1427384e6003a16ec39f0a5908a6114800f05ba12c4322857312f90b7616e800f097208a432284a50cbe1f5439983150b5a23044b7431589fa191432f87d50e6642246ab8ce885bb003c25b84b10452191416e857313010b7600786450cbe1f54399827308fa139c2e792de8453003c114831505b90b6e322865f0fa61cf419682db026e245a16ec4b10c8a197c3ef875b0fa61cf43ea873305920b2c099813d05ba0d6c10c8a02862b003c25c86450452197c3ea8733064e18f428083150bba11f471285830f86245c09e82ca8b073af4711447d896e12e45a784a51d7a323218ac00f097209cc18a8f1a84e712dc322865f0faa1ccc3d584a5175e0b2c08090668453003c32d939d001e12dc32d82291626) (q (ReplayFast.packedGroup 6 0x8408781271455030e1d183a90caa2a4c72b84fd203a1764060888111d61ffc2358e1108ee12242a180c31055104e21185ad253e108c23385ad08e61ee4034901d094a172c021863b0cb613f472b80b5040e0ea41d188eb0a8a104c34d87ff062e11dc41544738b9e238a211c6630fbe1d6c3ee87750dd61f5439980690f72195402185ad08e61ee423385cb00d2010c31d865b016a081c18b86551aae0e8c1d485cb04ca173c2118489092e1ffc039803b10491ffe32a866d0c7623ac29cc56f0c6d108e8e8842308323d9477d91d68623198c1889039195511ce2e789690a722fac32184728a7314e45808a4312ed11ce4b489a9165a3a242398a308f73200c2d6898500862e7c3ea87df0eb61d1439985ad10061ffc3dc8ce69007200c40290131331201677a85cf155226ca103c317040d200e77a880311aa339a401c0430cba1f7c3ad87d50e8a1ccc3ffc5cf10061f0c4ca4051862e0142233cfd908ce1ffc2e785ad1c05119e2338663100a1f52233c4f70ffe201c398873b0f161f7c32f86430a462f042338992900f173c7a28994900b25f46f88b7a9007173c58c47ffa79e190c4c98fd516f11e6e05f92968d770aac69f8e66896718c47aa83b680a318c43158af0808716b4028929f00850146034804300a2395c6b5901d094a196c77983b509fa01ee436854a80a3010c94f805100f613f402184a5109101ee32d802f00f61684259407b80864a7c0218051094a4e1c27e8e0f0d7602ec11b8545035e01ea35dc04300a2129427e8089a7721512028c65b1de6010e034808900a2010a044c0890b07196c01742af89fe0c9447740898b42010c15d804300d21aec028c6051065010e2d0865b00a20abc034804306460224259c5dd064609c464d80170a5e4bc477d9434808701a402186bb067a0daa103c861040e00f204ec58310c1010e03480510c76196c2ec8ad3013a1e6c259866d203a0cf432a8d6b1f26355c265851d249208240d7808b008603240ea8211092214ba044c33d06d1010e04480428967176404e879b0cb62bcc259479b846e053c39544b389963bd45c884b2813b176403480510c76196c27e86bb0cda407419e86551066395c11b92d90c06152c70481d50f36152c56a8883013a3b64482880f00ca200a3cdc861094218cc736409d8a96220c56a8ed9100e02747a644b3900a12cc9e746bb9dea19743ea86bb0bae3bd446a93ce8d773bd4402871b09672aa4492405180a201a432d802f067a07b2028c4b300a102369e3941f05fd01462ec865b00a201a426685c504721e6c35d901d1066220c35a808d04220064503837b077a24ac4fa8eef13f51e6e57986bb97222fd488640518cb6249c2ec86bb0afa156402883230f35014613286bb0cb601a42be85590472044c0288015011a13243ff901d1ad6395c1088e0c80a31aec034857d0c661564028901d067a084473d4051822615f42ab855915e60144016881710e6330441746bb8cb61aec493c32504511aee2ec92dd124e0c8c35d8268924f4b74034865b1106249c80e88331cae08d410884c91cfe2ca2493c883185a4b7411c87ff8cb613245c88bf51fce382c7e6821f27a627323dcc4fb097225ba3c0c65b08ff16b47794273867a0d9a034c65b00d209cc00782af864a3402139c27300d2003c32d85c5055e11fc0c342af855e16841398acd14a22b42157c0690cb60abc1938d01001e0abc259c5c519350abe034800f055e0c94259454d8ffe08da259c65b1a0112b64f493ce8953196c749447f9d261ffc11d42af84e61e1415785cf09663382157c2730bb21e1496f87850c8a29dc54c85d70cbe12a454787d508e21e04898854d08fd09ce034865b04520c9400742298bb218ec7128e9280d316b411480691b8d08a600782af030e089c2d0806904e64b4c32e87d50f721ccc2e282cb27ae173c1148a0b0aa6171c2038a0484530aec109865b04510abe2d0806904e64b4c32e87d50e6612b427d82ae895b250449642af8cba29dc9e64273924e12b41578272924f01a415789510b421714109800f0cb624f415d90330452249a49ec069055e25442d0893d0b5a353c0848397129d24f649e87d50cba190c1808958927b1ccc3c08487124e490c49e416788c6059a492c5cf129512ce32d85ad19850abe034800f055e191432e87d50e663d142e2892f204e326c4a142af895a0abc2d6896e855f19147b74293821245147a240698b5a01a2114c3131fb501a600780690cb60382034c0690526168415784b304522494321864512ae2b12492c0970cbd12ce1578925096613cc1578caa896716840348947096613ec57b4925a5f60a4a259c6430c8a2ba2209c5d7270d0abe2eb85cf150508a611484b312e64b7c5254229928e08a4527429380d216847dd8e2d279e01a42d08fbb0cbe1f5414990471a3e173c4e442938bae270a034c4fd001e01a419185dd1d2218b4315826503ee0abc01f8b6725660a4414987c9010e104a034c5a100d2003c32d85d90c7613f440483130b6a0d7c30785470a9614dc1fb84a525724954515453799922c2428c8ccc80d3168403484fd0cb60c4c2da8ca3007a218471481010c62126c2528d9080d3196c189800f0b6a176431d880911060ea42b78069124a14da49dd13f1d56087c8d145378a6e19640b682d6924b13f476c846308d6) (ReplayFast.packedGroup 6 0x9f60e283cd19da2e4a0e5c1cb04fa3172417cfe1266e49ba415c5dd1a2e084404980ab206d15662ee855903de15f2413c44b1e4d1bce32a866d0c7615bc37941d98bb2024c0ec8210904b194442e47918aa61e42259c56f0965205e108930303211bce1d4848907463d8230ac6570c2905d637981749023486c074480f8baa425a139c32304e5201e0f48806860706049548d05060602ec093480783d62722202c6510c72101417f480588963bb2401c027058620aa3ffc10512991b3658586cc8ff70444931812688230e3c20847f59f263d0a3bed2c30f8e06223b3c6310c6a1df2115c4f704551ae61d7849e8d370e6453746178baa07ac79b43ed873e0fb230ad0cb01da0602309c0bb017a17fa2e5c0771e31158e1fa859e856716fc62d40cb819636d20a3c5630566051a2dfc02b1ab9158e44586911c2607b229cc2cb1d6e0c72101d4150406062217bc65b0a720aec17b822e8a731584239c1f501690f3e18983ce8697493405342a180961fd4087422f814e078463140a7814e014481585bf0542339c0538051177e2eec3f293cf0ea2184c11742a180a2029c2e78bba852b058416540a78ba6029c14a84ed0a46267c32f8ce90aa214e214ac5d30df64f3c30a8a1b125e20dc50940a79fb216fc2e9906f0df6029c256839f0ac64f3c3f28751141a08be30a86550a46101c84d9226814f02d411785cb09f6029c4ca8fe519d108be2e984730df6172c38184fb09ee41444c58811102a1904728832f1e1e08bc150834b0d72066414a44738ba62584673896d161e11cc59f4601820a24b2053c395073220f44b887fb014e3e8a2e5c5d30df6339c50f45bf816a003a256d3cf0c2634da1f6c39916890a0e24e83630c02126a0edc1db05050d6e336890e814b02948104337864e390211bc2871b01081e15d833683bf0cf481141479116051a0a2c64707d9032e1eb8daa816b051405a80cb02cf20cc19e860503d9032e0288145016a196c06585db057634ec2c5820706820cfc54d83c7163a194c2d940cb82ce0144065814503be01440b385f9046e41cc2f885f715de4ddc1ad41df82ce01440ef80cba0e6032c82984ac83bf01440a281670b7e4b1c839904503be36dc207835b86b6306454a8bcd17ce35f46a945bfa0e61b6c350863f03be0a1637d84ac83bf41cc30b84f320be30647c74167828a02d44458167067a3e4c72b8c0482cf01440a280b50cb6077c445832519a6059a0efc88b03be0d0419281670a2e0c4c451416791160c946d1846b02cd077e36d869a816b02d40a281df04530cf480a41df8cb6038405a40cba0e61bea05ac145016a16fc06581eb03d226fa065ced521522c145e040b5816a16fc0288229138a38b438192df136d02d640481450cb6172c05a85bf137e07ac9478b05147d02d640481450cb6172c2df81e910121ffc0a2865b00a20d0440485b3019617dc42b83130169032e23283d11dca0d0440481df193a0d8442b911521923cec8a1913d0a2e0164142806b01961d9c8a041df9c6e0c4c0ef47ff8cb60514028869b0c0a1ee6189836a8d371a9428b851910ae38dc81f461795de4f3a2e5c5fd0bf61b6c6db85f1068221b41898b408b7f014450b8a7f24861cc49bd899117762e940a583208b0712946f14145828a287c0288bbf0f6a1bea29cc7d50fa60e544544473821236cc80b4423987635c410f8d18828b05140c38227173e1f543a28ac906350ed625b8bb285ef0c4c008414580a2051417b88e10e061bec4e642f7828a0ed4028842326d2209c17b89c288474da45cf87d50f56209c71389bb26d627221dac14500a208a4239414580a20ed451e84230a7214041928aa503ca23845fc9243045a1cdc3bd8417028a4cec1264539973613dc5cd9049225d108e02883b520b226bc47088c4876b01445cf87d50e6614e42c183b500a2108c5cf87d50e6619047138501064a014492189fd0972311c51c4423973e1f5439984228b0714e45cf87d50e6619042c193cf248624d22c1d243138914e65cf87d720e64e0454543b5a4860ed2211d243084512a660c82c888e727145cf87d508464da44de846789ee1c6a211ca0909ee3a1a1daca2d05ef13cc74342298ba61bea103c325207d077e1b28ee51fb5030e1cc85be816b3f6c10a8bc9052e38dc1b24069930607ac5fa40518b42010e2d680c30cda014405a80430cb601a41938ee11c7e171426683171df2060ca0940698bb2014405a865b040e3404034857d007a12cc08088f310e649ca034c0690186081c028901d046e4a7c32d8043062e0ea41d180c300a202d403486550cda18ec11488eb09962dac2b7802703be2ce441582f705ad08a6439906a840f014432d8cc30cc6108c32d8cc30b9e41c2061c583016901462d680c300d2395c32a80b5203a014425283b508cd014605a80c300d2196c02180510cc61f543a28229040e407427f866d1c7e395c18b8473004600844478211256e3f6c1958dfb063511ce1d183a90caa40743368e570c76119c47584890a71014603480c31cae195405a80430c76196c80e8a930992119c0098025014a3bdc031805088cf13fc03d891888472a0c2eb87d70faa185c38d4413a83e1512061c4a9016b030c05a8eb48623190c46f40c388260c4405ac0690086119c3dc85d90c76196c72b80b5040e0ea419483170186))) (q (ReplayFast.packedGroup 6 0x1b1e87b8a3d03ca2a9230ac2f9032116660de8dc50cc60cac79487dc8ac708040184495830e0144542822d06e64494212c1e514390fc60dc8b1a8743328c91f837302a50dc6757821d23490bce4218eae850f2e7c3ea873312a103e63e3812701f2127a128c3ef254508d67e18fe3043e37fa0e7c6431255065e3ce81970e5106b6236816389fa0eaa0a1c599144903ce2d9860f12e100c601890d0819b044c08780f3093501fe076883a80cf1b9c0a140319cea04ec0a08ce31fa6459c076803100ce50840938615017a25941c483cd22be458c1f8841522c9019e0a0916712d204ec7e98ce301da01fc4af80670226125c8af810f089601147a3841f084a458c7b3916480cf02f4076883b22be21fc0338ec5263a3d1c20f92b522c5019e0d6915d017a02ec8508837092a019c7a3818b083e0c9c4ba883522c5019e0d680bb08f645841b8803722ba03340df89750ec61dac12887250d8e073c1d0806703d2445203fd2c319c500c60a0916712d204ec7e98ce301da349c69486290c6625cc7a3897705e60b0c8ae883b22be158c41b901f12da45a40cc80cd02c64574018805512ea01ac11a8253047a45ac03f828726a9158e96190a1083e458c1c486d30ac6094c4ba497782763f4c9e18ce292e704ec7e98ce312e64f0c0d390a1035a457405d82c304a225d618c915284a3457411a825104ae455c1b58fdb06aa27924b9cce301ee049a4b8c5791fb525a686889691ce925be1fd944a92db4b0c850496999c604eca118fd292c302a473a90d112bf338c09d87c71fa525660f58d828eef07943bb4957845a268a4a8c947059121a644988691f39025601f809527ea16d23b8c1650bc51b96393929a863719c43a587c503c248b418d829f044e1b7a2b5c6e50d0905d627a8105118206ec0ba4485859a36b439c856b0ee212124a7c4ff064a1afc4598ed29297410c2d94483820e333c24148c795f6231c4af492b8c96191c57c48c782121b0a45ac0bd023a11b243dc4471ea51b7e2ed88c68da3005c60a45ef8bde1b4472983d91ca91b461ed83dd221d17be8808e4f07ca440a158c2b100e621ea2afc8b303e5081e90c8a3b03ca2a8a043c02b0cda157c36f85ef007e021c1a492b30e1e1b442df92a10cee19d42d5902d040d17be00c80290056494c03c86e10bdd1b7e3398ccb0dbe1be68aa803e8abf1be478d86770cea16ac5b0902d12f2052c2af46f98cee19d432d8f1b205a1be42af48b183c2014237cc65b1e3619dc33a902d0cda22c40a5894f125625ec37c85a112e922c678d866d15862d8c4fc86f90b422d722c7c5a1285d13c6278810709563afa26dc8b511622bf42c78ac113ee136c5a98b550aa620cc2ef833d0b86405453345c38ba2170a2c7c58f16ae22c457e8c4b0169251e0f080b4916b2d642c78b571d862d4426d940f03c2010a458c94714ce22c45ac8ec316a219b445a8b431e0625bc08281b915fe2d3245acb551d862d4426d8b53129625bc27c85ab16ae190c45a494b9296251c53388b116b2136c5a98b550aa619b47618b511c7e139c5a68471244e173c20385050fca170486985df18922b024a5cb550ed2173c86f494796aa27dc125c2a3049522c626d93051d862d4419788b1099e1a4c0f087f70ffa1d143ad87c327ce141c4b78227053e08fc53385dd118d22c626d8b530bc22d5226dc5a11e35092e0f2824b09b6490a37fc8b10dfe0f941ec8e669287397c89683dd226524fe2e790808fc7376c6f082191bb91f0e3ad873b0e961f0a396cb0316c22dc44bc814b27c1172649f8ce712f516260878a2a8b074ce41bb450fa27a3aa48b291c923b6086ca2244d396da2dc42f08b6e85330a642c981d4895b26e469a81e514b90ee632683f70b9233121c0d0fd14e904364a386570219083602780490b11063e28093511f5211dc0c7410d8ac2043410680b5009e16fc2d383ae841b083432d831709a604341ca89430ba612b2086c20d064e176c08685010c7a4484250420d8ac241cc086820d056613b44e042b3895a160c655420d8ac241cc837410d8ac20434193832520e641bc32d83170202083436d93d321ed083608087e306ee1294886410d841a124431e89470cb6158415983170b6a043424b8395020214042d38159075e0e041dd8b690df635b44ff42b38216043431e83b90bea17cc159420d928e14042b0865b0e5a126c316820d016a3b840fa420d8a02126c23a862d021a18f418b8767041a143c5b5472d894a040488643b9821a02d469081f50b7e07e41dc9187041a1cb2159c0b51a4207d415985bf1da62f4c0408f62928f0bdc00749439ac227a24a0c90f1c3124f67538ead09b238ca49acbdd15c60804514492d9a262efa493c1e503a5249662f911690473bec2ac42c7858e4912127c24f03e917260d688228b1f16ac78d41d18caa149209cd30303a1032609f8c7d02723dea029c0c9190e163c2e480528b1f321c2c78df4871b0e345764919971a45ea487c9cf13c121ce344887307aa3a52482c6070ae90e3e1c78f6691e74924a1442ef940e0bba477ce01027e04cc70e43b1802a0ec2470c38f25690d1e05580a9068e4d0246ac0ab1645228e146926e90e734fc896485d9dca422c93741319f72394c0989030900b20141e54849909633b434f47678c4e1d9a41bd161087a45a20e5c0590395) (q (ReplayFast.packedGroup 6 0x5c0098015006601442be8bc3143a18c431284b3132e1b142508d8f0f5a0fc435f815b04720d5424a807c8067002c00a8001011a13f42a284a50a8e16842d681c50b5617640f0857103e2012c02381f70c4e363c052811a8017000404684fd0a8e1b8423584630b56176431d81d70016008c0108073015e02c404a8063195e07bc7468767006623e20f7c1f3023a043a005c1d70ae20784000808d09fa151425285470c1e180c37085a10b5a07142d585d90c76002c2da87b700621d9c080839311d61e1c31f86551d26043c2db8a711e622f0c50e872d05e608744f6400b83c2000404684fd0a8a12942d085470b5a07142d582811d1a002c313847703de363c3e88e930237056c049c0931dea3e3a049cbc3132e046c0494281811a13f42a386e10b56176431d83171ad63a4ca3887ad0b6e025453841d78002023427e85470c1e16ac2ec80510ec614bc2be8a1d182e002c31586330c4a3f6c0768caf061200ce1ae83168003023427e85450a8e183c2d085ad0b5615e41d4849700a21d8c50e83a110de075c07986c506261bcc749899707e20004019813b0fc5075e1d4808d09fa151c2d085ab0af201441d0886f0cee287430787630a8a125c24483a30ade180c31d8d1704ce075c11a82810c521c9414e8e971dca1a9214ec5ab0af2287437982f91d262f2c39481e50ffd0a0631b88eb1eb5075e18981d705d90956171942083a313dc7b98149872e136a06ac9b1080e2682052c5ad005e39640c2409389a6210a046c5050bb203542d585a1011a146430980930a7e029430840938b56023428c81b1029240542d08613035e02ec2d680930a0a17640e886110a7a1e74028800f19f215e46828d0b11f2126c83441d18b56023428c85a10c26035428280a583a21e72046c08d036616842ec81d901aa20aa046c5a10b56052406a85d90a2e2204140861115361a6434e80a504aa0c5c401933701190956007830f211625845e1825515bd0a0606a81490b5619b42d0863b0a7e14f443f8e69001e2b7c187856b1786096e0188255840228720a4c5ab0292024c2d08bc324da0dcc50e8bc7150a154c2e08dbf248507660d98ceb0c21052606a82550b42096c0ec84250291096e2d0825509ce024c282800f19f2096c77a8aad279d096e028825509fe1d0429e80d50a2e146480e80c101be2ca40e84255881e196c12d8e9305aa022c028809519460954194425b84aa003c2d080510cb603542ec85170a3221fc80e80c11a0a096c76b81d10c21096e2db92b684ab168402880d50bb218ec39181d90cda145c28c842519fa1d0412a846b01bd095654d8879018220cc14e41d98b5a1684028865b01aa0b54749808b08861724358814d8c2606ca0a4c5d90d0614f41b48c450c2101f65f089b1155601f40a58f208127024c06ac5a10b561d8c0f088e906224dca049c2550bbe05240e885ab0bb2096c2d08bc30b5a103c42588350d0e145c28c88810836152c06a85870062024c773828b0de6076206ac5df2392439c8e3843501aa01c443e9185050216f421d891d17c22914555874f03ca0ab436e814d26f9106e2d085ad10962f0c27f84fd193a208c01885872392471c20d8f5e906b177c2d08149105707442d588351785095612a8c0890470a2c0ec425b8c1e052212ac5ab0bbe05240e884250b4209545e141d18b5a103c02881d115ca02520e8c0510cb618ec0e8825b057604740f7800f0b4215e4415882303623f12411c05103c2220428b93ac83a30144572829f081e18ec4118521001e1adc0e885a10c1e15e42db92a11d161494350832b25ae231c29d8ca30652061462d848b08f1231e2a583bd1da2139c27e8a6b1b2648b446348238b42172602884250c76176467e8ae5081e183c2bc882309fa14ec6c985c9125706bc02945c980a24a84745853b077a29ac27e8d9309ce16dc0aa85c919ce41a4081482380a215e4307863b0bb22b946088e9c884b145c28c88568293177c20785d90c2238442d084630a7a0524495805d084a014439188230d6317642d680510af2184429e840f08c624ac02e85a10b56252c29f86b106d6254405d81af1a0a0c4c47c849b1b26014a4a8c5d926ce1842495c66d0d6200fa411c51910fe21e414e886c884b17642d685df0c2216840a4853d00ba16ac4a58dd924da1f142128a8486ab2f2c2f08be1148a26c4555814b00fa07947864255979617845e341498bbe1764308853f08c616842d58e110b5a103c0a4830f001e2f0c12a8519038a15ac0188587233e439c8e38ab506aa46d444991850b7a29141008adc8ad716841098027025a0dda12ac5df0bb216ac2d08149001e0c3c30884630b5a134c292800f0a7e02ec10a81c5143a03cc15241498bbe17642d586110a7a118c2d085ad0a0a18ec43f802f0292149405d81b1035e15ac12a93631a0a0844411826684ab0954028879d8f3a2f0a0a4c5df0bb2184443f84630292177c2ec8e110b5616b4308887f005e14f4231863b10f60ca42b5487f8a3240744364391872248ea221c4430129210e5b78a6d1402170e2a985c2906f0c5c74e48358a0a1e765e385530f3a2f2c1b985cf0bc230e23cec64717951d8e02888e88e532fec8a04725a34a450c10f8eae8173152405c8546822f29b44bc807d1692176408b8015005216dc77b40e781ce3a82373c21b1969) (ReplayFast.packedGroup 6 0x103c361423586d608d43f58434874f02a42c142c18ba6175c2d58a9e85670b04159900910ce027c2d885ab1b4a0eac0838b9507da470a159c2b320124a1c08382c1074e280a160c5ab0b6219ac0808627250e0b021b2cee510420d921dad009250e0e9e10080311dca20841b542b38b5616c4080866b0c4e4a1c15982c1893e43d45c342b3a50e041c56541fb83ca29fa0f1c5d3120104ce15982c1000207ec0f182b30266423c5df41fb856607ec160ceb520bd07ee15981fb0002078c1598133094a173c5e880a7279e411463588d908bd0ace23f84b909b60ed416084fd026612942e982b30ba6029c4ca81e1074e041406682cf072a15b2159d1fd056511fe23f90a903d223fa23fc5cd058204cc2528a6f072a47f47d042c182664e3c3c090070b9a324c2588a0283c70ed49c784b91c4e136a099c4ed0266148c1608ba90cbe1f543d584a509ce078c3e94133858204cc5d285230cbe1f5439984e7094a01440f081fb11a23232160c4ed273107ee0008c72826713cc2768ba281930b04064847f026607ea160c2c11566087c10e8fbe88ff032484e428f851e228a221cfbd1d5110ee4aa84da843308647324435875622943864429873a120a18ec5db03e90a5614a831c884b142c7fd437f86fe0b2a20fc54f0c2d033606684a2883748b43e28671053e07843a58aa704d10fc6083860081e30134225810f23d215bc07843a1897a13f43168cbb06c6494465c4393a03a33721aec4ed14250b5627682d4855b02f41564255896a507207bc0f704a90d562758c24862b38a44904311835203ea185c2330cee19d46eb855f04ba1fc40d488ae83c717340f1430383fe229a17cc0771cfd0bb6193831485ab173c8fc42ad817e413a14ec10908e2052c26f88cb18fd0a4e2559011073e387a148c60311e61a7a140c5ab141109ce043888883ef041452d41f383ee07844ff85cf03e61f120fbca0100a23c6a0f9cf1b09e600044fd41f19cfa22dc3e2925b0882066410241efa7662baa00fc553003d04de7728e451d0204f409b8df9282a385a0ebc4930755063e185827282d7173c6a84145868a220208dcf83059104660f28f832485045e0f080a681c707a41518c770e2d02e61cc8f6881630cac1e740a5920e08bc4c14099814a02c425f84bb1e5e2ed425f84e9013102c625f8baa814b12fc5d584bf097602940588b2f04520382058c997020a1eba052c4bf0976469c04cc6b3150a49a425f8d690b5a2ef204ac0af0fea206a049d0db23d10246192818e811b0e9427e8e230976012c066406385224abc13440338f8619c2005c5ab1d2500060488001153a0142000c0010b4216ac2d6808d17864d6400586871d2600cc4d889791312268406a8397127e1eec3df87830ede024a019c5ab0b4200040058bc70b9e4d645e190031faa2e22005c5ab178e002c2d58bca801716ac2d0800b044e16b4046866d00c628744cb88e909fe368c4a5880d00661b84301860f061e05aa031c5ab0016089c031800126b22df46ac8397052502462d5800108fd018e2d580010b5a02342ec8b6116922dc4336806312f204246a684a50a92151423586030c1e1a0c34f90370c4a1ad408b40638b5616b45008b6f0b420252005c0010b564d642d08bc3001616b4046852700c619b40488b6116de2d245c78a010aa6173c23885c70f761efc3c1876f0ee6138c612819f01261444767810912f2025627f894b1c7e2c0c1258a6c8127173c8fc80e308b212942a440918b562f1c2d583730b9e16ac2d08bc30aa600042e387bb0f7e1e0c3b78091072e2df2048c00b000216ac9ac8091011a10a422c8da30126038c5be40939712121c4d0409187b20f54214406397fa2e845f28b710aa6173c1cb84070b8e1eec3df87830ede038c1ec84288017023400580630c1e16b42d580b880fb4fe4189406380c616b42d085d9038a1842031c5ad01a1011e2d084d70b8a4cda005c0010b5616b4046800b0a92151437084ff00c601442bc87e900fa011c77991f7083e3dc203ecec71d76107c6f3406380c63bcc7654063808e2e3c032895a808f43fc0a09200801716b42d584c90003023427e8545094a151c30786030dc216842d681c50b561764000800b012232bc0198e93008e00f474681e11a0a07343f48477016202ec2b9929b0125011e2d5808d09fa151402383130b42002c0198e930a8e1b84301860f0122345c0ff863b09160a043d681d500a2099c05d8bc3179649b408c835500fa0dcc0a24047811a168427e800b006600042a284a5008e3bd402881e10e9a19743ea873311ea189c31a84770605011e2d5808d0b4213f400580331d2617642a386e10c06183c0488caf000215142d681c5132e011c515803d25861fa401d4047932e176431d848b008e15542be81e125520dac39683f1168d011e32c8f5a8067151c3018d8f0d4a1954772400b8002023427e85450a8e183c30186e10b4216ac2ec800b062600cc0238bc3143a018c2458095016e1a9404c803102d6080457a40958b4216ac2b883130c763a4c32c86d71625018e2d583131d1a4c245154047808e16ac04684fd0a8e183c00583130066003c008910706d616dc3f58588808f16ac04684fd0a8e183c005831300660054a10804b145500ce0288fdb1439002e000808d09fa151c30786030dc216842d585d90016))))) (q (q (q (ReplayFast.packedGroup 6 0x214a047d2ad000601c4037808f01f6053c0be817f02ee06a43be92c7209a3f7c09790d8829f000c326806d00e201bc0a740fb80061934036807100de03ec0a7cd8b214d03ee9378cc50006023c038806f02fa05fc0bb81ab029e3f7c86c877d025e4132047c64d00e201ac0378d8b1ea1000e001806b00e2023c78e92c31e123c74035807118ca0c9c6f9817b1a5a37a2047c0fb017e02f4955844f069a023c22640fb81f6000c31c806b00de0df462b8efd089a09643268cc50622238212ccefd00d601bc78a8258889b000c77e806b00de315c07d8639216a11341a483110ca21042226c06b000601bc07d90b504b309647a7437d81f650f485a872718d2023e04780fb216a000c036806b04b23c5a07dc00300da01ac03780fb035606c478e8f11287a49bc28d40fb80064c8491c863900e201ac6328f1d253603ec07e80270c6e1474035807100de3d4405f845508a2157446e837d04223d2212cc895065e23b2001c483089a188c036807100de000c243879704b24ab485344878f0a01b40378bde80071134311806d00e216ac48488f709e6310c00187490f2e1dcc45088c2890711343118ee100da01c424189031192314c4504483889a188c7708785090621c424387e50ba616ac47b448780da01c4245448380da01c4037889911e22dd4726831e889b05fc22641d189fe0744226cca10c46375c226870f047651d401f444d8c4601c40378d550f4a11346ad41d190be01b4037877b03d607940008846800f121c255805d097a120c0e88325000e12cc42d400780e201bc2588623000e054c047c08f0dc912c627f8ca083a3121c25584d300ba1304252806d00d6041c3bf81d1103a12c43c444d3890e12ac02e84bd102a12de0828c848907017425e8483096e000446144b780da01bc0f5877a896712cc27b800327a112ce037862326fe001a255c487092b1254255891e89631bdc0b944ab992a31443e0449580022452245cc531291121e46988e7119a13a4001805d18a6122c25f8486891701c40368c531292017403584c511da0d6c0ba8818890f01b403888a111711216741805c89073a6493a8c42850b0a1456b847f9fee1f5425b8662850b174c322828486730ce41b5443580263c12210c3391ec50b6e1a082bb0bb60b6a06ac03b01aa25e44d5845b239d04c6371813084e3506c13843ed90a2158c44643b5861e3a72020cb4721ca39247d790dd008232221d3c67f03f214b21d0c9f1127206f4519437f896a2212199c6e705e50c761088d050a5d0c0e5148f5d141d0b064218bc285674f7c1b642739902320c342404f809e15e42df85b1075d08d660c81bb02b9027e04f87bc827b044c029409f8b52246a02ec05d013e280c09e8a17046a16bc26d423589ee041c1cb84af21f104f602e809f140641dc50d409f827a140402e8a1b013e328482189bf251e285a09ec13d03cf16c426d413d80ba16ac50b85a51432322c497405d8b4a16c402e41378a5609c2048c5770639022e1e592a31e4d017626d80b901224a1c032805d011608040809287026e084c013942100a504de740813d1c89022e082895280bb136c03280b90122022c943805d026e112c1e586d10426079c100895315ae12d40dd8e5483cf136c31c82cd0bce199c078413780ca18e470585bb096a199c56b82011bf242cc029405d89b6019405c8091250e01740898e0b095e2b2c325820106fe37e442e83332741017605c9287026e017452681e5059e000439b81e715b1017627e8091250e2b7411a82cf0e6e1d7c374805c846b13f4048928703d2017656c83a100b904de943808b09fa136c03280b9040204dc11a827307d908d626d806504021e8c000809283f716ac5dc4091812216942d880b989b616ac05c419389ee07a42e9839f090902e605c8bb8812707a40fd40918b6215fc159809105660064943857f0056084c01284db10960f3467692a3038a1a440568421230e064c2d58da526de07d41818a468123022c943809f09b60c9431c82c12086328411a83ab0122199c04942c1a50e00ac109850109fe369416083658b560eaa160c3bd0b56183c2df8a06856716ac045857f09b6027c1e582b30a0213fc6d292870c722ac41de86670c1e235440b82cd13b60804760839915b10ace19286392086328411a83ab23d2024211ac1590779027e19292870cea1a2c6988cf481170e9c3358627201248cc94385b10b5610d404f808b1b4a127c24d8f2b0f32112c341851b07960d947ed82350c1e0eec4e9409f858210d40f485ab0b620e9c159866b0c4e402491983b5013e32b4883811303ea3f321dac3b5122d117e4008cd4886b16c41d3866b0c4e402426d83b5095e12d45018cad14290ed615281c519dd0b062d58a170b564a1c56c83b505810e9e2d583a70b623c6c88381f5142e27cc53f43ed864637ca1d3c2c10a9e0e5415982cb0a261cdc3af85650ac2441c4e242cd93b2295c1f183dd22dd0b062d5866b0c4e022c1d383ed05664024166823d101e28dc16092d087db139c24d8784859b40241669107138d0b361f681e905660b3439b875f0dd240245e043eda0122ee21d3d009220e2a042d5900905660e547158bb8846b00c48a0821b1d59022e3358627011613f404f85b10b560a0a045d107013e044c2d581f50b620acc94383ab074e08d4045860f0a92) (q (ReplayFast.packedGroup 6 0x77c44782f8851316b432a85a110920a242bc84db0caa3a1415282df0d410a262ec80d5000200f42d68cc30c6a18cc336863b0b42195480e819105120654028806d143a0afc5034289807a004c0128d451ded065680e865501820f1c7c9852081ab195400085ad0b4200f4661901d0cda18ec1a28dcf1eb218140d7881711f2065406a8052832b281c0288a1c821f000401e84c680db02ac01e85ad000216ac2d085c500a2084450e8cc309860c5ca02403d8b5a043c2d5806d007a176400085a104fa0654148861109b6132c7424195807a16ac08782890b42176413e819500a2136c5428a1d163607941518942851316ac00084ca821f01b401e80010c0a148435b851d0d3d01b601e906d0ca61954326830f001e043c329864d17861954845806c821f17642d6827d061e003c5e180950e9a01b204acbc306e644ec8e391d51d4e28742c3821f006220848d0403d807a0e941d485d906b60004336863b0b4216ac2b7819500a2043c04a86270c6a1224269854d0d4e397410a8d6b12561fd2063c0c721d2040c0b6c3dd09b502562d5803d0ade043c1d183a9000219b431d816d0d06124c14486550c6e025447542898626415416b416d807a00042d583a50512043e01e83a50b4216ac0ca80510bb20d6c000866d0c76125c26986d101e2084432a8f79143a0c4ca0240d58096138201ec10f0c06000408785f7012a05b41a08857067a16ac01e83131a4900f60b6833d0b42043c2fb80010bb216ac18a87650cda0b0431d85ad06b6355c68e9019063a00f40f0874126e6035218ec16d0bb2043c000809506820d6c3e68b2882db043c00084d30bee0b04351851d035e168418e83510b5615c430283690d0605b491284a282db17641ad82c10cda18ec6e4816c86a317642be86330b56181418487b88583043c2ef85a10c4a18fc32685ad10c233b40f09373058200049128e84821f00042ec839110c218ec41988090b560d441af862706b616dc08784de86bf16dc41984d30cda1a8434f84e106824fc492483c706be123c27244e18cda492a1a8c3510723189434f83910d420d0441988090002134c2ec835b24920f1c43d836110263a721a8c833002a16ac2ec800109a616b46e484e306824fc4272861111e613841a844e586c228aa271c0010bb237242d586a109c3189c26fd225093d134e05d80bf067e17e46cf44bb80a212de0f0817089671bec50c41f18266198a001c00303e1065e0018196846f000c11b409b8006026a102c003040912c600186dc8957000ca04449580061c2a245c003257d121e00193228907000c960445184c61f42227c0010b650a7628b886882fb16845e18a1d178e0a740be8bbc853b000432a8bab0b5a0a7426d8b7d0cda176c3cb8997176a116c5e381bd09d2173c71087130a6a0cac3b48505121a007a226c50915ad0df6937860500ba19a41b5431f837606e458f43118cd2255216cce570619096e31c866d023a0f4432689810ff619a41de80f100a5090e2d28687012e284c0f490b7048507760ee93030475096630190b4849b11b4a148dc0848b19a402e42438ba60e644898cb317b5090602e8cdc81bb03742ba41f3895e4c6a0e8c4bd00b902c602e907a812f2eb404b80b11e3616c42d38be117b22f0c514817d8b9a3dda0bbc75f1efa28a20b4c5d1144102c62d685ab16c1025e32d816902ee05f42d08b5d0c86025c0f98fb10fa61cf41148ac3040202c416c409782ee16845ae86430cb629a432f809703e505f60b485ad02ef05dc0bdc173016905de17b8ba482e708a40fa416982d23c6c028800103c22d6c27987c50b9e2d7a0b4c16902e6148c000846517ae173c9e7904b205612ec768417382d205cc0f08051179a13cc5eb85cf279e190c2d38bd482e70b2439d87df0a46197a0b8c1331bdd05a60b487030ba641bc0f080a714f63cbc3c28523279d05a638185230cbe1f5439982c903c2029c0078a7b0caa407472b8abf152622fa084c10911f9053e05580ad117d04be0b4824c81f709041229122811f023c12182451a8d023e67f82411a0501c615b8a27048644a2037d31f022501b612d8ade80d716845e14003800601b4037883f00e2235a001c00318f61f54035407183d21dea035c5a11f622372003c1130c7a05b2001c003103201ac003807111e2023c44b4071800e2254097806b01f6234c277806d00e2294c0de86f10dea1e2c3ac8c1d09c101ae001806b029e05c440e84eb102905c627784f91179053e07d806b09ce12f42a2850501f6000c0368071188632143a481010ee632ec23784e5020a2072035c0fb000601b4038806b09fa12f42a2850518a21e5427084b7103901ae600814f0006001c036806b101605cc448414f800601b40358819037205c2097c8ed025e234c000800700da01bc0a7889711ee0c7c3a39269222e21020a7c14f02ee235c277806d0ba63ba20bbc0071129053e0018818825f000c0368071029e20b440e89490f2a1d2c097414f91da023c27a80fb000e01b4038889712921dcc38f85d30b56226a097c003000e01b4037831f101503ee0018829000e227c24a8911011f3004529400391ce001c0e8812f011e000c036806f01f60c7c19787450eaa0d5c8f8814f05460704435414fa502211207dc06d00de03ec43b412f80062154036806f0ef6079441c40fba882) (ReplayFast.packedGroup 6 0x1c6c20c85cf172e0d545eb4085828a0c9c23e803501e6176c80e8083029e0bb405680d9078e0cac14f808482f7078c38d40858f0a07c43ea87df0eb605ec09981711d3e07a4042417b8e360d5c0b9c5cf1665053e0a2832708fa4074041866d25c6053c0628881100216fc09c80d908f207e462d8f86829f176c19393a5078d0516079878503e21f540238f9e81e7043c00781f10faa03cc80e8e5701062a4c00084ff0cda0c9c176811d08fa031406088b301022f8a079c0f3000241cc23340f380022d2c38d904b18ee29ca04ac7d72701020e0418655001f00d40074083810619343298bc30caa00b42d68adf143a080426d8a8503ca01941104083810619345de40838106193450e40838c9a194c5e180758ba63dda038c2b700e23e947ab4035897600d41a0901508e500d62398035010605ec04a8145029e0ab419f807501820204051867f01e6162a0a7cd9d1fdd051e92e8662828b04cc31f89471f1d03ce19f82ad25c64e8c54340d98d4611543504035812a01d401a80ad1536461a051c3250a1a028a03ac32500ea008c0098073074e062a01ac2b9012a196c01a4083812a0c94445847301b2020c6d18517057237f41b44083812a05ec23980d9028e222c29f814f01061a8c15681c28107025423980d918e2020c27f866d0c36114405a40d989fe222c1a0853703d9025604a80d905ee2bbc1a540d982e6029a04aced50db6206c2f885fd0ca6029c23992e30646176c15d918704da0b6a01ac3251c2900b601681e102e203cc2d5802d03c216b401a804300021e1404a80d916de2e745f082c919b20e5c6a540d980021e1434b40958d2e2fc201ac02d000203842d085ab006a16ac04a80f2806b469c5e181e10e9a0c3c018803501b21a5c57a40f3800203842d5800b005a07842d0814507fe03cc5e191a705921cdc39d87330ed219c43aa819302fa24fc5f841938b9e2ff20bec93f136237ac59e4145801600b400085ab0af207842d0883d0a36064c0a291c523a610743e24145a75a295207fc0d10c2103ce0f093ac81b3080439a89f0806b00d41d040419b9e0514308402d8b5a16ac2d0800100a200b402083271a0200bc2e28a1d1986130c3368655203a21241488211140e18146e784db0c760ef41dd856f24b20b7c6534041805a16ac0288041012b03844cb817d163501062d58051179600042d58051176a03842d580510b422f0c04a80d9163606f4020835881b301442d580e1065e2c6a04ac051132d01063a9921517961a545d5402d8b560384187802c806b2f0c0f78201157a06f44ae402d8bba00042d085ad1fa216b400080510b561684016803103de28740188bc3040203cc563845b088500b62d085ab00a22f0c2d680e10002158411e855910c2084c2ab830f0062077c016804101b202546548cb512aa0bcc01a850e812b16b42d08559042621842ab85ab01c20c3c0ef823d00020144016804101b20252020c0310c1e31043d68fdb0742010206cc37b087502562d585a100a20384430855904260c3c0188935000200b48d385ad03be07bc31286330c5618c45e185dd0c76184412f80d90d0a140c24f84a5012a073c2f68a41069230c445d9442812b0e3404a402d8b5a077c2d085ab00a22f0c2ac821301c221842ab830f07da1894319862b0c760c9c0178081205a020c208817f030600b407f8a9b0d3e3a2c04a41df8bba00042d68559040a077c30785ab01c209941da41df84ce077c30842058c0a38ba0c9c5ab062e03862ee83230576038400581930c2207ec2ee82bb03261844070858e83f740dc129801725e209c20c9c5ad01c2002c15d8323000217740c9855911aa07ec056823b206d07ee2d682bb064600042ee846d202a036c97341df91aa08ea0c9c0e1001615e477d86be82d309dc24340e182d216ac070410f896e029a021cf2f0079000e0018bb9008602e60fd80038512000c0c98b78800728640878bc50b6207a400182d101722c5c12a823d09b601943f98221215208c436c410f8006158412a88df021e2ec472b84bd19be13f42a285b110fe096c26d410f943209542d88f2f03be136a001c003178a043c5d8866d04aa08144c98ee1174e30345bc42058ba6043c5d884f301722c5c56d81bd1dfd043e0878ba7270249a488b8a1880072b6c0018bb101722c5c19882050fee1fe43fe87330e7e1d6c165890b0c91081608780b9162e081433884ed174d081673e88b708820cc43ad873b0d7a0d5c1ac82c924b6034c0cc8204800702e458b8adb066213cc5cc8ff70ba648b438e86bd0fee034c001425584aa2ee454080b9162e0b5c50c80e30b620c5603284da85af09545dc8a81178617542594255808602e458b8a8114320a8c0008bb117021d643ba85af04aa136a0c9c1070326286205cca1901720b02110cddf04410b060218bb905130a240b88bc28087010c5e141698452011a05cc16901710a260f48a1883bf3ccc4c9416980ba12fc5bc8107094a35345d3410f8ba600045dc404383e21f543998c91008503563d9873b248501b62a98168808f16ac0878655007a19b431d8289008e15c42db92a11bc9011e01e85ad0b420a2406a8655109219b431d806d067a20cc30182a50ade0444023830880db03541448001203a00f42d68cc30b42077c2ec806d03290a961de84da83bf008c0108d450422))) (q (ReplayFast.packedGroup 6 0x18e40618c2f09b638d461583d300ae30da03ec03700fa026c06187e11b55030e01b80210cf239cc29f80fe813701f401b80210c7218f4061809b00ae35c204dc07d0136030e010867901fd026e31e863b0c72136c5a780ad006e01f4a33809a80fb136c01b85050c7618e431e83ab00fa02941f083d7169e36c429f8785028e030a052c4db0c7618f41d5807d006e18e40e780578a7e130a01bc63b0c7a05f401b84db0326015c1d5807d81960f8c1ee8da680af01f40c9803702fa015c08a809b8c7618f41d58dab0a2a3c7c69e407d832600dc26d80210c7618f46b883ab024500de02b86390c7a374c02b846502fa008431d861b0c7218f40d3819f0d4600dc03e809b0b4e0fe443a80a50346033c6b38d631aee0e7c3478b7e819f0154067821d034a34cc6978d2b04f205820d2c0211a2e031413f8d0d1a12058468741a3804235cc68d821d1a82345c062409b8c06015a01bc0570c06372c0d38db5087a067c6d081a5004235c413c817d019e0f4402a80571b9a169c11b81ef0b0e00dc69e809b1a2e03140de419f8c36069c02b846507a2067c0be80550042086c301869f031a372c6b88db51b9a1104067827b044632dc0d18205037d088e17382308437015c0cf817d03de119401086390c7a0fe443a80a51ace087468693f51a5d07be1fc8daa834f0fcc02b419f80ae045402b86390c7a374c6c6419380ae18e431e8dd282fb015c31c863d022a374c61d41158c7218f421b84651de5015e0108115189a015402b81930cf618ec30d8639033e35c46c685431b86372c65b939106260bac2198da10d4634f40d2827914aa24b410e817c833f19ec31c863d0a8e131a08ac021022a0f4402b81930c7218f460f8c37187e301c61d81a708660fd4617805b098e4b0c611852718164e4422e819f184e1de413c8494822b064c01086790c2218e431e80d1022a136c31c863d09920f020e7cda71b520f6c61540578326008433c86110bbe015c0f081cf0c7218ec5de8bc706e627420e7c63b0c7a02b40e793d9177d073e31e81cf0c8235bc3b68b7a839f174c31e80ad16fe2f3c38041c388a609aa02bc0210cf2184431d86390c7a015c2f885a70b26136c00e8a17143a280c50d8a1f073a100202bc639032618ec31e8057142e287450180ad1dea1db202bc0210c7218ec2d98057032619e4308867d003a345c2ce8269037a0fec0e18c131a2a346c6818cff1a1e343462681a308663e149a487e6838718ec04941bd8042108a0d3c021189a035c60f41938cf612942a1818d8c7218f421b417d8e06122a00ec17d003a304c10e8cfa803b087c00e417d8042307c681821b1a450316010863b0cfa19e40e680c4811f00840478c59189e08fc62a4161834a10f410288e48247008460f83e31acd03167ca81f4815f16fc922406f873e283a010c0af00de008431d86390c7a03140fa8c13040e4e1408ac4c9187502be3078021022a1b4c31d86390c7a03140fa80af075631b410380b5106d045601084db0c7618f4307811507560e6a08ac60f0042136c31d863d07b61b2a037c63b047a07d411e806f0c1e0454010863b0c7218142d9861f0c362ffc60982070246167c145847327f9048e61b80210da61f3c61984151855045601084db0c7618f40578c6707c23182057c0210c7618e42d9863d015e345408a85970f9e34e46d4821b1149045601084db0c7618f438240af8042136c31c863d07b60f841f280af099236d2057c0210c7218f471c406f8c1e01bc11e80210cf618ec31c863d0a961e146618d19049232ac103406f99ae008603780af0042004c31e818d024e045463a8c03026a31ba052c63b0c7218f443a81e900fb35fc5de406f80fa029403781611826336c091823a82c301f431c863b049e029431c806f016a0c5a052c67b0cfa18f455d85b880df01bc0f7407d80fa05f431e81130c76186c3108639014a308c18b836106124b0c6018c0f184e302c0b083191836070c60980c502b905f631e81130c7205f44838c0282fb07fc31e8113053e07c43ed871904460fc460140a58c720c4c0be407d80fa18f4089867b0cfa18e433c80a518ea09cc09a831305d631ba052c63b0c7218f4052407d8c7a044c31c807d0326131c21b8cf30276323a03ec61b0c4218e4515807d062d064e33d863d0226183c2a583f50a8e18ec31c81af283e07bc01380150d820c5c0d38455057202d44838192834f18f4089863b0c3e186c31c859f018a02d40de406f9846339433d867d0c7a19e40e7813b034e09cc076806e83df339433d867d0cf2308c0e7813b0f8e09ca091ccdb0c720c4c33d867d0c7a04ec0f78c79034e048c037424f818a081a11dc1ef02761f1c63c42318c7618e452a8285125908163b584b083df18ec31e813b026a31bc22f8c98839f073c652417d8cf618ec33e86390c7a19e4089817c83bf2904142862e839f39ac61141c38c76093a0decbc3040e241c7e34193840e31e20bec0a504e505ee33485b4829f19a489b414580ba19a4340933e81e70cbc29c40d98b562dda056c0f3015a07c43ea87851f9d02b6056800f801e00b402340ad83e21f5404280f30f0a02b406c813320c9036601a80f301062dd458381330b3102b679e89ac810b003c042802d028902160f887dd0eea1f543a180f30f0a04cc04283451eb214140bd853108fe) (q (ReplayFast.packedGroup 6 0x16843e5865b160e4e7408388b11e6105f658c837503e1045e4b1817d09b612e408281171ba905f611785ad1629007600e81dc82ef00748054175803a35d2078c01d01e105c600e861482c3007414c4159803a49920a8c01d1169053600e84448273007409c4147803a0e32099c01d058d04be00e8766824700741c7411d803a1fea08ac01d0321044600e8e68821b00743c94109803a165207fc01d022103d600e811c81c7007417e40c5803a30d2061c01d201d02e600e82f0814f00740ea4039803a00e204bc01d2165023e00e8e9a811b00749234085803a4a4a03ec01d0c1901ee00e826280db00740ac406b803a0e1a02fc01d0d09015e3e3812708ee128202ac05f001101461e582511f2d00de25a84da801300245d48dbb142500d6197841a801300dc02a806b00122eb40428043174a00d4004809700d6190c32f87d50f56350a01ac05500122eb403580851e5e00d40868703151900d602a8009175a01ac0428f2f008600d45908a8b17aa07c436d87d50fbe0cac39987450eb632fa004c06b00a24da434380551d260144004822d00d600d47288b2080a301ec02a8057064e01ac0f887d50e8a1ccc01a82c903c20144590806d09fe03ca03dc05500ae0c9c004806b03e21f543d58cb1072a17342a887450e661f4c32080550e3622a427380f300f9015e01a8a5900d607c43e9921522da4cf40358a89000201ec545400980d607c43ef875b0fa648543ea8745006a01540af808d00ae29644318f0f0a0e4eac8b6819904f6034c22093e709563174975800902a22d9202bc06b03e2023402a86871d264da43ea8733006a2a2c590924300ae0b22046c06b03e21f7c3ad87d50e8a1ccc02a808d0a0e0a7c9f3822719221b7a046c035164901f601a806b08062c1a01ac06b006a0a1c5d6407b83e21f543d5856113821ba403e406d80d62f5c5cf87d520ea3cf2035c0c3005a01ac02a8e9315220004914808300d9015e3ef875b0faa1d148f8850706de4f9a02ac05700f6136c02a80b9011e029c0f0808d133a3e240f8408f8172015c04780b900ae031402a40b9845e015603d84db0b6201ec04b8055164e2adc4d0407b80f602e45d540cf80ca038a05cc0b9020a148c25c81171e61031600080c4817324c405c807b1342148c25c86610faa1ccc2d09117133902e603d83d1089e015a047c001133901ee4c6808f00ae033c27e807b197611dc209807b011e014a03dc0b901fe033c047805709fa10d407a8bad1cae407403d854481eb2adc07a40ff811e03d402a830d24663aac5d680651fae275a05cc0cf00ae0f4404784fd020a284c03285a50172201407f80cd009616ac5d281e911560f5473340ff820a0e54455803681eb015458840cf8226041404785ab019e019470585a5095e2e0c6458b84819f16ac0898105011e0f445028a23095e026e1ce83ab2001023e02b8055094a12f4067808f03722c1c4f3809b0b562c82047c057097a1294498897f0136023a067c057097a044c21f86691f5d015e07a899b00ae033a07ac055063e03fc5d681f701e903fe06785ab0d0e090c04b899d179a3ccc51140f580aa033c2d58b21163e047c4f340cf819e07840b88baa819f029c5d5407d951e4da45eb405580aa01f405381e1006a503c5d640cb822e503a052d0790f4101f6514807d01c202945ec407d81962f6400091a700f9032e0658bc3152217540f582c902ee1cda065ca911342032c0008bd90baa07ac16487370e62105c9bd8be1045a0c8409787c48197469c2d08d9717b101b60368be0818b04245c140c397b228a4052cdbb17c101f654886ef25a228a202ac05d00fa12f402a84db094a26345b985ab06020e745d2409b83d210a2047c5ab133901f602a84db1746263446081bb020a1ce43758f2d1425015e49885ab023e267202ac05d097e13045b984a5174626340ba87ed084e0c0201bc5ab174900861ef84da803b186c00e8021006e180c35040378c42008402b801d08ca00dc03e861b0f4e06bc18480c2804300dc02b801d08ca111c0d8851c803b00dc01086790c22007434e81b10365007600e80210c7219f41b4807d1b0a38ec18b80551b12357c6bd803119ca10bc10e8196803b00dc01086790c22015c2d3814d07fe00dc01086790c2211542ef807d0c7619f431c863d015a4ad42df943d003a09a451d8a45040e274203ec63d00ae01f42328469006e111c010861b0cfa18e433c809b014a02b46f682170d92005c0e682690fa2023c54240c380ae119401b8447004219f431c863d041e0da4061818d1ba63682061c63b0c72077a04dc05700fa119423480370042186c33e86790136169c68b80c504d2219406181b10d420292061c1950f4d029602b807d08ca146c01b409b8c0601f603e8057006e1414010863b0cfa18f433c86110b4e135c2ef93371dce345c13480170056026c6098d151a06343c67b8cff1a0e015421882eb05ca326468481a11f0a4d241d987e71a19026e31d86390c7a081c056809a80fb015c1f9807c813733e4363407d80ae00841f783f50b4e19e4308863b0c7218f40e1859d071216fc00e807d10ea015c33d93ba80fb36ac6e184151b79015e04d805709b601f41f180a48137015c26d807d022a008433c861101ea2ae203ec05709b618ec31c863d1c6a30ac0998b4e80af01f461d80370c7a) (ReplayFast.packedGroup 6 0x179c0a9827700b210249ba8771090d03ae004804f06460aec07085db079e03ac308829b0e2216cc2f885910be604bc02f9389010e4ad43c6412f89b60c4c1dd849312a903ae02783cf01d62514958846c81d7013c07088f31b6e16ca06bc12f02de04e2027c04f0101016e88384210625013e883804f230e118423483131a76108480a404f8b4e0c8c15d80e106a6176c11e85df039a405414d82e11fe64034a1785ff085a114c18982d105ce4b9c36781fb013e016c02f818302fe04c407580d7009e09d424386af066a066a027c00f0e0e013c77841cd9a7611842348f812029045e2ed802d0102003c2e6809f022d070e0f4812a822f0c9c0798117027a13cc01a41bf9b2e003a0dec7e50ce24dec39d8538801f003c5de4025801e00920ddc00f074106ce00783028133003c04c41a7801e081a0d2c00f2885068e0078dd882af003c0ab41a1801e35620cfc00f14a906660078bf6832f003c4834191801e3dd20c5c00f161905ce0078b8a82d3003c9364165801e485a0b1c00f234d05860078b7c827b003c5da4139801e24e2099c00f129904be0078a328257003c5244111801e2142087c00f14f103ee0078a6281e7003c5e540df801e2e82069c00f12d5034600789b48197003c54240c9801e2872060c00f139502d600789f08163003c4ef40af801e265a056c00f141d02ae00789888147003c6fb40a18592023639d800909da2e62040c00f178d0156007804717ed003e25d800f010201545df4081819602340508055001e023405180ab064e07c43ea87450e6613fc04087b501e605ca055c05503e21f7c3ad87d50e6602b40558bed14fd02b65fc8aa504962cd2055c0552081023604684b7001e02d40f884f30faa01540558f3d166502ae0f887d50e361cbc3da408d896e003c02a8be9173e1f543e98745242a02d4055808d165502ae007805517d219040f193ce801f003c056810f1e5e07c43eb800920e64e02051c4bb00aa28e40f887d70b9e4e0400440a1802211ca04fc05b1dc101560f887d700a90256316812e811b2d948b684d100110206004809503e1016e02d8673064a0aec1349401047a0d4c12385b50bce016413b93930ee20da49ba86ad0256120a02dc5b506a60204090803f00b619d4192825d0616062a02dc3ff0daa016c11e824704f24c4c9bb840f085a028424340818cea19cc11e832506a6028c1b093f504061dc40408257048e147c95d86ad26ea0ac43469155090e10e40a9401181c2004203dc4c100b9004603d894f048a004203dc4ff064a253c0088081111608f41a98313057607b41598203084210b4088806f8bc6059412385e70a3e034c0b4401189fe00442da82610119013e0f080b5177a07a403740258db61a8c3508bc30a0a177c3c84023a38a46fc26c90aa803b007426084db00460094188801d097a013c26087bd1d8a146428b89230cd228aa027c01d098212f41b2801d216a008c26084db0cd203444aa4025803a130425e8364804702bc00ec0b10046395c326866d003a17ac09380ff002a00a42b783b2803b007403d926f0c0a33140118e57004a027c06080ab09fa14f4441811301be013c06440c189fe02aa027d26f264a164c02740ab80f610aa04fc07b24de48cc0118025003a19343368053009a0e140b083090c660b0c003823909fe152c99a86071e4626fa03dc5b100f642d41a180231cae16ac0b18e0710d901ee34e86030a91013e417820b1b71008e2d884db004a48cc02e864d061a395c80e85a51526260406e8e850c1e11ac93780c1084a008c03b8073262e0be40cc8f4d1a920f741f180fb1ed50096183801d8cda0074012805d2466013c04f8073034201ea04fc133216a49bc0d8801d004a16ac40081270b7e013c29e864d0cda04f440085bf0272012c7d084790156027a09cc1f9027203d4066413d87f2512a099c603009d027e656813c809f013c00e81330b7e027c0e190b48267168c2d78980809f0074012804f01bb0ef41fe84da804b0094057c53f04b102ae19385b8804b130401289810b4600742608025130217ec0574025897a130426d85ab07560c4200ec0ab057a02ac326801d00ba48cc30782d90b5616942d88a931102381c42482a4803b02ac32684c1097a009427f853b0a821a8c549867f0d0614b4147864d0cda392c09980dd003a09ba06ec4db0f920c42012c025016602f428b80dd0a8d009626084db097a06440098025248a0eb4188853f0c0e42d20c8c28f0182241458440ab832e064c3268267015606442a284bd184206920c8c519053902ae23580ab032e0642055c4bd0156065c0d38266832f067c919805d032e19fc34182690b96068416c81b30346145c2a441b3832e19fc34184fd04d202ac0d3c64d034b19b400e41a38182224c99541a18c9a036c29e86a3216a1124725830c833f065c27e84ff0a82169426084db0c9a212418887c924b202a4093866903f9065e0cb84c109b612f432685ab0756169442483110a7e363a0ccc2cd140e1aec439868907aa08620cbc5cb0a8a145c28c854b01b6030402e864d0725064e33f8ebc8193032450341918162193472b85490a2e099c06f886882c7058c2a540b988ea156c05c417d93ca045c2d2800302fa01d458a418d8732079a0bec5ab022f2c6c08b817d1629045e0c681170cb6010e0218e92831b)))) (q (q (ReplayFast.packedGroup 6 0x62405c81ab253602e408084ff064a06240e480110356009400a812926dd02e627f8101064a062400881c90a8e1f440e38015017201f496b803e817313fc2a381010392004420581c7064a1204036405b820213f40e8804f02660724192818900b6151c99a8e8d0c5a03a403e81a903d9016e0e881010266072471384fd064a06240b2800101fa12843f0804902ce013c0d381f50626113c2cd86ed0bca195c02d82bf017207b20b7d1391cc2046489e416789fa0c940c492c31455059627e854b0a8a0de4029405b8be617d4080802509fa04cc192818900b6151c0d5852480b7222c012860708d607b4210805a826704140e8804f02660004007928f0101058e8ec84d921610586206878c80b7016c9c481ec827307a400740c18182233c09c4159888e14720abc16501e5054e155816d140d05461f384da828f0f4c26d413d87b2136a097c3d709b504661ed84da82230f8426d40eb87c6136a06bc4af09b503561ea84da819f0f9426d40b3835e03fa04cc485009d019600b820c80c716ac097405580aa3b9202dc011055d010e2d58042801700940054055852e05c2023c0a902a100be012802e808319bc8d4403d800626fc20f8a16804b0094020803d0b5641ca012c03d0b62009479785ab0756035c04f80471302131406e4047804a3cbc01e866d19420c9c2d885ab013e180c307824d01b649bc0c98059100233547c34041807a16c426d85ab008e009406b809f0cda010402a8b751dc2306425487370ebe016c54a8a2d0546019408c405b99662a5c0678a2e80ab00f402385b119a2136a020c03d0b62136c02084a7001211c44434041813e00f42d5847b0f0a2cec3e2403d807a0154012809f005a3cbc007805b00822dd202dc02d001e035c11582c0808f016c03180d705820094023802d1e5e003c1158b06808f00f402d806301ae0b0407d8047001e153c2ea895880c700940b3803c80b7016c0be818f0079016e2d5803d1e4a016c04c832b095a02cc2568062816729744ab8b32813300f4792805b0b56373c2ef809914ba27ac2e18b32813300f42d58f25095a016c031ce3101d5016e2d580d7095a2cc452f85d5031a4e0a012c03d004a035c023806300b63c942d9405b80b619b404c8159004a0ca204cc06309b60094023809f20e620f404c80d5100e1f1204cc09f0caa009402380630d3e373c419883d20e61414195809909b6259c38e8b2b12ce0dfa04cc09f004a011c6e78833107a41cc1958f39183212b4710815c80c716c40128055808e003c0d380d705820154075405b804a011c273805b0b620204088800e80b719fc012865500b6373c34f8345013e147492480b30329016e012865500b6035c02385b31092136c04f8603098a124c188405b8caa035c4248025008e027c031860309b607d402d85ee80c719fc012901d0caa027c419869f11e64924911405b846a1bfa012c083004a00f2020c11f0159009604f802d02a6003c09e81631e72078406b82c1203a01041ca80250c06183c14886a10b963fd2020c1630b9a2aba012c09f001204f40168153001e173406b82290b66010406e84a5013206840128c970656018a020c15301ae00b4007813d013e19b42ed85b302c63ce402d81e100122bb40a383f500320e2c1e281db00822d9c2ef868305ba126c0b04153827a16c426d809f005a08a40a984b502fa055c2e68dbb1aca13d4497415793223ccc50b4153975e36ec50a413d813e02042d884db1766286c79989948263439c334910281ab28e45f38f33135901de71889ef14c22cdc06a8f7c80b7020402d800e80e701cc03b8d2104cd04be2d886fc8223069c79c403d813e00f4088834701ae19342d8898109b616ac336812f24660ee4515817710760934188412f861a044606b803d0c9a16c44c08fb7013e04bc1be83410a3a1a7c301805d0cd2136c2d58110825f0174334864d01ae16c44c084db0b5630a4223811192aa03866cd8a2a8163044c1f88fea807b02c401685ad09b6027c01e8161072e1e140f940b1801e174c08881a701c207a4027809f016202d477f832d063606ea088c00f0ba6035c16080eba46e0b22070c09f0cda1e14770816281af169c00485a109b6027c2d2800f0102035c65887b10ede04f422d82d481af003c05bc39909b5027e004801d0102101c04f81a109da020c06b869f0a0a13743c7875d0002003c1f480b70dd1035e00e80090102027c2ef84070002003c6c387bb0eba1ba416e80b783d202b204fc009003a02042768001001e389c34d84da8137064483e4087805a028a031c06316e901be0f480b480c72c1c71080aa80b736ec08840598bb63b8a027d01501c2013c00283ab02ae016400885db09b60aec02d861100c6061c2d988010b221aac0cb86cc80c70aec2ed86110bbe038400782271de2020202dc0591a76118c235805a80b3001402784db01c2003c2668cc300b2065c0898e0b00ca026c05640598646176c002804f19861334345805f09b6038455881571d820194056810703650016027809f00b20014114851b033e002426d84cb1ef2035c0328edc800b027c02c800906460aec1a985db047a41f405b800504661be419d81d90b6a1e34346939105ca494c3708ae700dd016619185db01d641f405b8081009e0f3c043800906460aec1a985db047a251403192b5048e) (q (ReplayFast.packedGroup 6 0x47147568065862a229202cc001005a0d9202bcdff02323fb202ac0010b02036c0a1402d80020174334802d011a0154441800100aa01740168493064616d4512826106d9015602a8001005a0c8c2d585db0576019402c405580d60004016805d00ae16d424485ab03ea183c1b58055258e3f6c03889be80af00042d2802d04a2017425f8497011a16ac0ae402d800200242d2805d0cd2023425f81d1004a146c016843b0da60f341e580bd005205540c1402d8002026c02e8669005a183c81a8d2500ae28aa04dc00100ba19a42d28e710c1e0dac3f58ee5013500b6000805d097e1694046844b07961b44334843b005a4f0c109809b8002017433480310b4a02340e884a50b56183c301910703ea3f6c81d8a191c7a08d42c38130805b000402e8669097e1694046844b079610ec36881d10b56183c88381f5067208447ed8e2d0079008e0168022811b0004280832500ba02340bd8a24811b0514000408b879610ea033c10720f2019a043d2a3038a46cc08891b881030bcc001405380a6020475980eb23cd020606a812f1d71014e8f18eb102da4782027cea1237605b407591b5254646ca025c84d087500ce7509135043e466a017c365000100b649e812f02e1004e00085b1000216ac000802f002619ac313849f0ca24f0c1bb4013805e140441380130066491405e804a80270004280802f104e004c27e87cd0542123c36885a50796013c06e82090c1e180c3e3802d02c6390a019c02f093e13f4019804b81f2014a017c499009600bc07b805280d71694000402f8002126424686750096199c03586b90026140402e90f509fa0024012851b00a64b0c9c881270d6e00ba027c4fd0cea19fc05380c309aa1caa025c00121ea19ac328942106ed004e0098001000e123c027804b0d0619fc29680070a02005a027c0070a02348400b8001091e012e2d2808a8027123400985010932013c02940078936127c7958013000e01243d686830cfe183c09b40078002011424f8f2b000e193c06e844b0795001e022849b0cea037400381090219001e24f849b00263cac33a8633000d01162d88000802700042d8800106c60064009849f008a16941e54013800216941b1801300950136903920b02da3b6a025d2a30a02020424c8052808b0134025804501ba183c0c94081802e003c0248081002a0d8c093867f0d06082403280dc81030204928849c8103013c06e820901f1013e0008675075e43d4a10865102520b8c33540498b56000200bc0010b5600042d28016805f00046628049009d005e007802f002e18c43168627000e014c07f80330dfa128a027c0010a3601740be8043006e040c22b85091331010e4c78ab7176d00d649989a5124a269a019c48d04120372017c0010c4e003c0128241109e11dc318862d02b600bc02980ff0152082406e87c9018e263c497811f132100be000805d0922012c02280dd1e0e2354104834d0f8e23e2016c00100ba0bba00fc14b036a0f0a007c00f0cee007c00ec00109fa007425e85a50b560a0c37e90f50c4e18d442780c5048201242098f07015623e200fc00109fa12f425180cd195a037436880e51b5e012c31385a50482183c78382670e1e23e2007c0010b56000425e84fd20fa18b41414001800200b40074001800205f40048169003e13b40078033065e013c02180ae803f0094079400b8ba6002a007c00f005e007c0198025022d003e0178033006a020404383b7072a003c2e98025001e04ac09c9382810f003c080808d059500d6000817d001200bc00f8327010e19cc05184ed0069021e017801f0066057c04d4081805e007c019815f0c5a026a017c0010346003c01780d30ba62312017c02f004a176c0d1800f010203440c885d3006902060d18025001e2adc2e981c30f89013e338874b0d6649a414a871c805f032c0d181be800b3aac8e1812f239500060008033000a007e0d380812152003a000c5a10001002e05b8aae8003013c00f85ad005e000408080cb0192175c0d1892680030024043801f006602b404e80ad004a007c000851b02ae16b4005839501823de418a8edc815b007c0009224810f007c0f0800b034605a43e2401f806600140cc81a7001e02040198005004a0b042a785670f521d44004816b0266007a019c033010e013c0568785016a02e2056c001001e00cc040804f034e004468840ab94ca0222037c32f037900ce0378025010e02d406f80ab021e02b40d180328157009405a80df00de062c05540b5810e3d02037cb0709ee02d404386710e76000403740b5810e1e14338873b016a01be007806f059102d604387850ce21cec05a9243005a03ea056c02501be0cbc043831b09da0022055cd79015900ce01980aa810f021c0b440b981721f120aec1f501c24b0c01d815d02dd060e03d8023022224f20bfc8db1ca604f4727417780f605ce49e811902e3473485684d9238d051e0a38ea3023246f20a3c14702223a920b3c05b1fd505968d9812f236903060d280c082c700dc60c414f819e3a92099c5e102e504a6035882681d333c4398409997f22a845998777147101ee0b191ce80d3386c830816d20b501062a78041083d016e6ff812f1fd90046008805b00f60264008805b0002065c02e806903ea260c0cb83ab016e053a03dc07b032d02e608781e50159004627f83250202) (ReplayFast.packedGroup 6 0x7d41e5809901ea180c030886680470034000800501be04a4017402180360034000800501be01ac02481290c1e182c01080f3025e013c093402180020034307801b000a037c03585b5009204a406d80f5056a219c01082f5042204340254021801a183c03d8605000a037c03585b50042051c1e68e8f003100860008031001a001406f806b009204a41288c9f0665006e0808a2a802b003400280df00d616d400a83cc8033000406d80bd02660062006c06b0019006607f82fe802b000405f8133022d003602280150412003400c80050ac2366c51590f5024d006600c8001002a183c30180051ce216d406d88d5022a028c00180610271006600d8001002a001473884c508ea11dc00480950a36084400c87208037000400a80051ce216d426280db004e00ac1618181010a1224004851b00363d9c011401b9022000200cd2c3024e391c01140158002001426280db0b6a006400a802700560b0c1e581810876122408a40198b6a0004006856101b602ec05f83cd023a00142b080e1087500562da807b0002005408b813300360f340a340158002084400a80ad2586049ca0f80bd00120f3421d807902ed00562da807b0002036c00a801903020f2c319843b00364b0c09380b3001205cc05e8dd080370014006856101c1003602480450162146c49690ef038228b418a8eac80030114006800100d6012401293c30fd6508485788010c1e3f6c0194001801a01ac010800d000a16d403d8cc707ee01ac024814700fe037404b8031000201a401483830076075c2a380f921ae0c5400d406980f6051c0c28009070605da027c3b1087500ce0958ea11fd204ec871402982ee0022010c3cb079a00a405e812c801b01ac0588021009e01a4040800501b21e1400689d5000a12940e085330f3e485445b80a6801b008402780690102001406c8785001a01c4019800280e3001406c84a5016e4c1a006c02100d20204052800c80670084040803300e101a60108069010302040588a15000600cc56b4081942a2edc001808115ad01a603480a700e301c40584081823e158a038c04f00e20704001864b04020cb465e4071800a03645708acb010613c2034c509001100ce1008331006600c2027c07101020094057812b00d2013a040c049004a00141d58497015e04ac42c4071804201240388005010e07d42df85db12de022c040809988763c4c3084081804a008446a82091882180c065808081170014024896f0c1e022a043c049000a0384010804900e23f6c307800501ba16d421d8175079501c610a8213017e235401586fd00e100ce77288210e9a00ca034c0871d41013e0b28ea08043008404f80af009e043c750404f800a037c18a40218042027c09b4021813e02ba002c0450042001402740218c1e0082002c00500d20fdc1bb4005804201ac0e2804908c611ac00281ad0a890086035807b008a0082040c03101ce0184082400581320012034c0db01890186018837105e6161c7d5404f80c203dc024806b018a008431380db00f6180c30481c501323f4446a802f04121bf487a80310196004c1b187a7025a07e4027800900d202047ed82d302da287c22691cc80c301ac02280eb00c2180c06740eb808a183c067c02100f50186022802100f607140028609018a036c06780f71fa22354017820900c2004c2c280cb115a2772067c19d0e9a24ea010c02101d609440a791ca8043046401080cf1d4504668e181111d5503ae09e81191d55026604c8ea501d646f204cc0d502da3a8a000c099019e0464000404d809a0504766813d1db905060678119241104e650a8131838202c2000c1310001018e0318000813305fc00040118022026203bc01100ed04de0088940826700443cd412f802209f2095c011121d04a64128000823f21740004117880a0002087c0110e2904266508000820b004417d410380221aa207dc011095903e6008892881ef48cc00040f380221ada076c011273d0396008832881bf130400040dd8cca000206dc6510001036625f800081a7004459940d1802227aa066c011160d032e008834e819300444f740c78cd20002062c66b0001030e0088a5c8183004459a40b9897a000205bc0010b56174c56740b5800216c401b40b1802205f2057c011069102b60008011058a009c3288211060a2fcc9ea40a9942e07ac4df40a7804a287a03dd0eb008a3aa40a0813b1f4e475c7f8807f01da10eca0f86d3258601ec00440a380021294334813111b604bc872405b80b6000204ec2cf0e6e1c64112809b808a0c52046cee1001d019600085ab17d202dc51a80010b562fa449285a517dd017606b8eb880a3004c028405b862a236a02cc011061900f627d803d01b2000202bc281000100f650181e9020a174c0e9402d93c60046000805d0cd20004016805d007a004440f403d800200b4032811300d60174022803d1bfe3fc402b82511ce23fac0888ff0807b00040128065005a16ac88381f50c1e0dac01e8fdb11f607f201ec00100b2441c2d285ab00ca00b40e2803d0022044c02d80b0807b00b43c2803c80fb008c0044071879210ea032c04500e200042d5802d0756441c0fa913700ca3982038c0010b5600b402283ab0b4a009419291070d8e0d9c1b68c3d051a0afc2da8009011a01c42848c1909fe01f46d1408d909621ec21d40718756))) (q (ReplayFast.packedGroup 5 0x5e00280db002a18b431a814d0032004c01380490c1e01b40728073002d009e00280db002a18b431a814d08ee00647708023283e33ac00c804903ea01ac05d81b111f2084403180531c8603ec19786c68047004c0118008803700640098009002a006c23b80fd02b6008e2a2802280370064009849b093a0d8c00d88311e160ba403640158012007400a8027008602c2013c015004700740328501016228541978d7914fa0c9c5d984ed0b9e01ba00ec0190039008602a805e803b007422c80370012149c28d8021143e0c540988e54804313a428485311dba44443d0813b1b29007601b800501b6008405e801d143e002434585270a3614240268edd222201442c6813501fe420a010c5270012146c00e8a1f0a12013476e920b0fde0444294401d8162070402d401b81de05e40ad401589fa02e42a5400180020012003c0930151000602280070bc200640008015009207d400d8a391392201c0208e63027e451a00dc1f5062a38145dd401580921784000857f17760cbc03b4001800e178400d81210092176c00080c91472153c092893701ea1e5c0048a3105262832000c0490036001c2f080190bd20c5400a8eb9000223bc2bd8e6303d2008c069401b8bc2007418a801b03fe012418a85e1065e08840f480d2803b0cbc064401b8032178401085871d02179c01b80d5003639e400988e31766042400e4021800e00642bf85df00420efc4258eca804300642f0857f006e006c02888e317661874046401b81ae0cbc0664015862a006401080151b32006c75c8da501ea00f44c340218afe014475980158b0e39da008ce5b0b0e399a005c14901ae4c6a003c6870bc2005400c857f0092001c008802100ed001e02280490bc2002c00c85e90c8e177c2ed802701a60c542a781e904420b2408d85870e6e1cc414f875f0ec21864308856908de11641ca800701da0542013c0150656008e11e8049024a0c5401181e9135a009c52d8101020e0cdc5cb40278092070465c80f517cd008e3ab87f328a2088415381b70395002e022804914720d74005402183ea201c154945080370c5402e400185d6000200cc0c7000100561738000801b3c8c081400580b200060128001000a003406f81290b6a005400c802302ce10ec0898ec50a7e1824231808f02f24ad403e4019801a001406f8049000204a400a83ab00350056006800501be01ac2da83cd07963a3c00a80e30031006e002800d0002006c06f80490252028c452813b1d45006e000800d000a037c03585b501b6006c961802300420bd4086843b0a7e048c03e40218042008c000800d000a037c03585b5009204a47ed80910b7e) (q (ReplayFast.packedGroup 4 0xc00381e90141000e0018b94800f000c505400589ee002a000c003001a00040668049004a030408386470006033400480d308e20b2c2a9889c800300340128049000a2efc00186470002005c5ba81c1016a1c240044005800601240128005001e00340038983135e000419780e90595001e00180f500321a2c0038b76800b000c01e8011000e026c00240118022001c0838d4d0011003e001800d001e029c0128049154a2ddc06086c7020e0a8c04e400f801a191c000800f00260054024832f01a1004e009800f002f0cbc0008647002b1a4c83c87f68027012400680c30002170c06940118006003402b400f801e000c006804907010036001822b019a00343238001002207a42674011800608ac00680010c8e1a1c2e9800909da00b494e400f800603340008647099d00361158075000600945084007808a035a002c1b900cd000e01280450012005400e80190026006c00b849b093a0d8c1ca83eb0202000c002843524a2003c16580490e7201ac37a801f006900162068013064e0014044815902c20082002c013008e0824055803e800700640098017093600541f5849d081a001406d860f266a1f6424080270216012403586030046111c29281b1283e02ec37e8039042200340a98003000e0044737400d801a2462013c0db01e1) (ReplayFast.packedGroup 0 0x8a01240358001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39573 : (runProg 6 (evenMask 217) (s39573,get4 s39573 0) p39573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h43 h64 h68 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s39573 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3939 u43 43) u107 107),Z7148,(R u1 Z5 1)⟩,⟨Z926,(R Z5136 u84 84),Z7819,Z926⟩,⟨(R u38 Z1873 38),(R Z5956 u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6739 u68 68),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z287,(R (R Z4334 u43 43) u107 107),Z7283,Z287⟩,⟨(R u7 Z1145 7),(R (R Z5280 u43 43) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u58 58),(R Z6130 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3208 126),(R Z6814 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,(R Z4646 u109 109),(R Z7469 u80 80),Z440⟩,⟨Z1389,(R Z5594 u117 117),Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z6356,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3473,(R Z6902 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z695,Z5014,Z7639,Z695⟩,⟨(R u65 Z1689 65),(R Z5761 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,(R Z6542 u28 28),Z2626,Z2626⟩,⟨Z3708,(R Z7043 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4094,(R Z7188 u80 80),(R u65 Z28 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5165 u84 84) u109 109),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1933 38),(R Z5988 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z2953 121),(R Z6757 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4467,(R Z7322 u28 28),(R u7 Z316 7)⟩,⟨Z1187,(R Z5299 u117 117),Z1187,Z1187⟩,⟨Z2187,Z6188,Z2187,Z2187⟩,⟨(R Z3259 u128 128),(R (R Z6839 u28 28) u68 68),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4716 u117 117),Z7504,(R Z519 u43 43)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5626 u109 109),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2451 u109 109),Z6404,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3525,Z6931,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z722 7),(R Z5034 u109 109),(R Z7691 u28 28),(R u7 Z722 7)⟩,⟨Z1736,Z5788,Z1736,Z1736⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6586,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3759,Z7063,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4159 u84 84) u109 109),Z7216,(R u1 Z44 1)⟩,⟨Z1079,(R Z5185 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z6020 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R Z6776 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4564,Z7385,(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R (R Z5445 u43 43) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2285,Z6240,Z2285,Z2285⟩,⟨Z3351,(R Z6859 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z564 12),Z4927,(R Z7528 u28 28),(R u12 Z564 12)⟩,⟨Z1589,Z5652,Z1589,Z1589⟩,⟨Z2491,Z6438,Z2491,Z2491⟩,⟨Z3579,Z6954,Z3579,Z3579⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5065 u84 84) u109 109),(R Z7743 u28 28),(R u12 Z777 12)⟩,⟨(R Z1790 u43 43),(R (R (R Z5807 u43 43) u107 107) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2740 u61 61),Z6672,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3809,Z7084,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4220 u43 43) u107 107),(R Z7253 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5243 u117 117),Z1118,Z1118⟩,⟨(R u120 Z2062 120),Z6070,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6796 u28 28) u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R (R Z4607 u43 43) u107 107) u117 117),(R Z7440 u80 80),Z387⟩,⟨Z1369,(R (R Z5480 u43 43) u107 107),Z1369,Z1369⟩,⟨(R Z2319 u61 61),(R Z6304 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,Z6884,Z3427,Z3427⟩⟩,⟨⟨Z653,Z4981,(R Z7590 u28 28),Z653⟩,⟨Z1637,(R Z5685 u109 109),Z1637,Z1637⟩,⟨Z2560,(R Z6496 u28 28),Z2560,Z2560⟩,⟨Z3642,(R Z6995 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z864,(R Z5101 u84 84),Z7769,Z864⟩,⟨Z1831,(R (R Z5833 u109 109) u117 117),Z1831,Z1831⟩,⟨Z2836,(R Z6720 u68 68),Z2836,Z2836⟩,⟨Z3866,Z7114,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,Z7155,(R u1 Z15 1)⟩,⟨Z943,(R Z5151 u84 84),Z7827,Z943⟩,⟨Z1885,(R Z5964 u68 68),Z1885,Z1885⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6743 u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4346,(R Z7294 u80 80),(R Z296 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5285 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z6144,Z2164,Z2164⟩,⟨Z3228,(R Z6821 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u26 Z459 26),Z4651,(R Z7475 u80 80),(R u26 Z459 26)⟩,⟨Z1393,Z5610,Z1393,Z1393⟩,⟨Z2404,Z6366,Z2404,Z2404⟩,⟨Z3495,Z6911,Z3495,Z3495⟩⟩,⟨⟨(R Z701 u80 80),Z5019,(R Z7648 u28 28),(R Z701 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5766 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,(R Z6550 u28 28),Z2633,Z2633⟩,⟨Z3715,Z7048,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4115,(R Z7193 u80 80),(R u65 Z32 65)⟩,⟨Z1024,(R (R Z5170 u84 84) u109 109),Z1024,Z1024⟩,⟨(R u38 Z1945 38),(R Z5996 u68 68),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z2957 121),(R Z6761 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4486,Z7347,(R u71 Z320 71)⟩,⟨Z1203,Z5306,Z1203,Z1203⟩,⟨Z2254,Z6200,Z2254,Z2254⟩,⟨Z3318,(R (R Z6843 u28 28) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4908 u84 84),(R Z7512 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5631 u109 109),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2459,(R Z6412 u28 28),Z2459,Z2459⟩,⟨Z3545,(R (R Z6936 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),(R Z5038 u117 117),Z7705,(R u71 Z745 71)⟩,⟨Z1758,(R (R (R (R Z5792 u43 43) u107 107) u109 109) u117 117),Z1758,Z1758⟩,⟨(R u116 Z2700 116),Z6610,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3775,(R Z7069 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4170 u84 84),Z7224,(R u65 Z68 65)⟩,⟨Z1095,(R Z5192 u84 84),Z1095,Z1095⟩,⟨(R u71 Z2013 71),Z6036,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4587,(R (R Z7401 u28 28) u80 80),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5453,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6256 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3372,(R Z6864 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z606,Z4931,Z7539,Z606⟩,⟨(R Z1601 u93 93),Z5670,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6452,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3595,Z6965,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5069 u84 84) u117 117),(R Z7749 u28 28),(R u1 Z817 1)⟩,⟨Z1814,(R (R (R Z5813 u43 43) u107 107) u117 117),Z1814,Z1814⟩,⟨(R Z2745 u61 61),Z6688,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3830,Z7089,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z194,Z4226,Z7265,Z194⟩,⟨Z1124,(R Z5250 u109 109),Z1124,Z1124⟩,⟨(R u120 Z2075 120),Z6084,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u116 Z3117 116),(R Z6800 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4616 u43 43) u107 107),(R (R Z7447 u28 28) u80 80),(R u1 Z398 1)⟩,⟨Z1374,Z5489,Z1374,Z1374⟩,⟨(R u62 Z2351 62),(R Z6316 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3434,Z6888,Z3434,Z3434⟩⟩,⟨⟨Z661,(R Z4987 u117 117),(R Z7594 u28 28),Z661⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5694 u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6508,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3649,Z7004,Z3649,Z3649⟩⟩,⟨⟨(R u26 Z879 26),(R Z5120 u84 84),Z7782,(R u26 Z879 26)⟩,⟨(R Z1844 u52 52),Z5842,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2842,(R Z6725 u68 68),Z2842,Z2842⟩,⟨Z3875,(R Z7128 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4081,Z7163,(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5156 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5972 u68 68) u80 80),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6748 u68 68),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z303 7),Z4431,(R Z7299 u80 80),(R u7 Z303 7)⟩,⟨(R u71 Z1167 71),(R Z5290 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,Z6160,Z2171,Z2171⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6826 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4667,(R Z7483 u80 80),(R Z488 u76 76)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5617 u43 43) u107 107) u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2425,Z6376,Z2425,Z2425⟩,⟨Z3503,Z6920,Z3503,Z3503⟩⟩,⟨⟨Z705,(R (R Z5023 u43 43) u107 107),Z7673,Z705⟩,⟨(R u65 Z1704 65),Z5772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2645 116),(R Z6560 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3738,Z7055,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4121 u84 84),(R Z7197 u80 80),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5174 u84 84) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z6004 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z6767 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4500 u117 117),(R Z7357 u28 28),(R u71 Z325 71)⟩,⟨(R Z1208 u56 56),Z5431,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u12 Z2258 12),Z6210,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3322,(R Z6848 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4913 u84 84) u109 109),Z7517,(R u12 Z548 12)⟩,⟨Z1560,Z5638,Z1560,Z1560⟩,⟨(R Z2475 u64 64),Z6420,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3563,(R Z6940 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z751 71),(R Z5052 u117 117),Z7727,(R u71 Z751 71)⟩,⟨Z1762,(R (R Z5797 u43 43) u107 107),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6634,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3782,(R Z7073 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4184 u84 84),Z7241,(R Z87 u68 68)⟩,⟨Z1105,(R Z5218 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6048,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),(R (R Z6787 u68 68) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4594 u43 43) u107 107),(R (R Z7413 u28 28) u80 80),(R u7 Z341 7)⟩,⟨Z1341,Z5468,Z1341,Z1341⟩,⟨Z2299,Z6270,Z2299,Z2299⟩,⟨Z3378,(R Z6869 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z621,Z4956,Z7557,Z621⟩,⟨(R Z1605 u93 93),(R (R Z5674 u43 43) u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2512 57),Z6468,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R Z5090 u84 84),(R Z7755 u28 28),(R u65 Z845 65)⟩,⟨Z1818,(R Z5821 u109 109),Z1818,Z1818⟩,⟨(R u62 Z2781 62),Z6708,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,Z7096,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4239 u117 117),Z7269,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R (R Z5268 u43 43) u107 107),Z1128,Z1128⟩,⟨(R u57 Z2089 57),Z6104,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6806 u68 68),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4623 u109 109),(R (R Z7452 u28 28) u80 80),(R u65 Z421 65)⟩,⟨Z1378,Z5498,Z1378,Z1378⟩,⟨(R u62 Z2360 62),(R Z6332 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3451,Z6892,Z3451,Z3451⟩⟩,⟨⟨(R Z676 u30 30),(R Z4994 u109 109),Z7607,(R Z676 u30 30)⟩,⟨(R u1 Z1663 1),Z5707,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2590 116),Z6518,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3663,Z7018,Z3663,Z3663⟩⟩,⟨⟨Z909,(R Z5125 u84 84),Z7791,Z909⟩,⟨Z1849,(R Z5848 u117 117),Z1849,Z1849⟩,⟨(R u120 Z2856 120),(R Z6731 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3879,(R Z7132 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4087 u43 43) u107 107),Z7175,(R u65 Z23 65)⟩,⟨Z971,(R (R (R Z5160 u43 43) u84 84) u107 107),Z971,Z971⟩,⟨(R u38 Z1927 38),(R Z5980 u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6753 u68 68),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4443,Z7308,(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),(R Z5294 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,Z6178,Z2180,Z2180⟩,⟨Z3254,(R Z6833 u68 68),Z3254,Z3254⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4706,Z7497,(R (R Z492 u76 76) u90 90)⟩,⟨(R u29 Z1461 29),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2437,Z6386,Z2437,Z2437⟩,⟨Z3512,Z6924,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5028 u43 43) u107 107),Z7684,(R u7 Z714 7)⟩,⟨(R u38 Z1724 38),Z5777,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2651,Z6576,Z2651,Z2651⟩,⟨Z3754,Z7059,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4139 u84 84),Z7204,(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5179 u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z6012 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6772 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4555 u43 43) u107 107),Z7377,(R u71 Z329 71)⟩,⟨Z1222,Z5438,Z1222,Z1222⟩,⟨(R u12 Z2262 12),Z6220,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3333,(R Z6852 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z555 12),(R Z4919 u84 84),(R Z7524 u28 28),(R u12 Z555 12)⟩,⟨Z1584,Z5645,Z1584,Z1584⟩,⟨(R Z2480 u64 64),Z6430,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3569,Z6948,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z770 12),(R Z5060 u84 84),(R Z7736 u28 28),(R u12 Z770 12)⟩,⟨Z1768,(R (R Z5802 u43 43) u107 107),Z1768,Z1768⟩,⟨Z2729,Z6652,Z2729,Z2729⟩,⟨Z3803,(R Z7077 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4208,(R Z7249 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R Z5239 u109 109),Z1112,Z1112⟩,⟨Z2030,Z6058,Z2030,Z2030⟩,⟨(R Z3069 u107 107),(R (R Z6792 u68 68) u80 80),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4600 u43 43) u107 107),(R Z7428 u80 80),(R u71 Z363 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R (R Z5475 u43 43) u107 107),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2310,Z6292,Z2310,Z2310⟩,⟨Z3386,(R Z6874 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4961,Z7581,(R (R Z649 u93 93) u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5679 u43 43) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6480,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,Z6986,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z853 65),(R Z5095 u84 84),(R Z7760 u28 28),(R u65 Z853 65)⟩,⟨Z1823,(R Z5826 u109 109),Z1823,Z1823⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6716 u68 68) u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3861,Z7103,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4252,Z7278,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6114,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3204 126),(R Z6810 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4630 u109 109),(R Z7463 u80 80),(R u65 Z428 65)⟩,⟨Z1385,Z5508,Z1385,Z1385⟩,⟨(R u62 Z2367 62),(R Z6348 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3469,Z6896,Z3469,Z3469⟩⟩,⟨⟨Z684,Z5000,Z7623,Z684⟩,⟨(R u1 Z1674 1),(R (R Z5756 u43 43) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2602 116),Z6532,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3689,Z7039,Z3689,Z3689⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5130 u84 84) u109 109),Z7804,(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1856 116),(R Z5859 u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 Z2860 120),(R Z6735 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3883,Z7142,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4052 u84 84),Z7152,(R u1 Z6 1)⟩,⟨Z938,(R (R (R Z5148 u43 43) u84 84) u107 107),Z7822,Z938⟩,⟨(R u38 Z1876 38),(R Z5958 u68 68),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6740 u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z290,(R (R Z4336 u43 43) u107 107),Z7287,Z290⟩,⟨(R u7 Z1146 7),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u58 58),(R Z6132 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3209 126),(R Z6815 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4647 u109 109),(R Z7470 u80 80),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1390,Z5596,Z1390,Z1390⟩,⟨(R (R Z2396 u102 102) u109 109),Z6358,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3488,Z6903,Z3488,Z3488⟩⟩,⟨⟨Z696,Z5015,(R Z7643 u28 28),Z696⟩,⟨(R u65 Z1692 65),(R Z5762 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R Z6544 u28 28),Z2629,Z2629⟩,⟨Z3710,Z7044,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4105 u117 117),(R Z7189 u80 80),(R u65 Z29 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5166 u84 84) u109 109),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u38 Z1934 38),(R (R Z5990 u28 28) u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2954 121),(R Z6758 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4478 u43 43) u107 107),Z7326,(R u7 Z317 7)⟩,⟨Z1193,Z5301,Z1193,Z1193⟩,⟨Z2188,Z6192,Z2188,Z2188⟩,⟨(R Z3260 u128 128),(R (R Z6840 u28 28) u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z531,(R Z4719 u117 117),Z7505,Z531⟩,⟨(R u126 Z1541 126),(R Z5627 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2452 u107 107),Z6406,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3527,(R Z6932 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z723 7),(R Z5035 u109 109),(R Z7693 u28 28),(R u7 Z723 7)⟩,⟨Z1746,(R (R (R Z5789 u43 43) u107 107) u109 109),Z1746,Z1746⟩,⟨(R u116 Z2694 116),Z6592,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3760,Z7064,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u84 84),(R Z7217 u28 28),(R u1 Z45 1)⟩,⟨Z1082,(R Z5186 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R Z6028 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R (R Z6779 u68 68) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,Z4567,Z7387,Z334⟩,⟨(R u121 Z1276 121),(R Z5446 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2289 u107 107),Z6244,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3353,(R Z6860 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4928 u43 43) u107 107),(R Z7530 u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1597,(R (R Z5663 u43 43) u107 107),Z1597,Z1597⟩,⟨(R Z2501 u128 128),Z6440,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3589,Z6955,Z3589,Z3589⟩⟩,⟨⟨Z782,(R Z5066 u84 84),(R Z7744 u28 28),Z782⟩,⟨(R Z1791 u43 43),(R (R Z5809 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2741 u61 61),Z6674,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3823,(R Z7085 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4221 u109 109),(R Z7256 u28 28),(R u12 Z158 12)⟩,⟨Z1119,Z5245,Z1119,Z1119⟩,⟨(R u120 Z2064 120),Z6076,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6797 u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4608 u43 43) u107 107) u117 117),(R (R Z7444 u28 28) u80 80),(R u1 Z389 1)⟩,⟨Z1370,(R Z5486 u109 109),Z1370,Z1370⟩,⟨(R Z2320 u61 61),(R Z6308 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,Z6885,Z3428,Z3428⟩⟩,⟨⟨Z654,(R (R Z4982 u43 43) u107 107),(R Z7591 u28 28),Z654⟩,⟨Z1643,(R Z5686 u109 109),Z1643,Z1643⟩,⟨Z2570,Z6498,Z2570,Z2570⟩,⟨Z3644,(R Z6996 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u26 Z873 26),(R Z5117 u84 84),Z7772,(R u26 Z873 26)⟩,⟨Z1833,(R (R Z5834 u109 109) u117 117),Z1833,Z1833⟩,⟨Z2837,(R (R Z6721 u28 28) u68 68),Z2837,Z2837⟩,⟨Z3868,(R Z7118 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4071,Z7158,(R u1 Z16 1)⟩,⟨Z954,(R Z5152 u84 84),Z7843,Z954⟩,⟨Z1897,(R Z5966 u68 68),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6744 u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4356 u117 117),(R Z7295 u80 80),(R Z297 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5286 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z6148,Z2166,Z2166⟩,⟨Z3229,(R Z6822 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z473,Z4654,(R Z7476 u80 80),Z473⟩,⟨Z1427,(R Z5613 u117 117),Z1427,Z1427⟩,⟨Z2409,Z6368,Z2409,Z2409⟩,⟨Z3498,Z6913,Z3498,Z3498⟩⟩,⟨⟨(R Z702 u80 80),Z5020,Z7654,(R Z702 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5767 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),(R Z6552 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,Z7049,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R Z7194 u80 80),(R u65 Z33 65)⟩,⟨(R u29 Z1025 29),(R (R Z5171 u84 84) u109 109),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u38 Z1950 38),(R Z5998 u68 68),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z2958 121),(R Z6763 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4490,(R Z7354 u28 28),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),(R Z5308 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u12 Z2255 12),Z6202,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3319,(R (R Z6844 u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4909 u84 84),Z7513,(R (R Z544 u76 76) u107 107)⟩,⟨Z1553,Z5632,Z1553,Z1553⟩,⟨Z2461,Z6414,Z2461,Z2461⟩,⟨Z3546,(R Z6937 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),Z5040,Z7708,(R u71 Z746 71)⟩,⟨(R Z1759 u102 102),(R (R (R Z5794 u43 43) u107 107) u109 109),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6614,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3776,(R Z7070 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4171 u84 84),Z7227,(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),Z5210,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),Z6040,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R (R Z6784 u68 68) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4590 u43 43) u107 107) u109 109),(R Z7405 u80 80),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5464 u43 43) u107 107),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6260,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3373,(R Z6865 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u29 Z609 29),(R Z4933 u117 117),Z7542,(R u29 Z609 29)⟩,⟨(R Z1602 u93 93),Z5671,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6456 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3596,Z6966,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R Z5071 u84 84),(R Z7750 u28 28),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),(R (R Z5816 u43 43) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2772,Z6690,Z2772,Z2772⟩,⟨Z3833,Z7090,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4227,Z7266,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z5254 u117 117),Z1125,Z1125⟩,⟨(R u120 Z2076 120),Z6092,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3120 u128 128),(R Z6801 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4618 u43 43) u107 107),(R (R Z7448 u28 28) u80 80),(R u1 Z402 1)⟩,⟨Z1375,Z5492,Z1375,Z1375⟩,⟨(R u62 Z2354 62),(R Z6324 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,Z6889,Z3437,Z3437⟩⟩,⟨⟨Z663,Z4989,(R Z7596 u28 28),Z663⟩,⟨(R (R Z1657 u80 80) u128 128),Z5696,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2585 u58 58),Z6512,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3651,Z7009,Z3651,Z3651⟩⟩,⟨⟨(R u26 Z882 26),(R Z5121 u84 84),Z7783,(R u26 Z882 26)⟩,⟨Z1845,(R Z5843 u117 117),Z1845,Z1845⟩,⟨(R Z2848 u56 56),(R Z6726 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3876,(R Z7129 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4082,Z7167,(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R (R (R Z5157 u43 43) u84 84) u107 107) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5974 u68 68),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),(R (R Z6749 u68 68) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4434 u43 43) u107 107),(R Z7300 u80 80),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5291 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,Z6168,Z2173,Z2173⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6829 u28 28) u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4679 u117 117),(R Z7485 u80 80),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5618 u43 43) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2426 u43 43),Z6380,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3505,Z6921,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5024 u43 43) u107 107),Z7674,(R u7 Z707 7)⟩,⟨Z1706,Z5773,Z1706,Z1706⟩,⟨(R u116 Z2646 116),(R Z6566 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3739,Z7056,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4122 u84 84),(R Z7198 u80 80),(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),(R Z5176 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),(R Z6006 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4506,(R Z7358 u28 28),(R u71 Z326 71)⟩,⟨Z1210,(R (R Z5434 u43 43) u107 107),Z1210,Z1210⟩,⟨Z2259,Z6212,Z2259,Z2259⟩,⟨Z3323,(R Z6849 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u12 Z550 12),(R Z4914 u84 84),Z7518,(R u12 Z550 12)⟩,⟨(R u29 Z1566 29),(R Z5639 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2477 u64 64),Z6422,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3564,(R Z6942 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z754 u80 80),(R Z5053 u117 117),(R Z7733 u28 28),(R Z754 u80 80)⟩,⟨(R Z1763 u102 102),(R (R (R Z5798 u43 43) u107 107) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6636,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3783,(R Z7074 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z88,(R Z4187 u84 84),Z7242,Z88⟩,⟨Z1106,Z5221,Z1106,Z1106⟩,⟨(R u71 Z2022 71),Z6052,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3055 121),(R (R Z6788 u68 68) u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4595 u43 43) u107 107),(R Z7417 u80 80),(R u7 Z342 7)⟩,⟨Z1358,Z5471,Z1358,Z1358⟩,⟨Z2302,Z6272,Z2302,Z2302⟩,⟨Z3382,(R Z6870 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z626,(R (R Z4957 u43 43) u107 107),(R Z7568 u28 28),Z626⟩,⟨Z1606,(R (R Z5675 u43 43) u107 107),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6470,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z6977,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),(R Z5092 u84 84),(R Z7756 u28 28),(R u65 Z847 65)⟩,⟨Z1819,(R Z5822 u109 109),Z1819,Z1819⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6713 u68 68),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3858,(R Z7097 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4240 u117 117),Z7273,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5269 u109 109),Z1129,Z1129⟩,⟨(R Z2105 u43 43),Z6108,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3197 126),(R Z6807 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4624 u109 109),(R Z7455 u80 80),(R u65 Z422 65)⟩,⟨Z1379,Z5502,Z1379,Z1379⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6334 u80 80),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3454,Z6893,Z3454,Z3454⟩⟩,⟨⟨(R Z677 u30 30),Z4995,Z7608,(R Z677 u30 30)⟩,⟨(R u1 Z1666 1),(R (R (R Z5753 u43 43) u107 107) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2592,Z6522,Z2592,Z2592⟩,⟨Z3668,Z7026,Z3668,Z3668⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5126 u84 84),Z7793,(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1850 116),(R Z5849 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 Z2857 120),(R Z6732 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3880,(R Z7133 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4088 u43 43) u107 107),Z7181,(R u65 Z25 65)⟩,⟨Z973,(R (R (R (R Z5161 u43 43) u84 84) u107 107) u117 117),Z973,Z973⟩,⟨(R u38 Z1928 38),(R Z5982 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2949 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4447,Z7309,(R u7 Z311 7)⟩,⟨(R u71 Z1175 71),Z5296,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,Z6180,Z2183,Z2183⟩,⟨Z3256,(R Z6834 u68 68),Z3256,Z3256⟩⟩,⟨⟨Z493,Z4707,Z7501,Z493⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R Z5623 u43 43) u107 107),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6390,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3519,Z6925,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R Z5029 u109 109),(R Z7688 u28 28),(R u7 Z716 7)⟩,⟨(R u38 Z1725 38),Z5778,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2656,Z6578,Z2656,Z2656⟩,⟨Z3756,Z7060,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4142 u84 84),(R Z7205 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5181 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z6014 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6773 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4556 u43 43) u107 107),Z7379,(R u71 Z330 71)⟩,⟨(R u120 Z1223 120),(R Z5439 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2279,Z6224,Z2279,Z2279⟩,⟨Z3337,(R Z6856 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z557 12),(R Z4920 u84 84),(R Z7525 u28 28),(R u12 Z557 12)⟩,⟨Z1585,Z5646,Z1585,Z1585⟩,⟨Z2481,Z6432,Z2481,Z2481⟩,⟨Z3570,(R Z6949 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z771 12),(R Z5061 u84 84),(R Z7737 u28 28),(R u12 Z771 12)⟩,⟨Z1771,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1771,Z1771⟩,⟨Z2731,Z6656,Z2731,Z2731⟩,⟨Z3805,(R Z7078 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4215,(R Z7250 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,Z5240,Z1113,Z1113⟩,⟨(R u38 Z2041 38),Z6060,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3071,(R Z6793 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4602 u43 43) u107 107),(R Z7430 u80 80),(R u71 Z364 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R (R Z5476 u43 43) u107 107),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2313,(R Z6294 u80 80),Z2313,Z2313⟩,⟨Z3388,(R Z6875 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4962 u117 117),Z7584,(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5680 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6484,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z6988,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),(R Z5096 u84 84),(R Z7762 u28 28),(R u65 Z854 65)⟩,⟨Z1825,(R (R Z5828 u109 109) u117 117),Z1825,Z1825⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6717 u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3862,Z7106,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z247,Z4319,Z7279,Z247⟩,⟨(R u7 Z1139 7),(R (R (R Z5277 u43 43) u107 107) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨(R u126 Z3205 126),(R Z6811 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4635 u109 109) u117 117),(R Z7464 u80 80),(R u65 Z430 65)⟩,⟨Z1386,Z5588,Z1386,Z1386⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6350,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3470,Z6897,Z3470,Z3470⟩⟩,⟨⟨Z685,Z5001,Z7627,Z685⟩,⟨(R u1 Z1675 1),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2605,(R Z6534 u28 28),Z2605,Z2605⟩,⟨Z3691,Z7040,Z3691,Z3691⟩⟩,⟨⟨(R Z915 u90 90),(R Z5131 u84 84),Z7808,(R Z915 u90 90)⟩,⟨(R u116 Z1858 116),(R Z5864 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2868,(R Z6736 u68 68),Z2868,Z2868⟩,⟨Z3885,Z7145,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4054,Z7153,(R u1 Z7 1)⟩,⟨Z940,(R (R Z5149 u84 84) u109 109),Z7823,Z940⟩,⟨(R u38 Z1877 38),(R Z5960 u68 68),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6741 u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z294,(R Z4340 u109 109),Z7289,Z294⟩,⟨(R u7 Z1148 7),(R (R Z5283 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u58 58),Z6136,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6818 u68 68),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4648 u109 109),(R Z7471 u80 80),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1391,Z5597,Z1391,Z1391⟩,⟨Z2401,Z6360,Z2401,Z2401⟩,⟨Z3489,Z6905,Z3489,Z3489⟩⟩,⟨⟨(R Z699 u80 80),Z5016,(R Z7645 u28 28),(R Z699 u80 80)⟩,⟨(R u65 Z1694 65),(R Z5763 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2631,(R Z6546 u28 28),Z2631,Z2631⟩,⟨Z3712,Z7046,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4108 u117 117),(R Z7191 u80 80),(R u65 Z30 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5167 u84 84) u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1937 38),(R (R Z5992 u28 28) u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2955 121),(R Z6759 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4480 u43 43) u107 107),(R Z7333 u28 28),(R u71 Z318 71)⟩,⟨Z1194,Z5302,Z1194,Z1194⟩,⟨Z2242,(R Z6194 u28 28),Z2242,Z2242⟩,⟨(R Z3261 u128 128),(R (R Z6841 u28 28) u68 68),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4904 u84 84),Z7506,(R Z540 u76 76)⟩,⟨(R u126 Z1542 126),(R (R Z5628 u109 109) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6408,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3531,(R Z6933 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),Z5036,(R Z7696 u28 28),(R u7 Z725 7)⟩,⟨Z1752,(R (R (R Z5790 u43 43) u107 107) u109 109),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6600,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3762,Z7065,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4163 u84 84),Z7221,(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5188 u84 84) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6030,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R (R Z6780 u68 68) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4576 u117 117),(R Z7398 u80 80),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5449,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6248,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3357,(R Z6862 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4929 u109 109),Z7533,Z599⟩,⟨Z1598,Z5667,Z1598,Z1598⟩,⟨(R (R Z2503 u80 80) u128 128),Z6448,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3591,Z6958,Z3591,Z3591⟩⟩,⟨⟨Z811,(R Z5067 u84 84),(R Z7745 u28 28),Z811⟩,⟨Z1792,(R (R Z5810 u43 43) u107 107),Z1792,Z1792⟩,⟨(R Z2743 u61 61),Z6680,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3824,Z7087,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4223 u109 109),Z7259,(R u12 Z161 12)⟩,⟨Z1121,Z5246,Z1121,Z1121⟩,⟨(R u120 Z2073 120),Z6080,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u116 Z3105 116),(R Z6798 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4614 u43 43) u107 107),(R (R Z7445 u28 28) u80 80),(R u1 Z392 1)⟩,⟨Z1372,(R Z5487 u109 109),Z1372,Z1372⟩,⟨(R Z2321 u61 61),(R (R Z6310 u28 28) u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,(R Z6886 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z656,(R Z4983 u109 109),(R Z7592 u28 28),Z656⟩,⟨(R Z1654 u128 128),Z5691,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6500,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3645,(R Z6997 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5118 u43 43) u84 84) u107 107),Z7776,(R u26 Z875 26)⟩,⟨Z1836,(R Z5837 u109 109),Z1836,Z1836⟩,⟨Z2839,(R Z6723 u68 68),Z2839,Z2839⟩,⟨Z3873,Z7122,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4074,Z7159,(R u1 Z17 1)⟩,⟨Z958,(R (R Z5153 u84 84) u117 117),Z958,Z958⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5968 u68 68),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u120 Z2920 120),(R Z6745 u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4364,(R (R Z7297 u28 28) u80 80),(R Z298 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5287 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2167,Z6152,Z2167,Z2167⟩,⟨Z3230,(R Z6823 u68 68),Z3230,Z3230⟩⟩,⟨⟨Z484,(R Z4660 u117 117),(R Z7478 u80 80),Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5615,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2415,Z6370,Z2415,Z2415⟩,⟨Z3500,Z6918,Z3500,Z3500⟩⟩,⟨⟨Z703,(R (R (R Z5021 u43 43) u107 107) u109 109),Z7661,Z703⟩,⟨(R u65 Z1701 65),Z5768,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2642 116),(R Z6554 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3735,Z7050,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4119,(R Z7195 u80 80),(R u65 Z34 65)⟩,⟨(R u29 Z1032 29),(R Z5172 u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1977,(R Z6000 u68 68),Z1977,Z1977⟩,⟨(R u121 Z2959 121),(R (R Z6764 u68 68) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4494,(R Z7355 u28 28),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),(R Z5309 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2256,Z6204,Z2256,Z2256⟩,⟨Z3320,(R (R Z6845 u28 28) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z545 u107 107),(R Z4911 u84 84),Z7515,(R Z545 u107 107)⟩,⟨(R u29 Z1554 29),(R Z5634 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2463,Z6416,Z2463,Z2463⟩,⟨Z3547,(R Z6938 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R Z5043 u117 117),Z7713,(R u71 Z748 71)⟩,⟨(R Z1760 u102 102),(R (R (R Z5795 u43 43) u107 107) u109 109),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6620,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3778,(R Z7071 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4176 u84 84) u117 117),Z7232,(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),(R (R Z5213 u43 43) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2018 71),(R Z6044 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3045 121),(R (R Z6785 u68 68) u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4591 u43 43) u107 107) u109 109),(R Z7407 u80 80),(R u7 Z339 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5466,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z2294 u76 76),Z6264,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3375,(R Z6866 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u29 Z615 29),Z4935,Z7547,(R u29 Z615 29)⟩,⟨(R Z1603 u93 93),(R (R (R Z5672 u43 43) u107 107) u109 109),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2507,Z6460,Z2507,Z2507⟩,⟨Z3610,(R Z6972 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R Z5072 u84 84),(R Z7751 u28 28),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R Z5817 u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2777 62),Z6698,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,Z7091,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4230,Z7267,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z5256,Z1126,Z1126⟩,⟨(R Z2078 u102 102),Z6100,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6802 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4619 u43 43) u107 107),(R (R Z7449 u28 28) u80 80),(R u65 Z415 65)⟩,⟨Z1376,Z5493,Z1376,Z1376⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6326 u80 80),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3441,Z6890,Z3441,Z3441⟩⟩,⟨⟨Z667,Z4990,Z7599,Z667⟩,⟨(R (R Z1658 u80 80) u128 128),Z5700,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6514,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3656,Z7012,Z3656,Z3656⟩⟩,⟨⟨Z887,(R Z5122 u84 84),Z7784,Z887⟩,⟨Z1846,Z5845,Z1846,Z1846⟩,⟨(R Z2849 u56 56),(R Z6727 u68 68),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3877,(R Z7130 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,Z7169,(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5158 u43 43) u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1925 38),(R Z5976 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z2940 57),(R Z6750 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4435 u43 43) u107 107),(R Z7301 u80 80),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),Z5292,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2175,Z6172,Z2175,Z2175⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6831 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4687,(R Z7491 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5619 u43 43) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2427 u43 43),Z6382,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3506,(R Z6922 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5025 u43 43) u107 107) u117 117),Z7675,(R u7 Z710 7)⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨(R u116 Z2647 116),(R Z6568 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3741,Z7057,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4123 u84 84),(R Z7199 u80 80),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R Z5177 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),(R Z6008 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z6770 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4510,(R Z7359 u28 28),(R u71 Z327 71)⟩,⟨(R u120 Z1212 120),(R Z5435 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u12 Z2260 12),Z6216,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3326,(R Z6850 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z551 12),(R Z4915 u84 84),(R Z7522 u28 28),(R u12 Z551 12)⟩,⟨(R u29 Z1568 29),Z5642,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2478 u64 64),Z6424,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3566,Z6946,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z759 12),Z5056,(R Z7734 u28 28),(R u12 Z759 12)⟩,⟨(R Z1764 u102 102),(R (R Z5800 u43 43) u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2722,Z6638,Z2722,Z2722⟩,⟨Z3787,(R Z7075 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4203,Z7244,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1107,Z5237,Z1107,Z1107⟩,⟨(R u71 Z2023 71),Z6054,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3057 121),(R (R Z6789 u68 68) u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4596 u43 43) u107 107),(R Z7419 u80 80),(R u7 Z343 7)⟩,⟨Z1360,(R (R (R Z5473 u43 43) u107 107) u109 109),Z1360,Z1360⟩,⟨Z2304,Z6276,Z2304,Z2304⟩,⟨Z3384,(R Z6871 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z646 u93 93),(R Z4958 u109 109),Z7572,(R Z646 u93 93)⟩,⟨Z1614,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6472,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z6978,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5093 u43 43) u84 84) u107 107),(R Z7758 u28 28),(R u65 Z849 65)⟩,⟨Z1820,(R Z5823 u109 109),Z1820,Z1820⟩,⟨(R u62 Z2790 62),(R Z6714 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,Z7101,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,Z7274,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z6110 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),(R (R Z6808 u28 28) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4626 u109 109),(R Z7457 u80 80),(R u65 Z424 65)⟩,⟨Z1381,(R Z5504 u117 117),Z1381,Z1381⟩,⟨(R u62 Z2364 62),(R Z6336 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,Z6894,Z3456,Z3456⟩⟩,⟨⟨(R Z678 u30 30),Z4997,Z7613,(R Z678 u30 30)⟩,⟨(R u1 Z1668 1),(R (R Z5754 u43 43) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2598 116),Z6524,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3675,Z7037,Z3675,Z3675⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5128 u84 84),Z7798,(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1852 116),Z5852,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 Z2858 120),(R (R Z6733 u68 68) u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3881,Z7139,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4091 u109 109),Z7182,(R u65 Z26 65)⟩,⟨Z976,(R (R (R Z5163 u43 43) u84 84) u107 107),Z976,Z976⟩,⟨(R u38 Z1930 38),(R Z5984 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z2950 121),(R Z6755 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4456 u117 117),Z7314,(R u7 Z314 7)⟩,⟨Z1177,Z5297,Z1177,Z1177⟩,⟨Z2185,Z6182,Z2185,Z2185⟩,⟨Z3257,(R Z6835 u68 68),Z3257,Z3257⟩⟩,⟨⟨(R u12 Z496 12),(R Z4713 u117 117),(R Z7502 u28 28),(R u12 Z496 12)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R Z5624 u43 43) u107 107),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6392,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3521,Z6926,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R Z5030 u109 109),(R Z7689 u28 28),(R u7 Z719 7)⟩,⟨Z1726,(R Z5784 u117 117),Z1726,Z1726⟩,⟨Z2658,Z6580,Z2658,Z2658⟩,⟨Z3757,Z7061,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4154 u43 43) u84 84) u107 107),Z7209,(R u1 Z42 1)⟩,⟨Z1076,(R Z5182 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z6016 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6774 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4559 u109 109),Z7383,(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),Z5441,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2280,Z6232,Z2280,Z2280⟩,⟨Z3339,(R Z6857 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z559 12),Z4922,(R Z7526 u28 28),(R u12 Z559 12)⟩,⟨Z1586,(R Z5648 u117 117),Z1586,Z1586⟩,⟨Z2482,Z6434,Z2482,Z2482⟩,⟨Z3572,Z6952,Z3572,Z3572⟩⟩,⟨⟨Z774,(R Z5063 u84 84),(R Z7741 u28 28),Z774⟩,⟨(R Z1787 u43 43),(R (R Z5805 u43 43) u107 107),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2735,Z6658,Z2735,Z2735⟩,⟨Z3806,(R Z7079 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4218 u43 43) u107 107),(R Z7251 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨(R Z2055 u56 56),(R Z6062 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6794 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4603 u43 43) u107 107),(R (R Z7434 u28 28) u80 80),(R u71 Z370 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R (R (R Z5477 u43 43) u107 107) u117 117),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2316 u61 61),(R Z6296 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,(R Z6878 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4964,(R Z7588 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨Z1633,(R Z5682 u109 109),Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z6492,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z6993 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R Z5097 u84 84),(R Z7763 u28 28),(R u65 Z856 65)⟩,⟨Z1827,(R Z5830 u109 109),Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z6718 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,Z7107,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4322,Z7280,(R u38 Z267 38)⟩,⟨(R u7 Z1141 7),(R (R Z5278 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2141,Z6124,Z2141,Z2141⟩,⟨(R u126 Z3206 126),(R Z6812 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4636 u109 109) u117 117),(R Z7465 u80 80),(R u65 Z431 65)⟩,⟨Z1387,(R (R Z5589 u43 43) u107 107),Z1387,Z1387⟩,⟨(R u126 Z2386 126),Z6352,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,Z6898,Z3471,Z3471⟩⟩,⟨⟨Z686,(R (R Z5012 u43 43) u107 107),(R Z7633 u28 28),Z686⟩,⟨(R u1 Z1677 1),(R (R Z5759 u43 43) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2611,(R Z6536 u28 28),Z2611,Z2611⟩,⟨Z3696,Z7041,Z3696,Z3696⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5132 u84 84),Z7812,(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1866 u68 68),(R Z5871 u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2869,(R Z6737 u68 68),Z2869,Z2869⟩,⟨Z3886,Z7146,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4056,Z7154,(R u1 Z13 1)⟩,⟨Z942,(R Z5150 u84 84),Z7824,Z942⟩,⟨(R u38 Z1879 38),(R Z5962 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 Z2914 120),(R Z6742 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4344,(R Z7293 u80 80),(R Z295 u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z5284 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u58 58),Z6138,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3211,(R (R Z6819 u28 28) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4650,(R Z7474 u80 80),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1392,(R (R Z5608 u43 43) u107 107),Z1392,Z1392⟩,⟨Z2403,(R Z6362 u28 28),Z2403,Z2403⟩,⟨Z3491,Z6906,Z3491,Z3491⟩⟩,⟨⟨(R Z700 u80 80),(R Z5017 u117 117),(R Z7646 u28 28),(R Z700 u80 80)⟩,⟨(R u65 Z1695 65),(R (R Z5764 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z6548 u28 28),Z2632,Z2632⟩,⟨Z3713,Z7047,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4113,(R (R Z7192 u28 28) u80 80),(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1023,Z1023⟩,⟨(R u38 Z1943 38),(R Z5994 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u121 Z2956 121),(R Z6760 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4484 u109 109),Z7337,(R u71 Z319 71)⟩,⟨Z1199,Z5305,Z1199,Z1199⟩,⟨Z2253,(R Z6196 u28 28),Z2253,Z2253⟩,⟨Z3317,(R (R Z6842 u28 28) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4906 u84 84),Z7508,(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R Z5630 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,(R Z6410 u28 28),Z2454,Z2454⟩,⟨Z3534,(R Z6934 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),Z5037,Z7699,(R u71 Z742 71)⟩,⟨Z1753,(R (R (R Z5791 u43 43) u107 107) u109 109),Z1753,Z1753⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6602,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3763,(R Z7068 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4167 u84 84),Z7223,(R u65 Z67 65)⟩,⟨Z1089,(R (R Z5189 u84 84) u117 117),Z1089,Z1089⟩,⟨(R u71 Z2012 71),Z6032,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),(R (R Z6782 u68 68) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4582,(R Z7400 u80 80),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5452,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6252,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3359,(R Z6863 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u29 Z605 29),Z4930,Z7535,(R u29 Z605 29)⟩,⟨(R Z1600 u93 93),(R Z5668 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6450,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3593,(R Z6961 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R Z5068 u84 84),(R Z7748 u28 28),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R (R (R Z5812 u43 43) u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2744 u61 61),Z6686,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3825,Z7088,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z164,(R Z4224 u109 109),Z7261,Z164⟩,⟨Z1123,(R (R Z5249 u43 43) u107 107),Z1123,Z1123⟩,⟨Z2074,Z6082,Z2074,Z2074⟩,⟨(R u116 Z3106 116),(R Z6799 u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4615 u43 43) u107 107),(R (R Z7446 u28 28) u80 80),(R u1 Z396 1)⟩,⟨Z1373,Z5488,Z1373,Z1373⟩,⟨Z2348,(R (R Z6312 u28 28) u80 80),Z2348,Z2348⟩,⟨Z3433,Z6887,Z3433,Z3433⟩⟩,⟨⟨Z657,Z4985,(R Z7593 u28 28),Z657⟩,⟨(R (R Z1655 u80 80) u128 128),Z5692,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6502,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3647,Z7003,Z3647,Z3647⟩⟩,⟨⟨Z877,(R (R Z5119 u84 84) u109 109),Z7778,Z877⟩,⟨(R Z1843 u52 52),(R Z5839 u117 117),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2840,(R Z6724 u68 68),Z2840,Z2840⟩,⟨Z3874,Z7124,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,Z7160,(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z5155 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5970 u68 68) u80 80),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6747 u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4422,(R Z7298 u80 80),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R (R Z5288 u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2169,Z6154,Z2169,Z2169⟩,⟨Z3231,(R Z6825 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4666,(R Z7479 u80 80),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5616,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2417,Z6374,Z2417,Z2417⟩,⟨Z3501,Z6919,Z3501,Z3501⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5022 u43 43) u107 107),Z7667,(R Z704 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5770 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2643 116),(R Z6556 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3737,Z7054,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,Z4120,(R Z7196 u80 80),Z35⟩,⟨(R u29 Z1038 29),(R Z5173 u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1981 7),(R Z6002 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),(R Z6766 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4498 u117 117),(R Z7356 u28 28),(R u71 Z324 71)⟩,⟨(R Z1207 u56 56),Z5312,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u12 Z2257 12),Z6208,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3321,(R (R Z6847 u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4912 u43 43) u84 84) u107 107),Z7516,(R u12 Z547 12)⟩,⟨(R u29 Z1557 29),Z5636,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2472,Z6418,Z2472,Z2472⟩,⟨Z3550,(R Z6939 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),Z5046,Z7714,(R u71 Z749 71)⟩,⟨(R Z1761 u102 102),(R (R Z5796 u43 43) u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2706 116),Z6632,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3780,(R (R Z7072 u28 28) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4182 u84 84),Z7234,(R u65 Z71 65)⟩,⟨Z1103,Z5215,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6046,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R (R Z6786 u68 68) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4592 u43 43) u107 107) u109 109),(R Z7412 u80 80),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5467,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2297,Z6268,Z2297,Z2297⟩,⟨Z3376,(R Z6868 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u29 Z618 29),Z4954,Z7548,(R u29 Z618 29)⟩,⟨Z1604,(R (R Z5673 u43 43) u107 107),Z1604,Z1604⟩,⟨(R u57 Z2509 57),Z6464,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z6973,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R Z5089 u84 84),(R Z7754 u28 28),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R (R Z5819 u109 109) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6700,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3837,Z7094,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4231,Z7268,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,Z5257,Z1127,Z1127⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R Z6805 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4620 u43 43) u107 107),(R (R Z7450 u28 28) u80 80),(R u65 Z418 65)⟩,⟨Z1377,Z5494,Z1377,Z1377⟩,⟨(R u62 Z2358 62),(R Z6328 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3443,(R Z6891 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4993 u43 43) u107 107),Z7605,(R Z675 u30 30)⟩,⟨Z1659,(R Z5703 u117 117),Z1659,Z1659⟩,⟨(R u116 Z2589 116),Z6516,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3658,Z7016,Z3658,Z3658⟩⟩,⟨⟨Z897,(R (R Z5123 u84 84) u117 117),Z7787,Z897⟩,⟨(R u116 Z1847 116),Z5846,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2850 u56 56),(R Z6730 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3878,(R Z7131 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R Z7173 u80 80),(R u65 Z22 65)⟩,⟨Z969,(R (R (R Z5159 u43 43) u84 84) u107 107),Z969,Z969⟩,⟨(R u38 Z1926 38),(R Z5978 u68 68),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u57 Z2945 57),(R Z6751 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4439 u109 109),(R Z7303 u80 80),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z5293,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,(R Z6176 u80 80),Z2177,Z2177⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6832 u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4702,Z7494,(R Z491 u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5620 u43 43) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2435,Z6384,Z2435,Z2435⟩,⟨Z3509,Z6923,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5027 u43 43) u107 107),Z7682,(R u7 Z713 7)⟩,⟨(R u38 Z1723 38),(R Z5775 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2649 116),Z6572,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3750,(R Z7058 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u84 84),Z7203,(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5178 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z6010 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),(R Z6771 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4554 u43 43) u107 107),Z7364,(R u71 Z328 71)⟩,⟨(R u120 Z1217 120),Z5437,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u12 Z2261 12),Z6218,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3328,(R Z6851 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4917 u84 84) u117 117),(R Z7523 u28 28),(R u12 Z553 12)⟩,⟨Z1578,(R Z5643 u117 117),Z1578,Z1578⟩,⟨(R Z2479 u64 64),Z6428,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3568,Z6947,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z764 12),(R Z5058 u84 84),(R Z7735 u28 28),(R u12 Z764 12)⟩,⟨Z1765,(R (R Z5801 u43 43) u107 107),Z1765,Z1765⟩,⟨Z2723,Z6644,Z2723,Z2723⟩,⟨Z3801,(R Z7076 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,(R Z7248 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R (R Z5238 u43 43) u107 107),Z1108,Z1108⟩,⟨Z2024,Z6056,Z2024,Z2024⟩,⟨(R u121 Z3059 121),(R (R Z6790 u68 68) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4599 u43 43) u107 107),(R (R Z7424 u28 28) u80 80),(R u7 Z344 7)⟩,⟨Z1361,(R (R Z5474 u43 43) u107 107),Z1361,Z1361⟩,⟨Z2306,Z6284,Z2306,Z2306⟩,⟨Z3385,(R Z6873 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R Z647 u109 109),Z4959,(R Z7578 u28 28),(R Z647 u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5678 u43 43) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6476,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R Z6982 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5094 u84 84) u109 109),(R Z7759 u28 28),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5824 u109 109) u117 117),Z1822,Z1822⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6715 u68 68),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3860,Z7102,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4251,Z7275,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5273 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z6112 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),(R Z6809 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4627 u109 109),(R Z7461 u80 80),(R u65 Z427 65)⟩,⟨Z1384,(R Z5505 u117 117),Z1384,Z1384⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6340 u80 80),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3458,Z6895,Z3458,Z3458⟩⟩,⟨⟨Z683,(R Z4998 u117 117),Z7614,Z683⟩,⟨(R u1 Z1672 1),(R (R Z5755 u43 43) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2599 116),Z6530,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3677,(R Z7038 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5129 u43 43) u84 84) u107 107),Z7799,(R Z913 u84 84)⟩,⟨Z1855,(R Z5858 u117 117),Z1855,Z1855⟩,⟨(R u120 Z2859 120),(R Z6734 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3882,Z7141,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4092 u109 109),Z7184,(R u65 Z27 65)⟩,⟨Z982,(R (R (R Z5164 u43 43) u84 84) u107 107),Z982,Z982⟩,⟨(R u38 Z1931 38),(R Z5986 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2951 121),(R Z6756 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4463,Z7316,(R u7 Z315 7)⟩,⟨Z1182,Z5298,Z1182,Z1182⟩,⟨Z2186,Z6184,Z2186,Z2186⟩,⟨(R Z3258 u128 128),(R Z6838 u68 68),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4715 u117 117),Z7503,(R u12 Z499 12)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5625 u109 109),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6400,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3524,Z6928,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5032 u109 109) u117 117),(R Z7690 u28 28),(R u7 Z720 7)⟩,⟨(R u38 Z1729 38),(R Z5785 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2665,Z6584,Z2665,Z2665⟩,⟨Z3758,Z7062,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4155 u43 43) u84 84) u107 107),Z7211,(R u1 Z43 1)⟩,⟨Z1077,(R (R Z5183 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z6018 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6775 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R Z4560 u109 109),Z7384,(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),Z5442,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2282,(R Z6236 u80 80),Z2282,Z2282⟩,⟨Z3341,(R Z6858 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z561 12),Z4925,(R Z7527 u28 28),(R u12 Z561 12)⟩,⟨Z1588,(R Z5649 u117 117),Z1588,Z1588⟩,⟨Z2485,Z6436,Z2485,Z2485⟩,⟨Z3575,Z6953,Z3575,Z3575⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5064 u43 43) u84 84) u107 107),(R Z7742 u28 28),(R u12 Z775 12)⟩,⟨Z1788,(R (R Z5806 u43 43) u107 107),Z1788,Z1788⟩,⟨Z2738,Z6664,Z2738,Z2738⟩,⟨Z3808,Z7082,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4219 u43 43) u107 107),(R Z7252 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,Z5242,Z1116,Z1116⟩,⟨Z2061,Z6068,Z2061,Z2061⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6795 u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4604 u43 43) u107 107),(R Z7438 u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1368,(R (R Z5479 u43 43) u107 107),Z1368,Z1368⟩,⟨(R Z2318 u61 61),(R Z6300 u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,(R Z6880 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z652,Z4979,(R Z7589 u28 28),Z652⟩,⟨Z1634,(R (R Z5683 u109 109) u117 117),Z1634,Z1634⟩,⟨(R Z2556 u117 117),(R Z6494 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,(R Z6994 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z859,(R Z5100 u84 84),(R Z7765 u28 28),Z859⟩,⟨Z1829,(R Z5831 u109 109),Z1829,Z1829⟩,⟨Z2825,(R Z6719 u68 68),Z2825,Z2825⟩,⟨Z3864,Z7112,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z268,Z4332,Z7282,Z268⟩,⟨(R u7 Z1143 7),(R (R Z5279 u43 43) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u58 58),Z6128,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3207 126),(R Z6813 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z436,(R Z4644 u109 109),(R Z7468 u80 80),Z436⟩,⟨Z1388,Z5591,Z1388,Z1388⟩,⟨(R u126 Z2390 126),Z6354,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z6900,Z3472,Z3472⟩⟩,⟨⟨Z687,(R Z5013 u109 109),Z7637,Z687⟩,⟨(R u1 Z1678 1),(R (R Z5760 u43 43) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,(R Z6538 u28 28),Z2613,Z2613⟩,⟨Z3703,Z7042,Z3703,Z3703⟩⟩,⟨⟨Z917,(R (R Z5134 u84 84) u117 117),Z7814,Z917⟩,⟨Z1871,(R Z5954 u68 68),Z1871,Z1871⟩,⟨(R Z2877 u117 117),(R (R Z6738 u28 28) u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3899,Z7147,Z3899,Z3899⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39573 ok39573)
