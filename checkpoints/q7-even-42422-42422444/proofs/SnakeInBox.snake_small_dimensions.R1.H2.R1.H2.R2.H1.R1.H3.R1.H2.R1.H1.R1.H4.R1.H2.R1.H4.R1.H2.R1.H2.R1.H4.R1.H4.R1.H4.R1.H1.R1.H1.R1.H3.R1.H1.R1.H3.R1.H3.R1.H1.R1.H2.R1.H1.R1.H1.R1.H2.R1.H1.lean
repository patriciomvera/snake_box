import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116991671687872519) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 8043600170231632674868) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 8855473106447699329120) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 7453367388276404027404) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 614411) (lf 1008926172627337306) (lf 614411) (lf 614411)) (node (lf 95668988559498) (lf 7822320307239519846454) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712335) (lf 16845537300) (lf 1712335) (lf 1712335)) (node (lf 8121147495) (lf 999883785980543002) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 981868287690752024) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 1117012562409111610) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2023575) (lf 16845684774) (lf 2023575) (lf 2023575)) (node (lf 3293455) (lf 909820589123387434) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 8855355975473992138780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 9150593976835685220424) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913024067) (lf 138003608223832) (lf 6913024067) (lf 6913024067)) (lf 3211615))) (node (node (node (lf 1204363) (lf 105557411708939) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 8855337974269622157364) (lf 125906229436579) (lf 125906229436579)) (node (lf 50032947060803) (lf 1130485978969063432) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080995317645164718) (lf 91269397528596) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552966797) (lf 1035953265466703883) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 8855419040162426601526) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 1130517865746268182) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056411) (lf 909834881834975264) (lf 2056411) (lf 2056411))) (node (node (lf 117110136316053) (lf 900803495471939608) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557179428) (lf 9150485886046581620800) (lf 3557179428) (lf 3557179428)) (node (lf 52232909905947) (lf 1130514568553513002) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 114362363281476) (lf 3293467) (lf 3293467))) (node (node (lf 17594132365324) (lf 1116978477548781596) (lf 17594132365324) (lf 17594132365324)) (node (lf 1597507) (lf 9150566957436944203852) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7453250292487068925960) (lf 1892455) (lf 1892455)) (lf 864774695634010119))) (node (node (node (lf 4630683653) (lf 954868683447631936) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 1008905279691817012) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 1130517864806744072) (lf 1679437) (lf 1679437)) (node (lf 17248952529) (lf 111060741341206) (lf 17248952529) (lf 17248952529))) (node (node (lf 1695889) (lf 7379400274593406222360) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 954868679756480570) (lf 12819243183) (lf 12819243183)) (node (lf 8265082710607389065360) (lf 1130525562596212762) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018081) (lf 8781587017975575740452) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632915856606773254) (lf 8486511163792654336024) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 531458844581576726) (lf 8486511185782886891584) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332690034767) (lf 16845881406) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 8781560010671462629438) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 7822284272944942678060) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 8486511196778003169364) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023753) (lf 7010429357724455305228) (lf 15504023753) (lf 15504023753)) (lf 981870490002604060))) (node (node (node (lf 1188963496369373188) (lf 1008916274136809483) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450121) (lf 981884780365168694) (lf 1450121) (lf 1450121)) (node (lf 114912724033677) (lf 1130507969470382092) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 7674611231267590848538) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 7379508360984463310872) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678124) (lf 981896874993221690) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698569875) (lf 1130494776941264932) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 909818390100131878) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 8043600157037493141532) (lf 48929945329673) (lf 48929945329673)) (node (lf 34088820228122) (lf 9150503904843137646664) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332689952801) (lf 1130534361105285182) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342661) (lf 8781650092559614853200) (lf 3342661) (lf 3342661))) (node (node (lf 10625756967207516225564) (lf 8412670155297269645356) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377182341) (lf 8855446081551400173658) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117024664420122824) (lf 91268860657676) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 981879286095626284)))) (node (node (node (node (lf 548869) (lf 100064886734902) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1008905279020417076) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9150666047623862812768) (lf 14027399365) (lf 14027399365)) (node (lf 62129856897103) (lf 8781559983183671934988) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1663115) (lf 119856096428122) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 9150485880549023481910) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1130534358286712852) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 855777391849848864) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 1116976278525132824) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187619) (lf 1117015860944044090) (lf 3557187619) (lf 3557187619)) (node (lf 53332287332377) (lf 1130514568285077542) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 111062486171696) (lf 3227925) (lf 3227925))) (node (node (lf 8043492070650799079562) (lf 9150539909450900865052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 9150611991234194735176) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007363) (lf 82472499068936) (lf 15504007363) (lf 15504007363)) (lf 3244399))) (node (node (node (lf 1597587) (lf 125351036928011) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 8855355988668131672116) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 1130493675550572552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584202832) (lf 104463537258516) (lf 7584202832) (lf 7584202832))) (node (node (lf 7527046286980976582794) (lf 1117018061242564708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 8855446061760190873654) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771784) (lf 137999044313114) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2105581) (lf 999913472794427424) (lf 2105581) (lf 2105581))) (node (node (lf 117110136283269) (lf 8412634115505134338072) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 8265096213702441074752) (lf 99517816152213) (lf 99517816152213)) (node (lf 51683154083866) (lf 1130534359763107882) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277089) (lf 122059347443786) (lf 3277089) (lf 3277089))) (node (node (lf 10537353356) (lf 810742498040643628) (lf 10537353356) (lf 10537353356)) (node (lf 1614019) (lf 8486529206778466173004) (lf 1614019) (lf 1614019)) (node (lf 531485236082262054) (lf 114358336749576) (lf 531485236082262054) (lf 531485236082262054)) (lf 774704907143184412))) (node (node (node (lf 11074084997) (lf 1008911876090232843) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 8855464075059188760628) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 1103512759717183496) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 765696601867157530) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 8486204919017992585240) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1035933474257109050) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609772716176) (lf 138000118136864) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17248821441) (lf 7453277330577507614758) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159251) (lf 1026904285038542872) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 9150611986836148224064) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12913153249393756454942) (lf 16443375696) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178801) (lf 999903577189843006) (lf 3178801) (lf 3178801))) (node (node (lf 14966579355) (lf 7527172396562072010796) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 8486529211176512684116) (lf 112713432342723) (lf 112713432342723)) (node (lf 1974503) (lf 6272586616372495335436) (lf 1974503) (lf 1974503)) (lf 85771235967004))) (node (node (node (lf 9731907717) (lf 1026932871938015243) (lf 9731907717) (lf 9731907717)) (node (lf 32438747504683) (lf 100062672142390) (lf 32438747504683) (lf 32438747504683)) (node (lf 936861435992506508) (lf 134699570364428) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056403) (lf 7453277323980437848090) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 8486313005409049673752) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 1080976068271767610) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547348) (lf 16845668388) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293449) (lf 7453277332776530870314) (lf 3293449) (lf 3293449))) (node (node (lf 84122707067016) (lf 918820090991296540) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738356244527) (lf 8486457146985404858440) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332220182560) (lf 134703328460868) (lf 53332220182560) (lf 53332220182560)) (lf 3178833)) (node (node (lf 2885984291) (lf 8265123224305089069100) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 9150612001129799385178) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 60480320979018) (lf 7453250294686092181516) (lf 60480320979018) (lf 60480320979018)) (lf 94565113888779)))) (node (node (node (node (lf 286739) (lf 918834388870463542) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 864790091615698996) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399305) (lf 1080989262411546724) (lf 14027399305) (lf 14027399305)) (node (lf 7449960495) (lf 84672327663636) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887652997285959254020) (lf 1035951066443415563) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 24741830492172) (lf 8265096208204882935862) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040845519) (lf 1130494776001740822) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 13959299104) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 8412580072309605793816) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840787) (lf 1117019159478976570) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769417) (lf 1130525563401519142) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 7453340386469849055280) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 1286173) (lf 1286173)) (node (lf 4362584096) (lf 1080973869248757832) (lf 4362584096) (lf 4362584096)) (node (lf 6778798148) (lf 7674539163777948139528) (lf 6778798148) (lf 6778798148)) (lf 3187075))) (node (node (node (lf 872488965) (lf 131948912001035) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 954862084163272756) (lf 125906229502117) (lf 125906229502117)) (node (lf 113813212455107) (lf 1130500272620437512) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175194349) (lf 6272586621870053474326) (lf 16175194349) (lf 16175194349))) (node (node (lf 385031) (lf 1117019159478976523) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 8855464076158700388406) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 1130500273828397082) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986864191) (lf 7453232293481722200100) (lf 7986864191) (lf 7986864191))) (node (node (lf 7822230218758660702340) (lf 8265096191712208519192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134152566636692) (lf 8855392024062220468288) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610245001371) (lf 1103489672657010736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227941) (lf 130855843250256) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 9150404810258172526636) (lf 2214846491) (lf 2214846491)) (node (lf 1663171) (lf 9150621000632472748108) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 855758701897170952) (lf 16040911015) (lf 16040911015)) (lf 85771235573788))) (node (node (node (lf 13221601413) (lf 105560230330375) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 9150620987438333214772) (lf 11208532105) (lf 11208532105)) (node (lf 42336164282380) (lf 1130488178260787212) (lf 42336164282380) (lf 42336164282380)) (node (lf 811059) (lf 936833390257373210) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 774702702684110872) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 918844280247222330) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1745107) (lf 138001460477984) (lf 1745107) (lf 1745107)) (node (lf 3195139) (lf 114360350015526) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768341) (lf 9150666008041444212760) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974220062870) (lf 1080969471202246720) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321423) (lf 16846143582) (lf 15101321423) (lf 15101321423)) (node (lf 3309873) (lf 936856480538820676) (lf 3309873) (lf 3309873))) (node (node (lf 35736342749213) (lf 8486403088396713525292) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182403) (lf 1035944469642133588) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974501) (lf 693631314334793740) (lf 1974501) (lf 1974501)) (lf 819749693805658123))) (node (node (node (lf 110511187435657) (lf 1080976068271767563) (lf 110511187435657) (lf 110511187435657)) (node (lf 58827831894059) (lf 7822284278442500816950) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 1130485979774369812) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 10335485978) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 819738698957897752) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1035944469373550650) (lf 11879686289) (lf 11879686289)) (node (lf 134154714497220) (lf 1103496268921569316) (lf 134154714497220) (lf 134154714497220)) (node (lf 3244301) (lf 122057199960106) (lf 3244301) (lf 3244301))) (node (node (lf 10268868744) (lf 8412580074508629049372) (lf 10268868744) (lf 10268868744)) (node (lf 4362592303) (lf 8412697192288196706376) (lf 4362592303) (lf 4362592303)) (node (lf 17181712606) (lf 1130534361507938372) (lf 17181712606) (lf 17181712606)) (lf 3293521)) (node (node (lf 3422904355) (lf 9150593961442522431532) (lf 3422904355) (lf 3422904355)) (node (lf 1695945) (lf 1080983764853407834) (lf 1695945) (lf 1695945)) (node (lf 16175177957) (lf 111060070252556) (lf 16175177957) (lf 16175177957)) (lf 98959939239947)))) (node (node (node (node (lf 1138821) (lf 100064887128118) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 8265042163909842763828) (lf 12148056227) (lf 12148056227)) (node (lf 13490495625) (lf 9150666050922397696102) (lf 13490495625) (lf 13490495625)) (node (lf 131957436235982) (lf 855765297221861396) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 95118293082253) (lf 1080987063388209163) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 9150539923744552026166) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 16845553686) (lf 62127843434569) (lf 62127843434569)) (node (lf 991350) (lf 936853181466918944) (lf 991350) (lf 991350))) (node (node (lf 99516339658901) (lf 7822320290746845429784) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 7822320312737077985344) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210304249880) (lf 16443064362) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162395) (lf 12751405118) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 9150593952646429409308) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441922736) (lf 8265096220299510841420) (lf 140750441922736) (lf 140750441922736)) (node (lf 15369789637) (lf 7231871349203642138632) (lf 15369789637) (lf 15369789637)) (lf 702645114081869848))) (node (node (node (lf 1409392645) (lf 136348770959418) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 8855419039062914973748) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 1103489669972656136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507191877809) (lf 91269531746326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593105864873558022) (lf 136348770959466) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 7449468967) (lf 1116992771199942710) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1130511268944838682) (lf 123709085556881) (lf 123709085556881)) (node (lf 7919747134) (lf 855774095059959844) (lf 7919747134) (lf 7919747134))) (node (node (lf 84022336846697872777953286) (lf 9150539907251877609496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 981890278997311552) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331803290) (lf 138000521166896) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260711) (lf 7674728344649111994430) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 1008900880973905964) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 981901274113589332) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 8191264170624869285896) (lf 16577847527) (lf 16577847527)) (lf 900805696709787676))) (node (node (node (lf 73735) (lf 1080969473014235200) (lf 73735) (lf 73735)) (node (lf 1368201) (lf 864791188308705334) (lf 1368201) (lf 1368201)) (node (lf 130305886871749) (lf 1130494775330652172) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056437) (lf 7674593216869081333786) (lf 2056437) (lf 2056437))) (node (node (lf 14026940553) (lf 8264916047727113371672) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446957) (lf 109958276907066) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794259) (lf 16845045792) (lf 1794259) (lf 1794259)) (node (lf 3260675) (lf 7231979452087373643814) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233367) (lf 9150395794262824747036) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576050203) (lf 8265060189303468556360) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 1130514569895690302) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178821) (lf 999910174259609674) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293661) (lf 8412634126500250615852) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 1117009263874359380) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712081609) (lf 855760899175350284) (lf 16712081609) (lf 16712081609)) (lf 900814492802809900))) (node (node (node (lf 1138699) (lf 116557561544788) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 8486367065097252634678) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1130494775867523092) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 8781505947684724785178) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 9150404799263056248856) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1026940568519524410) (lf 132503030833297) (lf 132503030833297)) (node (lf 1827027) (lf 1130534359360454692) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 7674701312056231444522) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 8265042150715703230492) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228309039) (lf 8412724213885960978504) (lf 4228309039) (lf 4228309039)) (node (lf 6913040483) (lf 1130534361910591562) (lf 6913040483) (lf 6913040483)) (lf 3227993)) (node (node (lf 12013838499) (lf 9150620983040286703660) (lf 12013838499) (lf 12013838499)) (node (lf 1892559) (lf 1026943867457142880) (lf 1892559) (lf 1892559)) (node (lf 15906676909) (lf 7453340366678639755276) (lf 15906676909) (lf 15906676909)) (lf 1026919677798285323))))) (node (node (node (node (node (lf 90117) (lf 1116991671687872523) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 9150404814656219037748) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 9150621011627589025888) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211051) (lf 882782498684698636) (lf 7584211051) (lf 7584211051))) (node (node (lf 1155211) (lf 1035947767908483083) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 8265042165009354391606) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1130507970007253012) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 11140382752) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 1008889885857628184) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 1026943867054456890) (lf 1466419) (lf 1466419)) (node (lf 135254830104726) (lf 1130507971215212582) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326223) (lf 936842186887659562) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 9150503880653881835548) (lf 120407194837147) (lf 120407194837147)) (node (lf 105565935550622) (lf 8486529204579442917448) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504023779) (lf 138004682096728) (lf 15504023779) (lf 15504023779)) (lf 3277151))) (node (node (node (lf 1335435) (lf 105562444922938) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 9150485879449511854132) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 1130488177992351752) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 7453232284685629177876) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 125351439925259) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 9150566945342316298294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292552) (lf 137998776336406) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2105595) (lf 936859778536783904) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626117) (lf 8855337958876459368472) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179412) (lf 7822338327135587500096) (lf 3557179412) (lf 3557179412)) (node (lf 52232909840411) (lf 1130517867088445482) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 13154058308) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 9150666010240467468316) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 8412724216084984234060) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 104462731952136) (lf 61029808365607) (lf 61029808365607)) (lf 981868290979348504))) (node (node (node (lf 4630814725) (lf 981890277923356683) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8855446060660679245876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 134699301928968) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174948529) (lf 114359276273686) (lf 16174948529) (lf 16174948529))) (node (node (lf 1302667) (lf 7822122132363240767512) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 981890277923356730) (lf 16040468655) (lf 16040468655)) (node (lf 8855378520966094717072) (lf 1130534358689366042) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17249018049) (lf 93469628776486) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268893331) (lf 1008889886529028120) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841239) (lf 8855446067257749012544) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338139) (lf 16443277380) (lf 6510338139) (lf 6510338139)) (node (lf 3260715) (lf 936853182003937342) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 8043645201829859950636) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1008922871877861460) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 666609716570521612) (lf 1892581) (lf 1892581)) (lf 1008892084880637963))) (node (node (node (lf 9740205143286557491204) (lf 1035937872303685643) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96768164659336) (lf 1008906378532044854) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306155323533) (lf 1130514566540247052) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 765696604954247194) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 7822230218754297856024) (lf 1812111379) (lf 1812111379)) (node (lf 1369155863667154990) (lf 1008918473160097850) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1744981) (lf 1130496975964553252) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 8191264187117543702566) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 8486322014807327686684) (lf 48930482233353) (lf 48930482233353)) (node (lf 32438948806682) (lf 8043735289215570313288) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332287299617) (lf 1103492972534120516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162443) (lf 1071978764487606360) (lf 3162443) (lf 3162443))) (node (node (lf 10625756967207516225560) (lf 8486457131592242069548) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412670172896167502018) (lf 9150593986731289870426) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076801099) (lf 7453232280287582666764) (lf 61030076801099) (lf 61030076801099)) (lf 1008900880973791243)))) (node (node (node (node (lf 155655) (lf 864791188308672523) (lf 155655) (lf 155655)) (node (lf 29140078338083) (lf 1116991671687921716) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646789) (lf 1035953265735155812) (lf 1646789) (lf 1646789)) (node (lf 7584211023) (lf 936825694213242892) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 1080983766665396314) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 7822338321638029361206) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1130488178931875862) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 909820588183601184) (lf 2040055) (lf 2040055))) (node (node (lf 83418980732527781374738436) (lf 7379562404179991855128) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187603) (lf 1080989262411497530) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865737) (lf 1103496269055787046) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 11811881008) (lf 3277077) (lf 3277077))) (node (node (lf 981871590655615114) (lf 8265123215508996046876) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1581121) (lf 1035937872572366920) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 693629111553441800) (lf 15504007331) (lf 15504007331)) (lf 3285391))) (node (node (node (lf 1597603) (lf 7114014727) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 9150503893848021368884) (lf 15369412773) (lf 15369412773)) (node (lf 99740291179273090748661770) (lf 1130494775062216712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584202800) (lf 111060607123476) (lf 7584202800) (lf 7584202800))) (node (node (lf 7527046286980775231620) (lf 126450951569415) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 9150593966940080570422) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 1130493676758532122) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007277) (lf 1071971067906097184) (lf 2007277) (lf 2007277))) (node (node (lf 6641530511650192507012) (lf 8855355973274968883224) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134152566751396) (lf 8412670166292385923136) (lf 134152566751396) (lf 134152566751396)) (node (lf 51683154018330) (lf 16443113520) (lf 51683154018330) (lf 51683154018330)) (node (lf 3326241) (lf 130855440597066) (lf 3326241) (lf 3326241))) (node (node (lf 86321998758028) (lf 9150395803058917769260) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 1026932872340865100) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 9127526408) (lf 1892579) (lf 1892579)) (lf 810733704162213916))) (node (node (node (lf 13221568645) (lf 1008911878976176192) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 9150611980239078457396) (lf 15503646887) (lf 15503646887)) (node (lf 43985633099844) (lf 1130534357481406472) (lf 43985633099844) (lf 43985633099844)) (node (lf 974931) (lf 10335027226) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 702645111867277336) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 105560230330426) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 138000520839200) (lf 1728595) (lf 1728595)) (node (lf 1157561459784024256) (lf 104464745218086) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12282224791) (lf 9150611964845915668504) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161190) (lf 1035933474525855808) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321435) (lf 16846028880) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 1071961172301512766) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 7822320301741961707564) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 1026937270387376212) (lf 117111478853827) (lf 117111478853827)) (node (lf 2040039) (lf 84671790792716) (lf 2040039) (lf 2040039)) (lf 1080949681804935196))) (node (node (node (lf 10268778629) (lf 1035940071326973963) (lf 10268778629) (lf 10268778629)) (node (lf 58827026571307) (lf 1080963973643714614) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062963875027697804) (lf 137998105247756) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056371) (lf 104463939911706) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 810731502924365848) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 1117004865827602490) (lf 12953460911) (lf 12953460911)) (node (lf 46734747664404) (lf 1130507971080994852) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326217) (lf 111062083518506) (lf 3326217) (lf 3326217))) (node (node (lf 10268885140) (lf 981870486714007580) (lf 10268885140) (lf 10268885140)) (node (lf 4362592315) (lf 954873079279550536) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490641) (lf 138001863344196) (lf 141302345490641) (lf 141302345490641)) (lf 3211601)) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 1035947768177016922) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 60480320978986) (lf 8191120057635816423436) (lf 60480320978986) (lf 60480320978986)) (lf 1080958476085461003)))) (node (node (node (node (lf 548883) (lf 954863185889493046) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 9150449850652492824628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646729) (lf 1117018059967381604) (lf 1646729) (lf 1646729)) (node (lf 7449927759) (lf 7010456383720266088468) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797112474035109892) (lf 123152416636939) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 97318390292645) (lf 8412670160794827784246) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1130496975025029142) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 720928) (lf 2023607) (lf 2023607))) (node (node (lf 99516339626131) (lf 8855301930079440338968) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 131948912394298) (lf 12282405043) (lf 12282405043)) (node (lf 53332287234073) (lf 1103512761730449446) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 107764890763326) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 9150566931048665137180) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362469408) (lf 1117002666804592712) (lf 4362469408) (lf 4362469408)) (node (lf 6778798116) (lf 9127067656) (lf 6778798116) (lf 6778798116)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 131950724382778) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 9150539922645040398388) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 16442785800) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194321) (lf 84672461881366) (lf 16175194321) (lf 16175194321))) (node (node (lf 385055) (lf 131948912394247) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 9150611981338590085174) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579145) (lf 16442933274) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986733119) (lf 111061680865316) (lf 7986733119) (lf 7986733119))) (node (node (lf 7822230220957683957892) (lf 8412670144302153367576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 9150539929242110165056) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1130511270421233712) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 15972810840) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 864785690750566444) (lf 2214846487) (lf 2214846487)) (node (lf 1728707) (lf 1117004865827848268) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 8781505937789120135176) (lf 2023655) (lf 2023655)) (lf 864776894657298439))) (node (node (node (lf 11074183301) (lf 105560230330379) (lf 11074183301) (lf 11074183301)) (node (lf 1368229) (lf 1080962874132480052) (lf 1368229) (lf 1368229)) (node (lf 43985633050636) (lf 137998104789004) (lf 43985633050636) (lf 43985633050636)) (node (lf 679987) (lf 84668301180954) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 7379472332187444281368) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 981894675969933370) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 134703328296992) (lf 14698586323) (lf 14698586323)) (node (lf 3219847) (lf 11140792358) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 9150359765465805717532) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 1116998268758081600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321375) (lf 16443621486) (lf 15101321375) (lf 15101321375)) (node (lf 3244351) (lf 936859779073704010) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293663) (lf 8855337969871575646252) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747322053) (lf 8855473099850629562452) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711983305) (lf 8191048000041778364428) (lf 16711983305) (lf 16711983305)) (lf 819749699509993516))) (node (node (node (lf 13490069641) (lf 1117004865827602439) (lf 13490069641) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 8043645207327418089526) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 1130488178797658132) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 7453340374375221149722) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 7084369463003828371480) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 1080980466318344250) (lf 16174686381) (lf 16174686381)) (node (lf 134154714497172) (lf 1130517866685792292) (lf 134154714497172) (lf 134154714497172)) (node (lf 3260685) (lf 130853293113386) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 864776897476165660) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 981894677043822664) (lf 34638576148527) (lf 34638576148527)) (node (lf 140752589668560) (lf 1130517869235929162) (lf 140752589668560) (lf 140752589668560)) (lf 3342673)) (node (node (lf 6644129827) (lf 8855464070661142249516) (lf 6644129827) (lf 6644129827)) (node (lf 1892553) (lf 1117012562409242714) (lf 1892553) (lf 1892553)) (node (lf 16175177933) (lf 114358605185036) (lf 16175177933) (lf 16175177933)) (lf 864790088797028363)))) (node (node (node (node (lf 1204357) (lf 1080963975456096310) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 8412616116499787612212) (lf 15369281699) (lf 15369281699)) (node (lf 14027399305) (lf 1117024657037197418) (lf 14027399305) (lf 14027399305)) (node (lf 131957436235950) (lf 909808493555613716) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112710479126669) (lf 1080987065200279648) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 8265123229802647207990) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1130507970141470742) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121139288) (lf 104459510726688) (lf 8121139288) (lf 8121139288))) (node (node (lf 117108525703317) (lf 8265042148516679974936) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388627) (lf 8265042170506912530496) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987383320) (lf 16845717546) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195163) (lf 122058542137406) (lf 3195163) (lf 3195163))) (node (node (lf 17594132414484) (lf 9150611967044938924060) (lf 17594132414484) (lf 17594132414484)) (node (lf 17181450430) (lf 954875278302806092) (lf 17181450430) (lf 17181450430)) (node (lf 125909316706469) (lf 7453232278088559411208) (lf 125909316706469) (lf 125909316706469)) (lf 774702708119928856))) (node (node (node (lf 2483134469) (lf 900825483422728199) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 9150566944242804670516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927853687049044106) (lf 1103492968507588616) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177937) (lf 93468555034646) (lf 16175177937) (lf 16175177937))) (node (node (lf 1187979) (lf 1117024657037197323) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 9150666024534118629430) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353737) (lf 1130514567479771162) (lf 132506252353737) (lf 132506252353737)) (node (lf 7919616062) (lf 8781505953182282924068) (lf 7919616062) (lf 7919616062))) (node (node (lf 10256524826167014998022) (lf 8412697165899917639704) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 65425170161703) (lf 8855419045659984740416) (lf 65425170161703) (lf 65425170161703)) (node (lf 1126020317460381850) (lf 1130525564072607792) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309863) (lf 882809986475393086) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 94565114003500) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 8855419056655101018196) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911015) (lf 8781559980984648679432) (lf 16040911015) (lf 16040911015)) (lf 954848888546885643))) (node (node (node (lf 188423) (lf 1116998270033264704) (lf 188423) (lf 188423)) (node (lf 11879620745) (lf 900819985864540214) (lf 11879620745) (lf 11879620745)) (node (lf 112713566560397) (lf 1130496974353940492) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 93468823470106) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 9150359763266782461976) (lf 14027202705) (lf 14027202705)) (node (lf 1369129474381430828) (lf 1080973869248479290) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1728707) (lf 138003608223776) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 8781505954281794551846) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 819740897981153308) (lf 48929945346057) (lf 48929945346057)) (node (lf 32439015923739) (lf 8412634141893413404744) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1130517868430622782) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 1071967769371279434) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293657) (lf 9150503889449974857772) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377247941) (lf 9150666041026793046100) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040049) (lf 909804095509102604) (lf 2040049) (lf 2040049)) (lf 918828891312324652))) (node (node (node (lf 106507) (lf 1080980466318344199) (lf 106507) (lf 106507)) (node (lf 783720904639398026) (lf 864791191127326774) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1130496974890811412) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 7674755346455666966554) (lf 2007221) (lf 2007221))) (node (node (lf 29139004465171) (lf 864774695634288664) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460881) (lf 1035947767908483130) (lf 12953460881) (lf 12953460881)) (node (lf 1728663) (lf 1130496976098770982) (lf 1728663) (lf 1728663)) (node (lf 3211535) (lf 855777393594843178) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 900805694495195164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 8486511190180933402696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 134704133767248) (lf 7181475939) (lf 7181475939)) (lf 3277145)) (node (node (lf 15235063971) (lf 1080958476085968940) (lf 15235063971) (lf 15235063971)) (node (lf 126457663258818) (lf 8855464099248444571744) (lf 126457663258818) (lf 126457663258818)) (node (lf 15906480301) (lf 7674701295563557027852) (lf 15906480301) (lf 15906480301)) (lf 1035926877187244043))))) (node (node (node (node (node (lf 155653) (lf 1116991672963498036) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 900818886352912436) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 1080987063388291168) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929839) (lf 909804096448970764) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269899) (lf 119853881704455) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 8412616117599299239990) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1130514567077117972) (lf 16040730831) (lf 16040730831)) (node (lf 974951) (lf 909818389160312864) (lf 974951) (lf 974951))) (node (node (lf 46731190509573) (lf 1035911484024504344) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691421747) (lf 1035951066443415610) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 1103489671985922086) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 8191291210914331230250) (lf 3178773) (lf 3178773))) (node (node (lf 120407060603027) (lf 8043735265026314502172) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935485086) (lf 1026930673317609544) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789635) (lf 1130534363252768862) (lf 15369789635) (lf 15369789635)) (lf 3318163))) (node (node (node (lf 1597579) (lf 119856096297018) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 8265060178308352278580) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 134699301470216) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 7453250299084138692628) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 1080989262411497483) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693858444) (lf 8412724203990356328502) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226540220488) (lf 1130525562327777302) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056429) (lf 111056580591648) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670533) (lf 9150485864056349065240) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140413874196) (lf 8265060184905422045248) (lf 29140413874196) (lf 29140413874196)) (node (lf 50033349713947) (lf 138000118513706) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211553) (lf 114362765934666) (lf 3211553) (lf 3211553))) (node (node (lf 86321998758028) (lf 7379508371979579588652) (lf 86321998758028) (lf 86321998758028)) (node (lf 5570650179) (lf 8486511192379956658252) (lf 5570650179) (lf 5570650179)) (node (lf 65428391780391) (lf 107761266884616) (lf 65428391780391) (lf 65428391780391)) (lf 1008889888743620632))) (node (node (node (lf 9463472261) (lf 981890281211904064) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 9150593965840568942644) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 137997836812296) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419117745) (lf 10067050518) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1433739) (lf 8264843990133075312664) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 1008911876090232890) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 137999715434528) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17248952545) (lf 7453250308979743342630) (lf 17248952545) (lf 17248952545))) (node (node (lf 10671562903) (lf 8855446045267516456984) (lf 10671562903) (lf 10671562903)) (node (lf 100617327796375) (lf 9150593972437638709312) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338127) (lf 16443326538) (lf 6510338127) (lf 6510338127)) (node (lf 3309867) (lf 8191291221909447508030) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 864785693569187884) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 8855446078252865290324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16712081639) (lf 5682272791614206427148) (lf 16712081639) (lf 16712081639)) (lf 1008892087766876188))) (node (node (node (lf 1188989884648439812) (lf 109960491778120) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400875) (lf 1026920777309962294) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1103496267310956556) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 8191120065332397817882) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 8043591147639215128600) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 1026932871938015290) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1130500274499485732) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 936839987864404006) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 819740901202378780) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 8265096218100487585864) (lf 1564735) (lf 1564735)) (node (lf 53332622901328) (lf 1130514570298343492) (lf 53332622901328) (lf 53332622901328)) (lf 3195211)) (node (node (lf 1335331) (lf 8855392013067104190508) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 8486529214475047567450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 93467883945996) (lf 61030076604459) (lf 61030076604459)) (lf 1008900883859898412)))) (node (node (node (node (lf 155659) (lf 864791193341919286) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 7379562419573154644020) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495625) (lf 8855473108646722584676) (lf 13490495625) (lf 13490495625)) (node (lf 7449960551) (lf 8781587004781436207116) (lf 7449960551) (lf 7449960551))) (node (node (lf 24740957888517) (lf 1117012562409111563) (lf 24740957888517) (lf 24740957888517)) (node (lf 26391299309604) (lf 8412634131997808754742) (lf 26391299309604) (lf 26391299309604)) (node (lf 1827023) (lf 137998775877654) (lf 1827023) (lf 1827023)) (node (lf 16712130743) (lf 12751192096) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840614172431630340) (lf 7822284261949826400280) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959873587) (lf 1117018059967332410) (lf 3959873587) (lf 3959873587)) (node (lf 48933972287513) (lf 1130517866820010022) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 130853695766576) (lf 3162391) (lf 3162391))) (node (node (lf 981870491076804746) (lf 8486484144393913319452) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356162593) (lf 8855473093253559795784) (lf 35738356162593) (lf 35738356162593)) (node (lf 1035953273856082082) (lf 84671522357256) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3309935))) (node (node (node (lf 873787397950750852) (lf 7114014731) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15369281669) (lf 8043735278220454035508) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 1130496974085505032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129789599792) (lf 114359142055956) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 385035) (lf 126450951569419) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 8486529194683838267446) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 1130494776270176282) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754267570412) (lf 122052099637280) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 7822122132367603810436) (lf 9150503878454858579992) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134152566751380) (lf 8486457142587358347328) (lf 134152566751380) (lf 134152566751380)) (node (lf 50033282596890) (lf 16845766704) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178789) (lf 13959364688) (lf 3178789) (lf 3178789))) (node (node (lf 10537304204) (lf 7379517379178834346028) (lf 10537304204) (lf 10537304204)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 122054918258696) (lf 15504007335) (lf 15504007335)) (lf 819740903416971292))) (node (node (node (lf 10000375941) (lf 1026926274868150283) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652258) (lf 1035926877456089140) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 360330306353922060) (lf 1130484879725854732) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 974899) (lf 855768595756744730) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 9150287705672744402968) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1080969471201902650) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 2007072) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 107763280150566) (lf 3162371) (lf 3162371))) (node (node (lf 819742003801809042) (lf 9150620972045170425880) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1107989974220161174) (lf 8855473088855513284672) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025195727) (lf 2007128) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 8781650082664010203198) (lf 3244337) (lf 3244337))) (node (node (lf 14966579351) (lf 8265042159511796252716) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 8855464092651374805076) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892553) (lf 7010456379322219577356) (lf 1892553) (lf 1892553)) (lf 1116978478823964700))) (node (node (node (lf 13490004101) (lf 112157300195339) (lf 13490004101) (lf 13490004101)) (node (lf 32438613270563) (lf 1116992771199549494) (lf 32438613270563) (lf 32438613270563)) (node (lf 1062962225558880396) (lf 1130525561656688652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 111061009776666) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 8855247886883911794712) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 1008922871206674490) (lf 132504104607919) (lf 132504104607919)) (node (lf 48384216432660) (lf 1103489671851704356) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178765) (lf 114360618450986) (lf 3178765) (lf 3178765))) (node (node (lf 84122707067016) (lf 1116978477548388380) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738356211759) (lf 8855392028460266979400) (lf 35738356211759) (lf 35738356211759)) (node (lf 140752589668560) (lf 1130525565414785092) (lf 140752589668560) (lf 140752589668560)) (lf 3244369)) (node (node (lf 3422871587) (lf 8412724198492798189612) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172896167501956) (lf 8855473103149164445786) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 60480320782378) (lf 8781415867995595816972) (lf 60480320782378) (lf 60480320782378)) (lf 1116987274916986924)))) (node (node (node (node (lf 548899) (lf 981884783653765174) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 7527172400960118521908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399365) (lf 9150666049822886068324) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 693635712381304852) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797121270128132100) (lf 123154631311456) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 8486457137089800208438) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 1130500273559961622) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 14898937888) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 9150449835259330035736) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 136347495776314) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 1130534359494672422) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 111063425695806) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 8412724189696705167388) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744817) (lf 9150666034429723279432) (lf 141300197744817) (lf 141300197744817)) (node (lf 55531914428452) (lf 909801896485847048) (lf 55531914428452) (lf 55531914428452)) (lf 85771235328007))) (node (node (node (lf 2483101701) (lf 136347495383047) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 8486484157588052852788) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221763) (lf 16845438984) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194289) (lf 10066591766) (lf 16175194289) (lf 16175194289))) (node (node (lf 647199) (lf 131948912394251) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 8855473083357955145782) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 16845586458) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449862207) (lf 7231979450987862016036) (lf 7449862207) (lf 7449862207))) (node (node (lf 7822230220957885309060) (lf 8486457120597125791768) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638307680295) (lf 8265123235300205346880) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126021967331868874) (lf 1130514568956166192) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211559) (lf 130856782774366) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 900814488306401324) (lf 4228128799) (lf 4228128799)) (node (lf 1859779) (lf 9150666036628746534988) (lf 1859779) (lf 1859779)) (node (lf 1892519) (lf 7674755336560062316552) (lf 1892519) (lf 1892519)) (lf 864776894657298443))) (node (node (node (lf 13221666949) (lf 105562445267008) (lf 13221666949) (lf 13221666949)) (node (lf 11879637129) (lf 1116991671688314932) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082885) (lf 1130493675819008012) (lf 114912724082885) (lf 114912724082885)) (node (lf 64877763379250) (lf 91269800181786) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14026940557) (lf 7822194189957278826520) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622125) (lf 1008916274136809530) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 138002265882656) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 122056931524646) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346069) (lf 8043591149838238384156) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576115755) (lf 9150666030031676768320) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070927) (lf 16846274670) (lf 14967070927) (lf 14967070927)) (node (lf 3277119) (lf 8191291228506517274698) (lf 3277119) (lf 3277119))) (node (node (lf 35736342732825) (lf 9150485875051465343020) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840344261) (lf 9150621005030519259220) (lf 125907840344261) (lf 125907840344261)) (node (lf 2040037) (lf 8781343810401557757964) (lf 2040037) (lf 2040037)) (lf 94561892663307))) (node (node (node (lf 13490135177) (lf 981901276328181844) (lf 13490135177) (lf 13490135177)) (node (lf 90068884478223274941366282) (lf 8265006136212335362102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 137998641659924) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 855768597501820954) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 7822239225953552613400) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 1117009263874179130) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098995421161226388) (lf 134701180977188) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293453) (lf 7231979454286396899370) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 9150449837458353291292) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148511) (lf 8855419050058031251528) (lf 34638576148511) (lf 34638576148511)) (node (lf 17181712592) (lf 138002265997386) (lf 17181712592) (lf 17181712592)) (lf 3178841)) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 1695939) (lf 9150666044325327929434) (lf 1695939) (lf 1695939)) (node (lf 16175177901) (lf 130851279847436) (lf 16175177901) (lf 16175177901)) (lf 864790093830291508)))) (node (node (node (node (lf 1335429) (lf 1116992772475125814) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 8486403092794760036404) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 1130480481410842632) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 81369766297620) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552868493) (lf 1117015860944044039) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 8486484158687564480566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 1103489670912180246) (lf 62127843418185) (lf 62127843418185)) (node (lf 991320) (lf 999903577189629984) (lf 991320) (lf 991320))) (node (node (lf 99516071190661) (lf 8412616101106624823320) (lf 99516071190661) (lf 99516071190661)) (node (lf 819754100241744018) (lf 8412616123096857378880) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1794139) (lf 1130507971483648042) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 130854635290686) (lf 3244315) (lf 3244315))) (node (node (lf 17594132414476) (lf 1035913683316555804) (lf 17594132414476) (lf 17594132414476)) (node (lf 140750441922736) (lf 9150539935839179931724) (lf 140750441922736) (lf 140750441922736)) (node (lf 15369543845) (lf 7674593206973476683784) (lf 15369543845) (lf 15369543845)) (lf 819738704393715736))) (node (node (node (lf 4630618117) (lf 954868679756480519) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 8412724202890844700724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300426) (lf 1130514566271811592) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175177905) (lf 7453277321781414592534) (lf 16175177905) (lf 16175177905))) (node (node (lf 1302673) (lf 6715317487938654404632) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 900825483422728250) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 1130517866014703642) (lf 123709085524113) (lf 123709085524113)) (node (lf 7382745150) (lf 7453367401470543560740) (lf 7382745150) (lf 7382745150))) (node (node (lf 10256632912558071889926) (lf 9150566928849641881624) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 65425170161687) (lf 9150566950839874437184) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956382669815962) (lf 1130534360165761072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 8781532989073698357310) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 1116987273641410604) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 9150566961834990714964) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175128805) (lf 8191291192222633558024) (lf 16175128805) (lf 16175128805)) (lf 954848892238331932))) (node (node (node (lf 319495) (lf 954873077803057159) (lf 319495) (lf 319495)) (node (lf 1450149) (lf 918834384642457654) (lf 1450149) (lf 1450149)) (node (lf 130305886871693) (lf 1130500272888872972) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 7010528444612839030810) (lf 2007219) (lf 2007219))) (node (node (lf 936845489248239752) (lf 6715425574329711493144) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11216124835161333678124) (lf 1117002666804314170) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1728659) (lf 138004682096672) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 7674728331454972461094) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 7084369465202851627036) (lf 18143619751945) (lf 18143619751945)) (node (lf 34088820293674) (lf 8486421118188385828936) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332690018385) (lf 138001460691006) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227973) (lf 8781650089261079969866) (lf 3227973) (lf 3227973))) (node (node (lf 10625612834976808796184) (lf 8043735273822407524396) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 117111747289221) (lf 8486511200076538052698) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974473) (lf 76971719786508) (lf 1974473) (lf 1974473)) (lf 954857684640038919))) (node (node (node (lf 221195) (lf 1117009265149542484) (lf 221195) (lf 221195)) (node (lf 95669055742090) (lf 8855301946572114755638) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449862223) (lf 1130500273425743892) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 936833390794637338) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 900803493190123544) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174817457) (lf 119853881704506) (lf 16174817457) (lf 16174817457)) (node (lf 2023647) (lf 1130500274633703462) (lf 2023647) (lf 2023647)) (node (lf 3244303) (lf 8781505956480817807402) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 9150485866255372320796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372703) (lf 1008916274808094792) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806339) (lf 1130525566220091472) (lf 6778806339) (lf 6778806339)) (lf 3342681)) (node (node (lf 11476983971) (lf 1116987273641803820) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 9150612004428334268512) (lf 1646665) (lf 1646665)) (node (lf 1080994217999302828) (lf 855760900920426508) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 98963160465419))))) (node (node (node (node (node (lf 286725) (lf 100059450884107) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 981883680853540916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48383880929348) (lf 1117015860944126048) (lf 48383880929348) (lf 48383880929348)) (node (lf 7584211047) (lf 8191264172823892541452) (lf 7584211047) (lf 7584211047))) (node (node (lf 1400971) (lf 119853881704459) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 8855337975369133785142) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 1130517865612050452) (lf 1695947) (lf 1695947)) (node (lf 974903) (lf 11408850976) (lf 974903) (lf 974903))) (node (node (lf 46732801187861) (lf 1080947480969297944) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 1080987063388209210) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 1130511269750145062) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 999892582073565226) (lf 3195157) (lf 3195157))) (node (node (lf 711654513434574986) (lf 8265096193911231774748) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 8855464086054305038408) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 81372987424776) (lf 15369789603) (lf 15369789603)) (lf 3342687))) (node (node (node (lf 1335443) (lf 123154631229498) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 918833287144243252) (lf 15369347237) (lf 15369347237)) (node (lf 58829979607107) (lf 137997836353544) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 7453277320681902964756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046280383705464964) (lf 1117018059967332363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 8486511180285328752694) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771788) (lf 1130534358420930582) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2105589) (lf 999910174259494944) (lf 2105589) (lf 2105589))) (node (node (lf 117110136348821) (lf 8265060162915189489688) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557064724) (lf 9150503900445091135552) (lf 3557064724) (lf 3557064724)) (node (lf 51683154083914) (lf 1130525563669954602) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244321) (lf 13556711498) (lf 3244321) (lf 3244321))) (node (node (lf 10537353364) (lf 8264952087519248678956) (lf 10537353364) (lf 10537353364)) (node (lf 6644392003) (lf 9150593979034708475980) (lf 6644392003) (lf 6644392003)) (node (lf 64878568857698) (lf 111059801817096) (lf 64878568857698) (lf 64878568857698)) (lf 1116976279800709144))) (node (node (node (lf 10000343173) (lf 1008911876090232839) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 1026919678201331764) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 1130525561388253192) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 122055857782806) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1695883) (lf 8412417942723020161048) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 1026926274868150330) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906933904) (lf 137999849668640) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17248952513) (lf 96768163708966) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282175639) (lf 9150593950447406153752) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 1026926275271098432) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087631) (lf 16845979722) (lf 6376087631) (lf 6376087631)) (node (lf 3326251) (lf 8781587032269226901566) (lf 3326251) (lf 3326251))) (node (node (lf 12819095707) (lf 9150449846254446313516) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 9150593983432754987092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16175128777) (lf 7453160222693544607756) (lf 16175128777) (lf 16175128777)) (lf 1035913683047514123))) (node (node (node (lf 1188989885655097350) (lf 1080973871060746312) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 25841543503907) (lf 1035927976698921014) (lf 25841543503907) (lf 25841543503907)) (node (lf 1062963875027697860) (lf 1130517865075179532) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056419) (lf 96767358402586) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 8264952076524132401176) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 112157300195386) (lf 106114751783085) (lf 106114751783085)) (node (lf 48384216547396) (lf 16443015204) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260681) (lf 999890383050309670) (lf 3260681) (lf 3260681))) (node (node (lf 84122707067016) (lf 864776894657544220) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738356244535) (lf 8412670170690432434248) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332622835744) (lf 1103496271069052996) (lf 53332622835744) (lf 53332622835744)) (lf 3342667)) (node (node (lf 2617548835) (lf 9150539918246993887276) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 1026940568922259546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 58830516477995) (lf 7010528436916257636364) (lf 58830516477995) (lf 58830516477995)) (lf 1035922479140667403)))) (node (node (node (node (lf 286731) (lf 900819990360948790) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 8043645206227906461748) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712329) (lf 9150621013826612281444) (lf 1712329) (lf 1712329)) (node (lf 7449960527) (lf 82473304375316) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217805837) (lf 1117012563684425818) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299309580) (lf 8043735279319965663286) (lf 26391299309580) (lf 26391299309580)) (node (lf 1958095) (lf 1130493676490096662) (lf 1958095) (lf 1958095)) (node (lf 2023655) (lf 13556596768) (lf 2023655) (lf 2023655))) (node (node (lf 99516071190675) (lf 8043645190834743672856) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840803) (lf 126450951569466) (lf 3959840803) (lf 3959840803)) (node (lf 66526426865689) (lf 137999850078246) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 7231979457584931782704) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 981870487788011548) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362584112) (lf 9150620998433449492552) (lf 4362584112) (lf 4362584112)) (node (lf 1876069) (lf 7010456377123196321800) (lf 1876069) (lf 1876069)) (lf 3252619))) (node (node (node (lf 1089541) (lf 9329000506) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 8265096207105371308084) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 1103478674856214536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7583957040) (lf 8781559987581718446100) (lf 7583957040) (lf 7583957040))) (node (node (lf 647179) (lf 1080990361923141643) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 1026920777712959542) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353743) (lf 1130496975293464602) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986864223) (lf 91270471270436) (lf 7986864223) (lf 7986864223))) (node (node (lf 7822230220957885309074) (lf 8043735262827291246616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098977826827436180) (lf 954868681233039424) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245066907) (lf 1130507971886301232) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 122059750096976) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 819749697295401004) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 1035940071595622476) (lf 15235326147) (lf 15235326147)) (node (lf 1958119) (lf 7231979435594699227144) (lf 1958119) (lf 1958119)) (lf 85765799510027))) (node (node (node (lf 11074117765) (lf 1035933474257109003) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 8855473082258443518004) (lf 11879637157) (lf 11879637157)) (node (lf 43985633099788) (lf 1130485979237498892) (lf 43985633099788) (lf 43985633099788)) (node (lf 811091) (lf 909811792090497050) (lf 811091) (lf 811091))) (node (node (lf 927837191354318986) (lf 6715389545532692463640) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040583343) (lf 1116998268757737530) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 2056224) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 111061815083046) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 1116976278525526040) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 9150620994035402981440) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025195679) (lf 16443490398) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260721) (lf 909834882774548548) (lf 3260721) (lf 3260721))) (node (node (lf 14966841503) (lf 8412616112101741101100) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 9150611997831264501844) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712081637) (lf 7453178237092054122508) (lf 16712081637) (lf 16712081637)) (lf 810742494416699403))) (node (node (node (lf 10268844169) (lf 112159515033676) (lf 10268844169) (lf 10268844169)) (node (lf 58827831877675) (lf 7379562420672666271798) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027648652) (lf 1130534357749841932) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859763) (lf 114359544709146) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 9150395792063801491480) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 1026937269984591930) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 1130514568150859812) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 11409227818) (lf 3195149) (lf 3195149))) (node (node (lf 10268885128) (lf 8043645193033766928412) (lf 10268885128) (lf 10268885128)) (node (lf 4362592311) (lf 9150539933640156676168) (lf 4362592311) (lf 4362592311)) (node (lf 15101313232) (lf 1103512763743715396) (lf 15101313232) (lf 15101313232)) (lf 3260753)) (node (node (lf 6644097059) (lf 8855446056262632734764) (lf 6644097059) (lf 6644097059)) (node (lf 1646787) (lf 9150621008329054142554) (lf 1646787) (lf 1646787)) (node (lf 58830449360938) (lf 104463000387596) (lf 58830449360938) (lf 58830449360938)) (lf 819754097556504628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381418037302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 7822320306140008218676) (lf 11611185315) (lf 11611185315)) (node (lf 114912455598217) (lf 1117019159479009382) (lf 114912455598217) (lf 114912455598217)) (node (lf 110620845065368920025317422) (lf 9932374036) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887797121271134789642) (lf 1080987063388209159) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 95119232770189) (lf 8855392018564662329398) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 16442900502) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121139288) (lf 909831583300042784) (lf 8121139288) (lf 8121139288))) (node (node (lf 117110136283283) (lf 7527172385566955733016) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 1117024657037197370) (lf 12148170899) (lf 12148170899)) (node (lf 66526426767385) (lf 1130500274902138922) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326231) (lf 114361960628286) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 8855446047466539712540) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953567408) (lf 8043735291414593568844) (lf 12953567408) (lf 12953567408)) (node (lf 6778552356) (lf 91268592222216) (lf 6778552356) (lf 6778552356)) (lf 100064886702087))) (node (node (node (lf 4630585349) (lf 136347495383051) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 981883681927544884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416439491) (lf 1130507969201946632) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303419363537) (lf 909809593067241494) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 647215) (lf 136347495776267) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 9150620988537844842550) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 1130507970409906202) (lf 132506252353741) (lf 132506252353741)) (node (lf 7919747166) (lf 7674701308757696561188) (lf 7919747166) (lf 7919747166))) (node (node (lf 1237015) (lf 8855392002071987912728) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 8486484164185122619456) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126021967331868826) (lf 1130517867491098672) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227943) (lf 7453367415764194721854) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 981879282807029804) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 8486484175180238897236) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 909801897425715208) (lf 16040911075) (lf 16040911075)) (lf 864776899690758172))) (node (node (node (lf 13221798021) (lf 1080969471201902603) (lf 13221798021) (lf 13221798021)) (node (lf 1450151) (lf 9150666023434607001652) (lf 1450151) (lf 1450151)) (node (lf 114912724082829) (lf 1103473177566429196) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 7453232287984164061210) (lf 2023669) (lf 2023669))) (node (node (lf 11879456905) (lf 8043555118842196099096) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 1026930672914726970) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 138002668584992) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 130853024677926) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768329) (lf 810733701947621404) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576115739) (lf 7822338331533634011208) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070879) (lf 1130511271360757822) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 8781587038866296668234) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 7822338316140471222316) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377215173) (lf 1080980466318524500) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876169) (lf 9395503116) (lf 1876169) (lf 1876169)) (lf 94567328596012))) (node (node (node (lf 900803498022609028) (lf 1035944469373550603) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90068884532267570048622602) (lf 8412580088802280210486) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1130493676355878932) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 8191210137324945391642) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 8264961083723387158552) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 1008926169741606970) (lf 132504104607917) (lf 132504104607917)) (node (lf 134154714382484) (lf 1130525563267301412) (lf 134154714382484) (lf 134154714382484)) (node (lf 3326221) (lf 7453340383171314171946) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 7822320292945868685340) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 9150566955237920948296) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 1130525565817438282) (lf 1859683) (lf 1859683)) (lf 3211609)) (node (node (lf 11476967587) (lf 1035922479409578028) (lf 11476967587) (lf 11476967587)) (node (lf 1892547) (lf 8486529217773582450784) (lf 1892547) (lf 1892547)) (node (lf 15906676941) (lf 7231979437793722482700) (lf 15906676941) (lf 15906676941)) (lf 981883684142137396)))) (node (node (node (node (lf 1597573) (lf 105557411708935) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 900818888634728500) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 1130484879457419272) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436039342) (lf 7453223277486374420500) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 95118293049477) (lf 1117015860944044043) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 981884781439172662) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 1130514567211335702) (lf 62128917192781) (lf 62128917192781)) (node (lf 140754200477940) (lf 1071961172301299744) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117108257235077) (lf 8486403077401597247512) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 8855337980866691924032) (lf 1482805) (lf 1482805)) (node (lf 52232909905995) (lf 1130511270018580522) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 111063828348996) (lf 3277083) (lf 3277083))) (node (node (lf 15944663597068) (lf 9150620974244193681436) (lf 15944663597068) (lf 15944663597068)) (node (lf 17181450416) (lf 8265123241897275113548) (lf 17181450416) (lf 17181450416)) (node (lf 9003074083391570215076) (lf 747672310840082440) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 83572212318232))) (node (node (node (lf 2483200005) (lf 954868679756480523) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 8486511179185817124916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982089117834) (lf 1103496267042521096) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057660081) (lf 104463671476246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433745) (lf 702645108646051864) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 918839882200645690) (lf 11879702695) (lf 11879702695)) (node (lf 8855446076609906966728) (lf 137999044771866) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17249018097) (lf 909817290588504100) (lf 17249018097) (lf 17249018097))) (node (node (lf 10256632915856673923078) (lf 8412724187497681911832) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 531458844581576742) (lf 8412724209487914467392) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1826911) (lf 16443228222) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7674755366246876266558) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 7379562415175108132908) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 8412724220483030745172) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999717) (lf 81373255860236) (lf 16711999717) (lf 16711999717)) (lf 981870486713761803))) (node (node (node (lf 1122313) (lf 1008916274136809479) (lf 1122313) (lf 1122313)) (node (lf 1351817) (lf 954863182198292534) (lf 1351817) (lf 1351817)) (node (lf 130306155323589) (lf 16442818572) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056439) (lf 7453250302382673575962) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 7084360455804573614104) (lf 1204243) (lf 1204243)) (node (lf 1369155862660497452) (lf 954875276826345530) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14698569923) (lf 1103473179177041956) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 882796792335859750) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233365) (lf 7822239228152575868956) (lf 48930482233365) (lf 48930482233365)) (node (lf 34088820293658) (lf 918844282260521032) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332690018337) (lf 1130525565012131902) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260741) (lf 1071971067906162768) (lf 3260741) (lf 3260741))) (node (node (lf 10625756950164884652056) (lf 8265096202707324796972) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 125907840311429) (lf 1008926170412744794) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040009) (lf 738667310608580620) (lf 2040009) (lf 2040009)) (lf 954857688331354156))) (node (node (node (lf 352267) (lf 1008926169741606923) (lf 352267) (lf 352267)) (node (lf 94569476931722) (lf 9150449851752004452406) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 16442884116) (lf 14027448523) (lf 14027448523)) (node (lf 991351) (lf 8781587012478017601562) (lf 991351) (lf 991351))) (node (node (lf 29139004497941) (lf 918817891968040984) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607889) (lf 1080983764853276730) (lf 132504104607889) (lf 132504104607889)) (node (lf 1826967) (lf 16443031590) (lf 1826967) (lf 1826967)) (node (lf 3260687) (lf 882798991359115306) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 8265060165114212745244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 8855446071655795523656) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 1130534362313244752) (lf 7181492323) (lf 7181492323)) (lf 3162463)) (node (node (lf 12013854883) (lf 9150666019036560490540) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 1035951066711900256) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 8781505939988143390732) (lf 1957999) (lf 1957999)) (lf 1080962874132037643))))))
set_option maxRecDepth 524288 in
private def p34244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32bc690847d0102017427f8d27037a22ac05c90070dfa0e2c36b83810e6e0ccc12048ab839613fc6938523037a020402e80b90506020402e86fb0dfa1b4c36b871b0eca1cdc120823d0666004400a8ff3071205f421480c50322110404780a918b5221604382c704fa428c0e586a50d46097c84b829e8f13072c27f90091aaa34b415787510f1222ac2f28d6d195a22146884d6d80fe01740f5909f04ea1cd45f5c7930e7d22166aa87511a5a072c3c488ab0bca11ec03f82af0d4206f4291888501721bf436b8d010e6e427a455c07f039613fc3508fbb201232ec6848d77037a07ac23e905c8f1301fc27f86a11f7640241578283050a0a1c3c4862705b222ac65d8d091aee06f402e909f08fa404259cd07d0e6d22ae350847b0bca22ac59c805d2166221259cc47b0bca22ac03f86a30d422fac36b8737213e32b4291839f16712fae37e80b9037a06dc65448ab80fe31b467b8d111afa020c027805d01aa029c84f844108c21cd46b686d3074641d23c4c4ff20120abc858847b0bca185c3c486d70e6e22ac68888b380ba427a455c6a11166172445590b517d522ce35088b317e242d684f90b38a4632b2858c07f0d423eec1578d0900ba427c39b86d70dfa1a847dd900919760abc27f8d7708fa06f405c50af8362065405c8093215b1be43c886eca147021c163827d21464142855c28b05bd42a604180450145429e853807702ca069a853c045008e06aa80dc47f2035429605c86df0e05428e04182c704fa0a5c13150a183ca0a0284fc1eb0479406e04186a120354276351866b0cbe0d3c84dc39f070142662ee83faa12f0b1c7f85095804e0a02849c6a108f641b67dd8d34a0130214804475185961d440d790548ea335543a882cb0d460e7c1c0838506660d1c0e781c71a5a01fc64c825920d91d463a89051201e346a848c7110271423e7dd8cbaa11b0184002813885c30b8405c508b81220b6c844c6ef210f1e4c3a55085a0fe02e2830d0610171420e3c78710a1032d443068b4ca0ff1c4483ec78f0df941b661a805b055e333c65a906d02ae039c830c6ff1f6a04e23a8c25320c10b8638082e10dbb1b743a8507ba0f633040e08c8aa0f706e40de8ca4a0f301f403f8caea0c30b2c35190611fe141de67482851a3541d63b2842aa0e71e443865061a0c233a2838c0830322064c051804d18ed41868308d2ca077016c81d506f80b600d40ab906980c2400e05c90030dc141866aa82cb0106418468d81e90396073c0d780cb050a0ad403f90690e921b3c37c906d9932354402d847d017141a615a80830d420b7c3138c991a96016c834901b1a8d41ae3c5871ea0d30ad403f847b0bca419e13a90659ffe1cfa831c6a3017a3fc2830c1fd0501417e20483e6a0bb0aac02e80b9200e1bf41c586d707021cdc199823aa0b70ccc1c05027a04e1cca82cc1b90271415e3c88732a0ab1a8c7f850538f261c6a828c6a5209f0a841528087058e412a826c2a5209707dc14050498e46077a81bc0e700b640da823c385019e0e2c23881dd208b02e4821d0030e454106350903f810a062a7fdcffb032a020c637503d8d9e1b84030503b81ce40e605c90378dfa40d636b8711027540ce0e38feaa06303a40a6502f847640b6389878b0e7140ae09c806120531c34813c7910dc1409639290238f261c1a810c4410851403e043900ea03f1bf405c501d80ba401a80dc45708793e960448fa4a0331c540f5823b202f1b7439d50158af617a2809c5231fe9404639d80b90dba1c02804c6a12011403e163827ca01b0214804500b83d608ea804c0f1031d401e16d900581721d24801c7910df1400635082db0e921b3c37c80b908e63fd27ffc6d31ffb1bec05c4ffb8322064c0ca8c8918de3fe602680a29fef1a8423c8ff59f7635e27f9c0bd017e0e227f8c39f07093fbe34286b89fdb08ac1954feb8d423fa6042818e9fcf19a432f838387f612342814381870603241c04fe5859e188c06583849fc719e41e984f08d3f19e434f4fe183fe08043394fdf828e0d3a7eec6810d2d3f6e0ba819a9fb319fc35d4fd78cf60c4c1964fd58d1a3f127e9c6850d753f467d4802c9f9719d42688fca9f9f13342944fcd8d0e1aea7e5c12709e53f2608d81a69f8f19e4268811b09e53f163618fc38cea1a7a176c2ff05da033a7e0c027005216327dfc2c504f513262fb83db08cd12fe25f80c109910cfe343836f067d3ef61d88f969f77022424383b1087d0cae33d832a9f731e443a44fb78d1e0fea7dac78b0e253ece2438fb187f63ebe2d58fad8b6619ca7d5c0c700593ea60fc81fb0ce53e9e347848707f53e96244843e9f4712440674fa18cc219b42814f9f88e6129a3bfc7910efd3e76074812c9f37120c2634f998f221da27cbc089090e10e27cac6a30ae915ae2b586ac9f27120c26380bd0ab13e4661e8523188d3e3e36486ac9f1b140c3478f8a9f0b02241d58f849f1712042048f8987520fea7c1c4811f053e1e06c841700ed3e1622a847f08713e0e20884c69f0308d4110802c8d371a0c28a869a9eff19a432d86ac9efb108c2934f7b8cd2196c7bcc5fb0d593dde338866304960d3a7bac4230a5912b625684bd019d3dce33f86989ee303dc0c44f6f89aa135c0164f6d8c9a0c827b5c2d90c5d3da6186836706b93d9e0fe82c504993d9624e84a1174d) (ReplayFast.packedGroup 6 0x187a8a5d0ad01713e6605c84a91f321be28a4c0e301c232b48048c90a28f345c1ac8d2ea28b021c1624293810e0a4c13f512782a6449a8a1d0c303b9328e66c8ca2a28301640488063227f4304378513d81ce04e289dc1c722730b041c24ba997ca108c5d4513780fe09ca88bd117017144d67f580eb035944ce1b5838ea2634024335865f02ce3fe41a647018e0202e423c912f9a0e3352896c0590366077409c912ba1061c9a894c78b0e8543d67f580eb201243d4638912782ba3232892c7730eae1bda891c09122431d143c286f4a23f020c069829b115542968528772858b07f41628280a23b1e1436d511ba012032c0e4861f194a446635a8ca6a08b41140f051178f161bfa66cccd9191a058c6104cd982b605646134ca3994633640ab8c44a22b18e430f51138e0202e2882ccb72012326a7f8d0091969196618383228317062c32c8cb51fe2350287dc2811a393fc680486a321f63fc4335865f069943ee335865f069a3ee61c58a7b22311cf639e8fb905b53fc61ce89fa961f1ad427f8cc0938b26ec1b589c493f729ec56546599fe2062e0c5866b0cbe196487e8cb5201244140e38385069e0bbc17e824b13f6186c87d89f6935f095c1a74659961e19ac32f9113196e26bc177865914f526be8898cb7161e19ac32f83770cb226ba53dc37706d629ea889d009161e19ac32f834d22260bbc88a89aea22719ac32f834d161e444c53d911586ee3502889cb0f06d63502587c66b0cbe26ec17782e515962c3c65a9009069a4452587c385038e32d20c5c66b0cbe062c88b911321fa32d48049105038e0e141a782fd04962c4c587861b21f5444e0c59113196944661b78a68a22719ac32f9009069a29a488c911315954466351839aa22f062c7f88cb5201219ac32f86a307320d34565911594d2444e1b78d40a2230e74565510f84f21d0439f878f0f261cdc3a5900b213e0dbc2d0910d85c6189430c4ff19fe232d2885c1cb069d3fc67f88d2ca213341c6ac51079ab211ec6b04707810a1c1a882d0fd2207071c1c4470784fe09f401380c91fd509a60f2827e831709a40c5465984ae0d2a134ccb506ee0d941b590090cd6197c351834d073629ea0c5c35f06c20c44186830704d21c1c32c8283196e30dc8048c9b2206318487f8c8319a205448048c9b19a206cc87f8c8300b604e438687130f221e2c38287390316402c01f8d0304a233aa881c289050e33ac12d8d2e8e0f196465b8cd12012326c0ab8706a01307148044707a202016414180610dc21b8c3c887930e661c1c8058d0303163184144828719d6093c697418b810a1a8487f8c83021206440c5818d017a006c05150ff810a1a8487f5101810a1a84018803318c2320c87fc0eb0346063232cc65919691b7e23c86de8cb343f40e38ff10cb20e1287ec2cf05820b7232cc1c720123fe432c866b0cbe34b417e82eb07120cb41a7824b14a6186c52690fb8c0e35527f8c1c70d460b4c16e82cf1fe143e618690f786ee0d7a87ac15702a631d2879c2cf21e31214319861ea1df1c1c3c986e2a1db0c1c1af50eb995e179465d4f919f22308a871c49f084635ca84dc2d30d46426c87182d305ba0b3c335865f0d460d3c0e58ff0a1d3123c86d50e7890a033a872c2a9055633ea871c2d305ba1a8c1cf838104963f92870c4792169437e06890a89ff303ac8194c73817a030c7fc4c4da1be31cc626819318a131ce0cc819518e5437e63a8ca9032e314a63bcc7702a2323a86ec0cb21b7188c2e4861ea1b30b4c16e50d799aa06cc64f50d5860e0c82851d0a3191606c464650d3835e33240d881b3195e402464950c58f221cf284bd0c5212e316a868c6a1219f3eec690505d810e0b1c13e82810506079482e50cd8062024a865c78f0e6d43266498c7b185a431e0a98138a18b0a2c1438ce2a1871c9c860c78f0dc9221602e8884a17f179468450bd8d4211ec85a50b380b642ca85dc15719a942e61d5846ea16f032c1c450b59f763422840cfbb19dd2d4e7b98b5296972d2c3039080a16702e437e86d78dae1c440a050b18c0e0b7a851c1b3037232a2843c73f210e0b7a16ec75105ba427284bc28518a92216019806085bb1d4444282dca0fb1e4c3775005a00a0b7a683c6a11f750b7616e8b738d423eec6a347898666402a36fc6a1211d0b7683e81cb201241e43c485a11a5a1d446aa86a50d461a8423d85e516e632b402e84ff19820b741418285050e32ac628825f009e308c30386df0c8e2fc42a1856d18091b7e041840f01aa12047c583fb014e32e41d08441006e32fc21584030ece019436f86ea85bb07ac02e82dc96e7355483e87890ea2428c2f28b7309fe34425b9c5a10d4a1a8c35086690cb2148c3038bf10c8e17442ee8be716e63e2c68383c1212d428e6aa878906ca169485186ba8da713fc6be46cf89fe31b216ec2af04ea1cf439f86cf0da61d2439a900b06660e041c5860705b9428e3c48d550b4a41f42f286a10a46181c5f885db0d322fca84bc4f1177141f60e5900920f21e246aa8d2d055e1d443508cfb195e01747dd84ff1a42349c23d81bd0a4602e437c86fb0dfa1b3c36986d70e921d9439b907d04760ccc1c0838b0c0e0b8a83ec6a11f76348423d80150c1a10ba83ac0d51157013c0514789839640246aa8d2d055e1d443508fbb09fe1e244428cfb1a4e)) (q (ReplayFast.packedGroup 6 0x31846758d57014a447c22d915f1ab20aac239900300cd45de0568cb701ce055c0d7805922ed454686680ad196e039c0ab81af00b245448bbc06322d71b843c8870d0275454605e80c3005e00c401b8c612292355a87dc0c9018607940f590faa19b0ff48a88d5b219a355c8b3c4031ab945462028d5ca19b02b465b80e700fa055c0d780cb017a016409d870d0f221bb4391915103be156c260844108c243346305151817a030c0c9819519063184026914988c2029285ac0ad06660e0419c8cb701ce055c0d78059032242d40ef90e1a06a1c9a85ac0ad03520ccc1c08339196e039c0ab81af00b204ec38687910dc242d46ae83fd0ab6032c05e85631ab6100c26084611aad42d60ab908580b2019a1b4c38b03ea0ccc1c0836f1a0508fe0bd90350e3907d60ab80ad035e01640fa823f195a01f489e870d0e261e443c586e10dfe0da405c908519c2423601a8060a10b02f4061805900c200bc0188c59223e028c67e829721c9412e01890b486d3438468881cf1a060e348a88cfc847f055c05681af219e0da4658823f19560a4c8258cae847f055c05681af0196032402c81e72056423415c878519861cec11f4369835e433c1b4815700b244f438687910dc2421462e803100c1433e0ab82ab2055421602c8157035e44f4389878b0e721c343c886e101960324842902b00c20ae40038035214208fe11f85a10c4542d60ca8090a14334a41498cf8a10b055c0d7904b856240aa0fac1f5015a06a41b4c05902ae06bc1b4913d0e1a1e4437087130f161ce40ab81af0196032402c902b00c20aac15882b9000e00d4825823f22a616843118d2886d3055c05681af019240ac15582b11962454c65741f5815a06440ab8137035e01643508cad00fa039c89e87130e221e2c3c786ff0e3a05ec0be90b500fa06bc335865f0a4634440e783531a063ee41b48425017102b60d780cb0192030c35081c7039202b485081f5210a340c6888cc722c6459c67d870705020a0c013802b031a10fc0c88d090102433c1c68cfd22d6454c3c58c590de60242867c15722c60774896872922921e2c63c86f321fe024462c5085a28a45dc848912721094246350807f0102433a842d14503ea42840e381af00b2421468e8cc902ae460405c86fd22fe1e3c0029090a303451406580c9057608e4694517fa1424514664815720794216850908522f7055c667508583ea42840e381af00b245ec002910102720acc842506980b241a28bec2b3055234ba8bdc1c7035e032c0648059207a02e48bcc2b3056a08e46b0503d80b240f28bbc1c91aa107d60e481f51aa145c67dd8d768ddf17946bb41f5a14202b40e381af0196032406180590d4207d46818cc702ae43848b1916719f61c1c1408283004e00ac0c6843f0322342404091710f261bbc0488c5922a633f41c682ad200d45c637d872501720db40ee5167815a458c87090a1198e055c0e38d03035e016403f82b320d1458e018803318b243fc63c50e18d4243820fac1f5224f11f42d88ff6a1030aec694506f871a0b8a0fac1f520de094c3509080a0df071c0fa9109228a41bc68d511b9f763562837c07f214206bc159906f199d07d68a28173031607d488cc5e51a3507d6199911903ea16ec6aa41f581960324126862303ea33e288cc081228a42840e381af0196032411c8d6119ba34a4159906ea14340240e48ca5038e326c0568c910b624462380c561095116c606580c9047316c431140ad8392071c80481af0192016405687011936329415b91630472459c05c86fd0f1e1cdc06480c3201608ec8508c92847340240e3870119360adc64680ad0cd6197c11c835300b21a8c1ce8c95071a202c88d4701815a072480481af00b245c415b902b224e055c63a8cdb21fe314c03d91750e761e1438051758192030c805823b21423322815c059211a1e1439d823b0022001c815508d80b21ba438a908ca2e711f47fb4b39967209028b8c0ad038e06bc02c910119a2055c03086e10f221c3409f516f8d420dac530516d9f7633528b5c713035e31c602c8157027d02b60568c70a08702e482181e298e3071c80480590d46323464d82b718e20e748af838d223645a61bb8820a237402464681c719360e340e48ca522c606bc06480b90df21e443a482e30c4a446a638d009039232948b181c719360adc0b9818b035e032c06480c300b21a848b380b90df21e443769169189e00c48b5912718e203ac0c68191012602442208283087a1c1c64f8c93088a17946509115194d45ae8049169189e00c40e48ca522c6071c64d82b7035e0164064916720d140f681e86f8a2d340240e48ca522c6071c64d82b7191a06bc02c80c922ce02e437c87910dc243fc638803302ba01828b3c07f00f6324c8a98c4ea2c71a8423c8fbb193d02b60e380c9018601643508339220233440ab80610dc21b8c3c887930df21c343779163015a0aac1588d2f1a3a1c1c8a98281050631840138091032206328b1c1c719a2055c0d7805922c6320c070813aa2cb11e405c5163838e07246af81af00b243fc630807b0172458623c9108a2bf34bc19c8c94a2bb420c38e515b9f722b2a8acc7850e89412e6728d17010e412a8abd15719850a4e0fb8292a2af0d64694475d8f1e1d728aac1f70541454e041829504f9454623890bd1a2a453e161914d8c6a) (q (ReplayFast.packedGroup 6 0x16c40bc81f50ea233440f981f5228a1d440bc80ad0d4633746548cc9073a0d6419e8aca83e705e466e8059015a07d40bc8751228a404c66881f319920cf62f2912e866f0cf419b865483e741e40c58cc9035e0d6435881f30e7e1e4c37d916d017107ce13b82d91626176c34c8b1483e307cc0f88654847f1abc1ad865482f307d406580c9047e187c3a88ffb047e07d406580c90c3e1d44351839d02f22d2c8a29013015a41e40d780590d421a948388c55198634a48ab904b15862b2c1509007200210946bf901b1af1315605681f5228a41e40d7805918a941c605681f5228a41e40d780591ac2315630590069697350416c80cb0192187c0fa9145015a315456589fb22ae092c5a54c558196032430f8b518c0635520bcc6a303ea032c064823f0c3e1d441ce9145015a1a8462a8ffb16762b345a8826f1a5232bc68e86b502f205d41bb8d27039a324c81bc15722593fee1c68d4098ab07d48a280cb019208fc30f875120261a8c1ce80ad035e016462a907905c22b345a8860f22ae358262ac38d1ac2315423d910898ab02b40fa914520f206bc02c9004847f07d48a286a30d4a40dc7fd8751073a404c11f8253053d1d360ab913c847f43ec31280ad03ea451483c81af00b21d346a88c55039a022c01881a9047e0a1c8388cb7193643340ca9140a0e30e3482589c505c2183c661423f815a07340fa9145035e01646578d1d192606541c680e7047e0ddc896474d80b200d403086e50f1e1d3416f906f050a347262ac1f5228a02b40d780bd00b235440e6918b191e33ac6558c5520e2338c1ac823ea317094c0fa51278df202e287dd0fb039a354287dc1571931412e1c68359136540de0fa91270c4a02b40fa914520f206bc02c8ffb0ea2404c05c86f90f221d248378d40a02745f41568d1c9ff716c40fa4ff78196032486d41f58196032486d81f49a670d6457b41f59a66072c0fa836986d20ae415d8d0286d3345415b8d6083eb34cc0e581f5015a06bc06480c300b20da468a8cc319ba35846c28ff700fa02e437c87910dc23fec694828103ee33e484681631b053fee0568cc300fa06bc02c8ff701721bec3c9873f0e3602f4350835903d609cc1418ffb202605fa1b4cd33039607d405686a106d234446af8cc1206e349c1ac904b216311ec8b8504ba06e349c0f580ad198201f40d780590d4202e437d87930e7e09e42f29170a06f02b4660807d035e032c06480c300b21a84140802b03ca07dc21f8cf71aee00d423d918e86d334cc0e5904b206e462c1b490b103961ad487d50b188fa06bc02c807d01721be43c887490396460c35a80c901863474697827d050642c28c5cd33039602b435a8cb6a06f1a8c69981cb20960e7423e80ad035e01fc8c58cad196e32a465881eb071a40da825c47d015a1a84825818b195a46447dd90eaa32302b40d780cb0192030c02c828122a600ac0f28c5100f600c48c7c0b922d7460c37c85a10f221b848b5504b9a66072c82586b519a1412e23e81af00b201f405c918b0df21e443768d3303961ad403e80c90186347413e91530506412c630518d8d6a34728c5c47d035e016403e80b90df61e4c3b28d3303961a847dd807d08fa1a8435a8d590a4646262f28afd085e46061ad86af2301461e19d8335866a19528c2c5e515f934ce0fa8d32a307404411e5181874a0e9c32a41f583ea073464c516d8d4211ec8b6517f850609f28bbc0cb019245328b7c5e51a3940de15c805901721be437e87910f1e1d2439b82e3047a189430085a1169533a62ff82dc83eb07d46749037039e33428b5c3fb07fa0192870c73b0f0a1c540a04ce999d207d40568ca906720adc07381af00b20504389878b0e7245d281bc1371a67197c334850299d307d46634b7386de45ba539c6a114e60ddc56143698d6a340a0fac1f506d234040ab805916e61c9c3c786e50e2201840ab81af00b2001409d4b7396e6073c0ab81af00b2078c0ee819119d21c3438987910f161b843a486ff0e7201840178003000e00c401b90371a7615846995037835e032c05e80c901860aac16d82e3017208f414186250c12028c30f8c6e9a6702f40618c5d1a66452469b4ce9835e055c0f181cf015a01646748cc10abe32fa674c1af01ce04ea5b9c1cf02ae02b40d78059196a35440738b7319d245ac8464b73815a32d403e8157035e01641498d1b206e0ac405c847916e5423602c908c86d307d40ab80ad035e01641b490e1219e45dc65b8d2f01ce44f4896870d032206543c890cd18c21b84031911f006a33aa8bbc1af06d243840ab82b7205543861b480ad03ea055c0d780c900b232b468180e7227a4384896871118b206440c9878f18f21d4c639917719f60acc1bdc35906f50da60fa83691a0140d681a8740a2ef0a0c02c9153052e33f467082ad006a0b6c0309151a1821d32870c0ad195a01f40fa8157035e03240618059032a077411f872906b21e2c67d86f304fa0a0c0188090847f039c03e823e86d302b40ab81af00b20ce465b80e706d242d60c890e103b90da60568339196e01f409b81af017a030c02c90cd22a2356c8bb802f006200d401b8c6119d6355c05180a5223e0a0c22d915f1ab20aac239900683eb055c09b80ad035e02f40618059071607d4199838106d20ce465b807d216a43348a88d5b22ee00bc0188035006e) (ReplayFast.packedGroup 6 0xeac21e86a5057e33bc87480ce83db07b41ac81bb02ee01f405680590d423e7c23885590ab6107c27f8c9f1aea039c0ad813b0e1a1c443c8878f0e461c740bd8ae719aa078c0ca838d18c634d404182bf234d2b9e64f82b3233a342220fc17703da3e7c35080ad08e215642ad8359056606ec03e805f08f611cc20f842515ce20bc88891a322f235fc27f870d0e2612dc25c87910f1633746518b13019e1c8c3a182bf03c609dc16c8d3ca22311c41b2866b0cbe44448a791ab1a2a13fc19c835314d144461b2866b0cbe1a8c27f83531f7244428d8c38d1595019e03390bba186078a7cfc1ed056606ec0bb807d00b202e437d86fd0f261e3c39f87111f3e07c427f8c9f01ce42ec09d4f9f83da0acc03e81bb00b202e437e878f0e2205dc2469179234607bc7cf919109fe327a8bcc0592356039c09d815b1b053e7e3508177015a12342ac855b03da0acc03e81bb00b202e437e878f0e6e1c4437d87930e7e1be43c8876906b20d9429f86a303de07ac13c8423232246ac8bc91ad0c3218947cf91af096e0e7455f836f201546be3698ca0a35b01648a45179858645e28d5c4ff194d46460dd807d232145e62468365015a19ac32f917909fe469c1a98ca7067220228bcc05922f146a602c800900c907c61ac82b300fa07c28d2c6b10ca9461e24891a29fcf120c2488d7e83db1a847dd81bb02ee02b48d091a503da11ec83884ff010e0b1486690bd0672335486791a91a6907b68d282bb037605dc03e805901721bf43c7871103da4514692c4ff1926039c09d815b1a4907b68d282bb00fa06ec02c80b90dfa1e3c3888177232e46ac0f781ed09fe464464f41ed82ee06ec15d807d00b202e437e878f0e2207bc29281ec83df016427f8c9101ce04ec0ad8d0e83db021c15d805901721bf43c787110df21e443a483650cd6197c27f83531a723f9c13f828305b60b7c7dc8601230607b40f74fe78dfa1e3c39b86f90f221b8402c802b03ca07dc11e823b0b420ce47f38c8f07fa461a69cc05922be34e464a815b027d46ae0438177015a46a615e91a78d421a8c2468559019e036c2ba5197857601f40dd8cfb09fe465a8d2c17723420d94335865f1a5235e404382c51a2a469421284ff06a6329c7dc80e7067233745348175206d46966948087058a34541b28369037601f427f9191194d428637e878f0e6e1be43c886e11a52021c1628d1506ca0da4056805921420af40f3908d050208ec0a7802706660ce40a68ca6a34312448d091a3859a08e28d0c4910376464c8cd84ff232a33ec6928c93233f056c8cec3392055466e15682b719f9466624881bb00fa13fc8ca8cfb232f464464951958592436a8c9c491229d464607383392165454e15e915282ef05dc6a8518f8362336a2d2c279002205ea2d1c5e30ca90cd604382bb01721bf43c78737200a0a0c13f81e5230608ec2d285a30669461e01a8064a2d70ccc1c44cef811233ba887c3ab21d3034c2374cef88fe036c06741778d423eec0bb4521806202520bbc5230a4245ac291817719ed07be05c86fd0f1e1cdc8c1824103de0cec32a452182ee148c6bc9173037a01f405680590a42348415a86b51ab20e2419980b90dfa1e3c3888737221e43a2290c1770a4635e48b981bd00fa1484677516ba1fa3562887c34721f61d3466a50e9856a02b468486b51ab20e2419990e899df016404382c50502342401581e503ee0ae467780b9006a45aa874c059201533de35a8d788a43031c0bb85231af245cc0de807d015a016416282811a12009c0f281f7057233bc05c80350df21bf43c8878f0dc21cdc030823b029e0ccc0a6838921f60ce46ac41778d423eec290817700fa01646bb8cf7090a43a415382c3059a0b3c1648d3b1a22357c69381eb0376461c212910ea30f12147fdc0591ff6460a874d0f119ef14846bb852502ee01f402c8d7d08e643a415382cd059e0b246888d5f1a4e07ac0dd80b90df61bf43c9878f0e7e1cdc13c900b0bce461a62ac059058a0a0468881f7056e315467b4ffb8b4218cc30c45218a4243a429181bd00fa1a847dd82c9059a0a9c06680591a42342431981eb0c3216842a391828a4343a41678ffb21d20b3415385210a4606f40bb807d0d42463c7dd80591ae6342423a81eb0172460c37d86fd0f261e3c39f873704f208ec2bf9186a31f43a4164852321a1462e63182a120c70a1c8254f998d4a021c13e8281019e07dc8c842ff8c4a0b8a0bbcd5102ee3fec16780ad070a148c6a380890916033c30f82ff20c505de291817700fa02b435283591f32021c16282c904fa0a040f281f7231e462c240861f019e18e48c8c0d50549463e04382c9050200ac350848b087d462e02c8d731a12123c23a82b722f3188c8a4c5a12305315605c803518a935866538d6101ce0d640c0512f9936327c884c179085d1bbe35a86ee8e071c0c05c41f18bca14940f88278a1f732942918c9ea19b329c23d8c9ea10345e48a28d1d047216c2838d0d108f634a2654c5b119513fd63508ff49ff71a846af8fbb0a4635627ccd0d10a46349a654cd1d056a358262ac6f90f221b8403241f580b2055c09d40ad83ea095c05641f18d6207c25a5c18b21d6330a217c5e5085d1abe05e80c3229116c61599080867b15847cc41f3a1821db20bcc2b306b2004c00a8181084e09e2056cd2d03ea)))) (q (q (ReplayFast.packedGroup 6 0x356c6aa80db19de446406750cd8d4243328c2d18d1a514606246848f22de2a7c8bdc6b51a6545be24784811afd44f62408d22a19b0d6441286b5019e036c6bf4635847e0afc056863519b306ec8dc46358c6a08fc05682bf07120d1c1998cd9228a43348d18d548c6b336411f82bf02ee01f405680590d42420405c86fd0f1e1c4431a91a3222a35546af8fbb234e44668588d58a22b0afc8a28177015a1a846998d2506b220948d34d2580b23492699c6a11a4e36147dd8359230a35da31ac07d00b2336411f82bf210202e437d87930eca45140bb86a1222a18d468e8d551f7634cc6ac46358a7e1ad431a5115847e0afc8a68cd9847e0afc8a280ad19b20d941c491b906660d1c2478d55219b01f402c8d1b056a02e437e878f0e2232648bd913c99b333642468b5099b308fc8a2848f195205dc03e80590d4202e437d87930eca336468e8d551f7612346ac8d5f1a6717948d9918115f9336611f9145091e32a403e8059017205dc3508d330d6a33641ac8afd0c1a16d457d4cd9891a349a5efc181000a01925a8c1bb037a357a11fc0ad0cd6197c11f82c107120d3c5a8847117be453c1608d5522e611ec3698cef09fe35da5efc471092646fc6744b51847e05dc88a8b5117be355416080ad0d42352c7dd80db1a8e033c043911911112f7e8508d4a96a3445411f82c1015a0e140bb86a10d46124c8df857319b2331c688856117be2204176861f16a22f8266cccd9058202b41c290cd1aaa0bf430f5115a22a12046a55115818e08fc16080ad222a469c66c5115847e123c6aa80c71a020b0405691a7219b333c24980ad05820e2419986a30ae6354403e8059057205dc350856117be183459ccb39017133660de918e8ddf0ac4805423f8d4208fc3778d5b19b211c485091c499b308fc3778d5b00fa016466c8d5f19a2120c0d890a106d202e437e84ff0f1e326c38891ca99b308fc3778d5b01b605dc03e80ad00b21a840de8cd921420da46aa80b90df61e4c3b28fbb1ab242c406782bd23123472858c6a1010e45bc44450a18586445266cc23f0dde2a7e2408d5a8ddf05dc05686a10cd6197c0dd86ef08e242842ac914f0ab63eec27f8353219a2dcc66c90bd0672183c54f4cd980be45e46c1870d19b233743c891cca1431a84850917321623612850c471229d1bbe0dd807d00b21bbc246914f06d202e437e878f0e2207bc377848d037601f402c80ad02ee453c1b480b90df21e4439186a10ab2156c02f866b0cbe464427f8353191a328c5b981e28ddf46f48a78d5d047e46f48a7836902ee1a847dd90a123820d643778afca38302b435a8d7d1a4e036c88350a1837601f402c80b90df61e4c3b2873f0e3605dc3508d7f21423fd406d835903d605e4214882502fe09cc220808f03220a0c0548c6ea37b08fc24784811afa1ad46bf4c558f261d9211fc23f092602b435086a318aa46a62ba8558a20f021c15e80ce9b03022421e4c55891a08fe0bb807d00b21a8411f8ce918aa357c68181bd1f7635648a783691aaa02e437c86fb0f221e4c370876523660e8400a91a907fa3602674c6a108ea11cc8b84c55847e453c1b48d5d0d423eec03e81bb00b202e437d87930eca05dc6748405237a31548838d82a37b0ff403e81bb00b20e8400a8d81a2920fea674c6a11f761bec3c9876502ee01f46748d810c6a441e21791069b031a847dd8c558df61e4c3b2817700fa360485043a780b202e437c87910dc201940039182874b021c13e82f9019d08fe0bb807d00b21a8406380cd08e231546af81bd1f76123c6ac83691aaa02e437c86fb0f221e4c376871b0eca46cc0048013074a0e9c0c091bd047e34728ded15304fa31841418445012946ce21784291a3a11148a98c60a20f1ad46bb4d818d6a35dc693842922a611146364c5580b2123c238807d03760da405c8d3318aa101435a8d809a671bec3c9873f0e3606ec03e8ff5214205e46994d5d9a221ad468a4c558d423eec37d87930eca33a469986b5037611c406680c702ee01f462a4d338df61e4c3b2871b037611c406080c702ee01f47fa90a108520d642208443088a05fc6b88c6f032201440524c5598aa35dc2178d2699d31be43c886e1235118d624986a30ae605dc3508d8519ba42842b08d3283db168431a861a82ef46cc674817703da0b2c11c875083db05dc6749145236607b43508d2f1f76468c8099107237905de67486a102ee02b48d9855902e6017c15f8d5d07120d1c7ca80db194605bc87480830f3e06a40ba87989abb46cc67482bf047202b420f81ed220e470a674cd5d2382472467451cd8e46078a8e5c0e703e947268e08177015a19ac32f82c10712471e27f834ea38335742ff81ed0d4247048e2cfbb220d35768d98d55229e3574872cd5520ab0b3c05690549abb05dc0f691b30d4202b42ac914f0ab601f402f8d031a5e35746688fbb09fe46548728cd90362356464d8d1d237a109407381eb03ea1c3438987910f161c8c3a181df02ea09e28e1d081237947061b491bca37f1a847ca8558a37b05dc0f6807d00b213fc64d8d5d01ce06e40ad9038a3770b3c86d51b982e606c48518cd1068e0e228dbc6a1236b022421f51b3891a05da8cec3392223179453450e9857e033a0f8c73f03e107b63508fbb03d93e7e23b8b13a3463fd2573c4010945107e04486a1087e) (ReplayFast.packedGroup 6 0x18d68098ca100fa1a841ac8825030205fc31a801101c6039c0c8827305060a1c1428d07153e44bc35a84ff1a652a7e6448c6f19f2014c58946358d422bf435186a50c8e18d46bf43a783de451468d42ff96e60e74539423982f2328403e805904d208fc0f79145202602e437d87930e7e1c6c16682ff074e08e46ad43a7859a05e40bb807d0d420d64412818102fe0044071819104e60a0c143828521e2321c6338cf32346014c06080a285ff0b348a28d230473121411c41ef82f23284134817700fa016435082ff06d202e437c86fb0dfa1e443c9878f0dc21d2438d87650e6e07bc1d38d5b1a0635547dd8d59213e10bc2d083a3083f3e2c6ab43a782ee0da4350835915fa341c1d390bf1a290e9e650807d02ee0d640c0800501be02b402c900b213e01841998ce1029e05346b041ef82f2328403e805905fe0da405c86f90f221b84134823f02ee02b435081ef1ab62a7c6818d1d1f763e646ac80bf074e3e2c6ab803722ce01921d3c08701721bec3c987650b42460c20781e5002a09fc21482830882401431284c283df328403e805905fe0da405c86fd0f1e1c4420f8d1503de0e9a20fc179194201f402c82ff06d202e437c87910e9209a411f8177083e2fc40438bed0b42335c670c6a10c1a181c69c8afc99af09a403e805901721be43c886e11fea347c7c580651ae2100c6c14bf185fe05dc694919722f5107e35186a51a46191c6bf8bed0b42181c20f4bed810e02e437c87910e922ce48c1833303ca2dcc13f8bdf85060b6a589c0d501452bee13f828320090e9e35a8d1085ff328411f807d091e0e9c8be82ff15f6340c0f58ffa95f701f402c80b90df61e4c39f871b091e09a40bb86a106b220940c0817f002206441398283050e0a1457d874d80b202e437e878f0e6e1be43c88749201646b41b7910c85ff05e4650807d00b208fc1d3917d01721bf43c787370df21e443a4848f04d205dc6868d5b03d6402c8d683330c322dcc17f43a7891e0e9c8ca8d1c874f1d34650848f04d20ab48ca90d119f60e9c1fe863300fa016405c86fb0f261d9424781770c3e186405f91ad098600548104afb98b241d4670474d84d205e46868d231ab60adc04382c9050209f40dd81e5050633aa134c23f04d20b741348179047e43cc69b4269847e05dc03e80591a5e06ec66b8d3d057602e437d86fd0f261e3c38d873f0eca1c44134874d228a442468b474d9a5e34f40dd8bed19f905e60bb86a10cd6197c0bc847108ee11cc6748ff51f3e46ec7dd84ff1ab234248d08353193e0d6419c8a6084d31a848364179847e2bec16e8493047e1a8c3528afb0c8e05dc03e80590d421d34134914519522f7c0dd80b90dfa1e3c38881790c4e1ad457f8d3306b234920bccafb04d24514654807d00b205dc249823f0d461a94323874d17be06ec05c86fb0f261d9439f871b0df21e4437081730d4205e2134cca115f60da43a68493047e1a8c352864702ee01f402c8b131aaa340c5ef862717e2021c2d0900523060a0c1344b1395f60da403e805901721be43c887490e9a124c11f86a30d4a191c0bb86a11626189c57f8d3986d60b8a589cb13010e2bec1b4807d00b202e437c87910dc21d347fa8d151a3e01942028d829a3f01f402c80b90df61e4c3b2871b02ee00bc0048005000e00c4214817d19d631bc2208191050602aa589cafb06d201f402c80b90dfa1e3c38886fb0f261d9439f871b0d4205dc7dd8b1303de45e48cb84ff232244ba5efc6a11aaa34743138fbb17bd33ae03e805901721bf43c7873702ee401c11d833316e52c4e03e805901721bec3c987650e7e1c6c37c87910dc2124c11f86a30d4a2bec323817702e61a8469986b502f33fd4694915702f22c4c57f849d08511d36249823f0d461a9457d864702ee01f402c8d2f1a7a1d340dd82bb010e0b1405c8cfd0dfa1e3c3888bed97da13fc69c4afb95f6123c8dd4afb95f6336624791a295f72bec650c1bb03722d4427f8c9a95f7335c247817700fa01643508afb1a063eec8ca82ab1ab2347405c81eb0df646b43c986230c321c6c3b280c5017e18948028283050e0a146308ceb009e029c0518441032210b4137817e95f717fc0bb86a119b20d6457e85af15f615fc6504cd999ae0ab42479195074e16bc1fe840107f60ea468f4cd78bfe08fc0bb807d0d4234bc0dd8fbb091e465469a91a31a2e451c67e919b03d62bf48d685e715f6328634285a697e3189c20f4bed8d6a34ea1d3c07d00b202e437e878f0e6e1bec3c9871b0df21e443a486e102ee33ec68e83a700ca168400280070c32060411d862506ce0b8a5efcd590bca2fc2589c17700fa01645ef474d8d42451c69e8afd0c6b180c57f441f8d422fc43068bec847f05dc05686a1047e0afc31a84710e9a08e46aa847b083e036c067860f1111107e20f8d728e9b11c423b8473162518d611f82bf015a336431a823f057e45140bb807d02e602b402c86a121020e141c4838b06660d1c65082391aaa335c15a80b90dfa1e3c388874d01b633bc0678083111206a42f287c119aa06546314cd7815a348c6648c9301b6055c07380cf225a020c0ca8c5a994301f402c913d22de0ad405c86fd0f1e1c44240874d80b2335c3a68ca0a10318d411f82bf228a05dc03e80ad00b2460411c908101721bf43c78711223244548669184a233)) (q (ReplayFast.packedGroup 6 0x2dc65a424182d204f416e824108e246ec09e4241827a090487e86a1010a02b40c780df004e41040c89009027a01641c2838905020e2c19990f519d201fc05c86f90dfa1e443c787230e22077409c8c8c848305a409e80b7196232ec656824108f64392120c0b71976020409e80ad00b202e482e86fd19d632bc3c782cf0e6e1e241c44169827a02dc056866b0cbe0b041c48ff1069d04f63508169223602dc0b49105196e1a8404280ad031e03ac6418153027a44040c580810482340c8a28d1d03de17946aa82ff20d207048c38d5e85ff11c48d14241816e05a4882824103663342120c169016e441465b86a1010a02b40c780eb1906054c44286e10f221c3406f8059027505a63508fbb02d108fe24591a282d302dc0c5823f048245146759009193608fc120914519d61a8404280ad031e03ac80480b7031616c402c81691fea327c6428d210066054c03f903d0c1e02e20b4c23f0482451467586a1010a02b40c780eb027a402405b818b0a3e16c402c805f0d46020438a82ff017211ec2128c8902a60e7466e8169071a243a17fc0b70316451438a80590df21e4437082ff0bca2fb463d42ff8df21e44370805917da3222120c23f027a0da457d900905fe04f411f836915f61a8404280ad031e03ac804843d047e0da409e8afb201219ac32f8353161e090423d8d5484831c1c04086a1010a02b40c780eb01be402402c80b90df21bf43c8878f0dc21c4466b8b390482458c6488a7318f10906040805901721bf43c787370df21e443a486ed050602dc0c582df200e18045b991830482108c00381e7067202546478297189d2ce602c8c9518fa319c67e4b0f8d420214056818f01d6037c8048ce11a192bee05b8cc319d632c465d8cad010211ec57d81bf02ee13fc6454afb810e02dc0c5805901721bf43c78737161e322c19c8b39047618040f28afa961f02dc587474d871a077238acc87194d147e69a8d170bca34f211fc48f2346123c09e851f201208fc17fc1bf036a323211fc13d091e147c0429009015a1a840c780eb21b60b2406f919b00b208fc67d8c9118f2342403f815302761c4c3c586ff05fe02e211fc48f0d4202b409e851f010a063c014823f2132186211fc48f0d4202b409e851f010a40240c780eb21b60b2406f919b00b2168411f909f00fe07ac39d91ad0f0a1c5417f8c9f0dbf0ce40a042ff8cd6197c1a9813d016e062c351842505fd08fe63d823f1925147e8cd80b7197632b428f84ff191632fc0df919e8a3f02dc8ca8caf03d60204658817719821b7c3a6443f8a3e195221ecd09193e321411fc33902a640aa0f7d17d2026345a09ec0b703161a84630813d1aaa07bc2f2911a83df04f411f82bd1a3904f663080ad0d421a940f7813d228a0afc20f8ca319d6124c044843d087e443c874413d8d423eec630836903de02dc0c580ad00b21a846798085201241040c7841f032200a406f80eb057a343468f85e51a12327c64281eb067200cc0a98d75027a1c3438987910f161c1439c810b048613942d08d651a4b102c1fd4d1fa012348464981bf19c1343602c8ca71a5234540df83392032335a670c6a1010a02b40c780eb01be402405b818b00b2020423d85e519f631ec6708c9299f31bfc05c4cf3815a33ac04382bd04fa33be17880ce883f1a8420f4ceb816e2d2a0f7c25703dd33a664990371991328e05b818b015a32f46618cef21d507be05b8ca319d205dc06680c718c202b4350836903de120465e4ce9819a031c05b818b015a1a842418fe7091232f46b9818f0bca009c1408d229947095c05b848d02ee31841b480cd018e02b43508ca303df40240c7802701be03ac1408fbb03dd338619c815320c107be23880b7031601640f7807f01721bf43c7871119ae17946848c9f18ce321266bc059194e32246338d1483df11c406680c700b2017c0f78cfb1926020419c80b920fe4322651c471019a031c05b818b00b21a846618fbb21d632ec149915304fa02046558c51050602e401a8445215a025264dc1bf194e327c643c5e51925319e19c90c698c3123c8a74bf1856e33ea20fc0852082063c075841f019d2fb60198a7382a6018220fc0d3035909a624290a0847f02dc05686a1196e34740bcc08502f107be05b80ad0d4232ec6908179a12a063a0bbc1bf038632948048cc0816f08fc05b82dd03de02dc23891ba816f07bc11f81770d421a8c13480b7074e05e41ac8afd0c1e0e7466e82cd871a2b0a0bcc1ef016e1a848e240b782f202dc16690f0816f05e413481ef016a02dc02c805f14e645846818d5f19a213fc64d8ca301ce07d438687130f221e2c370873900c2427c01b85a1083d2c4e31a8a9f89fe0d4a539c177047e1b4e35182ff0cd6197c1a5417984d207bc238817902ee1a84335865f1ab6468c1ac8d0d1f7635cc23c91af0da60ce41a98a608c6b2dcc539426983de08fc0bb86a10cd6197c351826922e60e9c6aa847b20e2021c1628635073a45b47dd84ff06a635643b2c38d14e518d63509170874f424c69e426983de08e468e90d108f24684693423988e246520f7c23f03de0b740f7823f20a907be1348179047e05dc03e80590d4232840f79145202602e437d87930e361cfc3b28239074e18d46ad8d551f76356485885e5085e10b40098015088205f413a819105060a1c63080d50151) (q (ReplayFast.packedGroup 6 0x8fc16490dd0d4a021c164827d050207dc1528283233606ec03e80ad0472207c24880cf01a223fc618481f8d460e748cd81bb00fa207c47f80d1091e033a47fc0ad1856309c02e838d200d207e05686a10d4630c46658d3b01a2148c06784850ae634dc2b08b3506d62bda11fcff7047d17fe663906318b108fe0b4823f0bfd1f5e23a80b88bff34841ac8d0900ba02b461e8d350bfe466c0dd86a10d460e7466a838d059a034402287130a7e12442ac855b0aea106c03b814f03c61c9c3c78737213e1a1435b47138d422b0c3518d770a8615c456242cd9a4234d4352918a847f08fc2428169233606ec03e80ad0d421a8c1ce82cd185633ec67e8cc701b20d641c6881f15962b0c21184250a462afc05c8d110df215643c8855b09621c8c0f081e3032606540a78c7918b2013403b42cd8d4605a41ce823f090a466c0dd807d0d42017405b8559059a0d640f588ff0e26243c3eb895ba32213fc646490f80ba12141c68acb0846109455f84b722921862481d19109fe308247fc169047e017405b919b0d460e7416683590e261e243ebc66b0cbe109456584ff06a63ee23c4d19109fe3252166c6a1090a15642ad86a3073a466c68b8cc9071a1c4c1668acb084a4662389c66b0cbe2c4a166c1bb00fa19ac32f817503c21ca43c586ff0172109454f8a7a84e701740dd807d0d4a0a840d4871306b207ac69682cd0f12314c14389bb04e6109483247898f120d6416681a90d4a0e348258acb12ce0a1c84b8423084a31340248abf232211b462781651f0d1e260568c2720c63072389c1bb00fa1a8468b8c5b199206541c686b383c225cc4b78729084a445a05bc169016e1b4a166c6a1158626dc1c6828718a50a4e05686a1185a30c46138f9106b20b3211fc29319f60d640b48cfd0d421a8c1ce8cc7071a2b0c291823f1a210da629186d2852705a4149919b0d421a8c1ce8369047e034402e81bb00fa1acc1ac81eb0f121bec3c9871b0e7e09cc14190a90e2606440bf817b01ce43ea3c4c78922ca35f23c4c47301711c4e02280d101061a9485480a7214e103423346b38d4615cc3508d171992349c691838d0a46158459a43698d4605a41ce86a10d4a11ac0d4823f0d4a0a8435086a30ae60da41ac87130a4625ac5708af7158626dc04781d918a50da635185731a2e316c6648d271a4611141c6856116490a4e056829318590d560c8817a85270d6435086a30e1608fe24891a882d305a406180c9017a032c0d7823f196e32ec656808100ba0adc8bb8b4b19860a4c8a9827d08f632ac6288283007605dc0568c230882111c2228cb9197a105c17984c2847f1acc6a3878906d219ac32f835506a608fc14991530352098403e80ad0d4230ac6108c4b184e30a460e805d067211ec01d819512ca42bc2118960847f19ac32f835506a608fc3c4d17702d11c4e6368cdb1afa065422289688e171a8c2b980ad0d423e446238c41184e158457b46b3815a04f22d8c6a114ce2a740ba8962847f098411f43558cbe05a433586a3039a0d2c1cd80b70c690d1e1ac9110847f02b4616835906a905a665a80ad027a01f41a38169010e0af413e828322a60a4c0dd85a304c202b411f8c3c8b47036c24080ce847f02b4625847b1856017411f435786ae469221fc0db0906033a21ec0ad18960e9635a8c46868f05a424782bd074a187a11fc0ad185631046148c1d056e00ec2228177a29602520b4c16902ee32845a54177847e32dc8c98176847f464c5a84169815a08fc6308b4b068e04f4335865f06a605a41ac843d1a12327c6bc805d03d6039c19c8a690c1a4384121443d86b219ac32f835302d21a8421e843f15fa1c542f283391a2910fe21e843f1a2a324468781f100b6039c3c9870f02760564663443f8672326221ec3590d42298453484250e2a17948c88d14883f256c1b7896686ab02b46158c21233a312a1a3cc61169608fc0b480ad185a347467d8c9300ba039c19c81410e261e2c39c825b19c6079c11d42ed86ae149435885a284d71acc1aa843e847f346c630823f1695090617580ce847f098405686a1186e30f462583590bca2bf427f8f9082d305a415982b11a0505a65f88d1c827b098461b40b78a463542056c0ad027a09040b482cb070a0e241c58333068e02dc11f90a304d6122420f423f816e05a411f813c816f04f40b480ad05960e14351839f05da04f40b480ad05960e241a38333070a0e2c8a2841f016e09ac2488d5485db04f40b480ad05960e241a39145048241ec8c38cea82d305a409e82ed05b90bfe3c5870a816f090405b818b21a6179486b42ed827a05a482a426b8d420214056818f01be41040c89009048209ac81b81c119b509ae64681b7194908fe11f87508483341c09e8241015a0b2c1c48347070a451435182ff073e1a841768085015a063c06f9041032204f47fc838906660e141c580b70316017c351841f21ea44c467481ad056a09c41358d5512022344134849101420bdc2b988ff120e438c48142ed827a02b41c280b7031633ac65782a904e209ac658848f0c3e0bb417b87d685ff04f412080ad05960e1435182ff073e1a8404280ad031e037c8208191027a3fe41658389068e0ccc1c2838b228a016420f90f519d20304238807f208e02e463a80332079090609e80ad0cd6197c12082a707120bfc804834e85ff) (ReplayFast.packedGroup 6 0x1e4438681f4859b1f5c23a85610df21e44391876903c60b6425342c580fe020c13c827703d20a0c4558eb084e709e436b8740847308e413c426b8ab2136429d4239a2521c7a0f7c2b700ba06ec1bd900b0e6e1e3c3a9418b9d9e0ce472041778eae1d9a09ec7910e3102de6a38d41016e04f40f6808102e619ac32f9009069a062c35183990c6a10940bb914504a207bc11c81ef1a5a333c0df805b071a41dc8034239810240246468c95058a0e341664177816e04f40f6825f02ed063e03d828b007602420bbc6a3073a402411c866b0cbe0d4c135808102e6062c8cd8635084a109c21182c5037e063c06480bd02ee331c19c901122e905de0df919b201208e40bb90ff05a20e3405c90070df20a0c3c8870721521c8c0c882e082ef09cc0bb838d212e401a0bbcc5d19ca345c144803b02ed063e804823923360b1404286a1031e037c07582ed198e331463a833903ce00fc11d8017223a1cea176c6a1010a063c0759041032206fc8cd900904720b441c680b9200e1be414187910e0e1c8c170c1dd02a231dc1428c7a85a308e467e8c7d19ca457c0f3902f02710b168048c8d192a323c0da838d200e0a0c1428707192509ae04081730316402404280ad0cd6197c3518c3718623084156805b037e0e74613826b071a1c1c162828306a6401c2128764859b45144288cd90e2909ae0409009015a30c46108c2700b606fc1c6826b183e03840a882cd0392311c23c9038859b02b48048c2100b642d4820426b815a30b461886a10d4a43fc0758c1d05423fac14389c5138607244d985e704d6311a09cc0e102a204e209ec0ad027a095461a4293810a072421f426984c207b60568c34827b02b409e80b704c207b211cc05b00ba32420f6c1730316402404280ad185630f46138c21056e06d419c81ed1896179461682bd0502009c7f581c9074907b6040805d015a0b0c1348c4108e602e437e878f0e6e07b412181e503d60a0461641ed858607b205bc0b7196907c601583ea816f350435181f1073a02dc8a282391a6a3354690838d06b22b2c38991871af2180c3068acd0b922b2211cc0b703e21a8c1ce8259228a02b46188293230e207a0f8c0b7015a0b4405b80ad059a08e405b914520f209540dd9145195202b43508c4b185a11ec2f2835915fa20ac7ff81f0847302dc15f82390922453211cc0b7015a08e4168c255186d0b3612a8c3c847302dc11c8255087908fe8328278847302dc8a2826904aa02b461683590e1502de05b8cb482d3012c7c340b79a8208e40b4919b037601f4335865f0d460e7411f80c3019202dc6848d351af2335402e838d19ee35dc0e68353193e27ec19c8a5906b2183c3018d2122fe0b8205bc23f0192030c3518169073a08e405b853f039a0b3413e8273199e0a0c335865f06a618d4292919b037601f4176838d13f6109419a85e3203a324419b82d0866b407468a42ed8cd6197c1a986350a4a33f469e915f05a23ee47be836b14ba0284301860d14d617242d842d18c6a14941ab89fa859b19ac32f83530d460e748cd82cd05a2331c6648cdd191a0ce41a342d18c6a06ec03e838d13f6109438a805b01721bfc3c5875505a217948c88cfa85a306ec68a8d2906720dea166c51f228e456a11fc6a302d20e7411c919b037601f405686a1047e30f46848d351af2335402e838d059a021c67b8d7705a20bb42ac857509621ca43c586ff0e9e02e4305906e85db11c435942d199aa01f43508c63035209cc0ca80cd12e61564307855b20890b3669a8cd5071a02b461e8d790d460e7435282d11a420b341ac808301a22b2c38980cf0c06120c3238acc847f1a8c0b4839d047208fc1d382ed066a0da466743578bc60d5c52c4369810e466c0dd807d015a1a84351838d06d2345461590bd091a15642ba84b10e521e2c37f80b900b613fc6484369871a021c0dd807d0d421a8c02e836908f602e437c87910e4617fc3598559096215d2359c05d010e033413e8283200d17fe23d80ad12050da602e838d010e06ec03e80ad0d421a8c62583690ab215d425887270f1e1c448d580e70dbd12c62ad80d1008a07840f18191029e0294258807686d3017404380cd1fce09f41419000866b14fc8cd86a1035209cc06685590ab60cd46638cdd22da256a19ac1bb00fa0e341b48c59032a1ecc19a4369837601f402e8335032a31bc23d91910d9e313a19ac6a10d650bb60b4823905da10f41b483351ab90da61b48cda866b034402285ff0da606ec03e805d233611ec05c86f90f221d2439186b5071a149419a841100ee053c0f1906f0ab618947c1433588f601740dd807d1afa189c19a45ff86d23612176c6a3073a06a41768cdd0d6a336a176c6a1071a17fc35a82ed18d917fe3508d8518de148c0ca896e874f466c67e83a71a7a1ad43c48d3a847b017411e4273810e1a94826827c847f1a8c0b4839d04720b4411f80b7103e09cc04180d1091a033a139c16904721a8c1ce823f0d4a0a840d488ff0bfe02dc3518169073a466c350890f090615642ad8272921f1a8c05b86a1091a46a247fc6a11a52332462d838d05db06544b7896705da25ca40fc0ad189630b461385e506b246c211fc66b0cbe147c8a38d3d15961ad47dc8a9f1a7508e611f82c9010e09f41418169233606ec03e881f1a1234d466a805d071a08e4803481f82d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1e09d87859f6a16c2320c481098118ee320863b0d591e0e183835c8eaf019c202838b210a1d5c370477d80560f9a3bdc30d06bd1266154807f04ea1cf43a08beb21823ff424c90848ef3157c0ef912b02751d9e36990488e77011420980768e633b3c0f580b90e761cc43b3477389ca042a3b3c1eb055209d43a090cb20b608ea3b2c56b04d50b860f582a905c11d8e16786208ec304ec8ae817c8eb707741c583808eaf07ac82b823b06660dfa3aac4fb1f611c3638690848ea73ea411b474fa18201923a5c48f1f111c4e20287128e93435408447118e223caa3a2c1cb20611cfe0dc80e702751cf6154908704e91cee03f838b068e0a0c0d390de8e730b3c1c247378752102c1f447338ed2128a398c28504be3aca397d0c100c11ca606a8461014d1c861d483e88a831504293471f8122448413a42e185c209d238dd08302751c661d783ad0ce51c560de86d28a8f018481485468e27189c23b84a48e230b3c1c3470d8dc241cc09d470b80760a2c3804709877e112e24e844a82831ce47da814086a31a4c1a540b99d9e02e419987091e2239a477482b306b207ac13c8741219608ea1a4c3490cca0d42384ceeb1d9e0aac05c833303d6160439a8beb04f23c541ac8e6c80cf0164033434785520d1a380c07b21151bfe02e91828dfb3e9c28146fb87623eca11cc2b304711be623a8700885f020421746ef80f6450209cc1b3027107d60d981f48dcb06cc867452180f6148236fc2b11ad9019602c806480c30164030406380b2018a0bdc07d02f508ee02e823a812b01ec04a427580fe09d20bec07d02f9060603e8180812301ec048442b810210aa0bfc07d02fd090e02e82428283016c0a0413b80b604ea09fc05b027d10a60408428885b0204216409380f6024a04bc07b012d1b6e24f844a84f301fc13c427780fe09da36cc78f0ef11b5e3c787308dab1e3c38446d38f22449a2cfc7910b3d1b463c887628d9f1d5c3c346cd8eae1df2359c7570ee51abe3ab87608d3f1e143c646358f161e0a305c78b0ef517fe3c587288b4b1e4c2d245e78f261d6a2f1c7930e5d005e36d80168b631b6400b45a58da2005a2cfc6cd002d0cee02c833a8b030174377454781ce016c82c453d8d161a7a29dc0871f7d14e606c8f828873022421c40ab810602aa053c083014d0cbe33d832e8877022421d4281810e0a0213dc08704f509f6043827c84ff021c13f44f38cf213ca29bc6a10a6d14d635085388a4b1a8429d451f8d4214d2052c0830149028e04180a28153020c05444f78cee167a27ac67909ed13c633c84f0896319e427a432d8cf60cb2198c67b066110f60428f70831302140c44187810a061a0c6c08503191096350853c815b02b462543a7815a31121bdc0ad18790da60568c3086b702b46114357815a30da1aac2cf21cd02e605c8f14868f1cf413a42c5836207ac03e82ab00ba038c0ae81930066221437087910d9a1c643998017058a05f484f900b0b02133c1ad86890ca907be2fb86ac81730d5c05c81ef1e110cde0b181de83df0ab40f78e571b9e397c727807b050e07ac1bd41ef83760cdc02e83691b4237a47458031071a06540f7833ba286018219bc07d055a3b146cd8e851bc60d640ca8031050e0cda05cc0b91e110b1603e80e3032605ea05cc0b91dd5019e2b1840500cd07be0b18f008317118426140b986ae062c1628ecf1cda07ac02e814f00fe0ab40dd835904f21d0439f878f0f261cdc37d87250e963c9c747838d03c641bc0f7909f0172157c19d86090d6d0b161628e6d03d6017403f82ad03760d6413c87410e7e1d143c787930f0a1b9439b86fb0e961c841aa834701d205340e683a70172427c2d08425071a3a9c3eb8ea31f163a94750803708060192212c5a1019603240dd82ad05b60b8c30982830c4a31cc31081911eba151c0bf43a7839a03a402681bb055a30ec6dc87d7017236d42a3817f09f6064409686af09e10d56156807f03d60d6413c873f0f261bec3a0878f0e6e1b9436a81bb00ba038c11c81931b2a00cc05c909f002e019423885a107420ff41fd4347855a01fc0f5835904f21cfc3c9874b0df61d043c787370376017470d838d0172427c83784710b4218943048e2f0c4202fc06483a702990b1603f82ad1b36395c74281bb06b20e341a38e2301d2053405e81cd1dc610943c9871b0e7e09e4162801106a9109602c86fb0e4a02e42a281e302c63b821a3c15d03260d1c0ee43a781be006c1ac807f055a020c13c82390e7e06443c980a30e962f7a1abcf0903163b3c1ab8eea874b17ec14f4357855a01fc0f5835706d2373c727828706f709d439f87930e960d4a1b4c1eb055a37c47478287032a01fc1ac82790e8a1e1437a8239000a02421a9c2ad06a50d5e73681eb00fe017415681bb06b209e439f87450f261e1437d87250e420d5c11c817f01be038c1568e2b1d1e05941c681e1029a02e40e685411e510d5e068819121520a0c39f87930e960ab47478353871a0b6a11cc07f03760d6411c817a868f01fc39487250f161e4c3a1871b0b490cde891827684e71b247bc418b9e2a062c7348ec91dd238f403e81bb06b2039c02e82b703d60ce4139418b9d9e062c77543358bf6119a0c5ce6d03d601fc156835904f21d043c7873700ba0ab40c5900a85db039c170c05b20690b4607381b90dc2) (ReplayFast.packedGroup 6 0x1b0c35f884f115e0b64250862e889b020403d845d10d6126c2264c53989a218c60e887714b22244282808100f63174629805707da11642328e0498bb31344508863183a21dc52c88910fce141462e820f06621fea62ec08100f6377c75f805108b60fb2629c863183a21dc52c88910a0a3dcc458867500f6015c6298c5908b611546358e0b0d5a128435f88ae98b33dcc4588675010201ec6ba8e050d5a118435f8f53094222ba629c863183a21dc52c88910a0a020403d886b07ca126c1d58e051ea6314606a80a6989f014422d83ab07c931367b985d51161312e2ea88a0988f0c141904a599ee622c43608c1d10ee19d4040807d12c2220c3508a590d59311633784f698831d6c21a843307f529664318c1d10ee020403d8a5910d60ef42284c3d89a613ca61dc3b908a130de3288590986b134c2584c3186d60d82539c07b00fe29ca616c0a103590d36349834c985717dc2f8886b138a22ba614c5070d2d309e11583308adb1b242b64c238d8a1ab2610c07502e1307e182836f0681307626884f297e30f6c27b4bed8d26051c1a645ed8c0617b25efcb3909b2220a5b9c3b909e12d4634981470a052d2e2a1852a957f01f404084cb09a62afa59cc07d01022582592c6c705fa0e7a589c2c7070907be33b81ee961f1b1c3564afd8c92164257dc5870b0a00b257bc4d30a3d2b8626c85369597195c3564abf8a5a220a54fc127065d29ee08d84f294e70b641474a6b820e067a534c6790d592986183836294bb07dc13d4a598bee27ee45689bb11412716040807b12e526ee040807f12c926ce177839892e7127c227496980fa01ec0ec819c92cf020403f85f1114222b44b2c57b0bdd258e09384f292c31334296495b858e440a487c08108f61b4a481c051014923fe6c090b923691cf639e8e76915706640484885808a02922aac55510a3136428f482b838a03c40c3481f8bf611b23ebc0c1017e187a24cc0910932077a3b2c0f5030d1d6e26c854b0a3d1d060b8814c8e7b061c81f80f70a3d191614281e90e790b4605081a8817302e43eb82d11d1d16e62db85b90ce5167e2c686728b030b04180433b876a08fe1d9867283d701fc1598359047d06be24083fa82f7134427840b981723baa09ec313065502e676780b90fae05ec736813d036206bc16081eb1bb600c403086e120ae45ac2c041eb827a034c04181bd03620b043b28ea7091a133a09ec13d03d508e623a86d283d70d941698df11d1e0e3c19d413d856208e437081eb218a09d414186e70bfe415c2c083331d1e167c09e8e2a8b3f034c02680a303221d6a267c1cb019d08e6846825d1d6505ee73687d71d9e02e40bd80d304723c5213cd13f012508e632282b103d60d6411c8278892b07340a6417b8c8a02e476787d7056207ac03f805d02f608e413c83591bf200c403086e10dc61b9c369907d0bfe11c474b81950126077c220855b092a3cfc32184c484730ac403f805d0e822fac86090cb1ffa018484288b308e200dc01883fd0b423e24700417b81723b3c3eb817b1e2904f615881eb00fe017407180330326018437086e7027a167c2ff817d03be133c11c417b856207ac03f805d06b205ec13c81910e822fac88f90c121963ff48468061210a22cc238803707fa16847c48ebc8faf02e41308da68f2741cc8244765836206e471b4645837606c474b463f8c8a18fc3564763806201822a0c2b5203d08e602c85410da505ee0bd86e100c20014003823882f70d64159813d218a05ec008827882f70d640dd817a887f0b040e7843e8eaf073c1764743825a04d4076832a8e3f13447f140b981723c221aac1cb06a91c462d083fa8c13077c0498499a0fa1c9205cc0b91dd50cee01881950675125e248876285db0b3c7d142e18daa1bc205cce6d05c2053c76781eb055602e4143827522b21bd403f805d1d1e06c40ca879322261c7c04b803d1b4e3c7c0b48f25092e1cf2170ce6d1d9e07ac15580b9050e09d48ac86f50e8617fc03f805d1d1e06c40ca879303be444c38f8097007a156c2388441092a3c7c6d38f2501b2105c26040b9817239b2162d08503e6128a05ccdf11d1e3b3c05c82ed06f6369c16282d182c63c9a162c1b1058a0b441558e410396126405f82e08933072c6a2804d03d601fc155805d09323c9430480a3014e06442308f1f006e018437086e70da617fc23881df0ab618ec20784c68c1307ac03f82ab00ba0a0c13a83470e7a1b7c3a08beb0716432c7fe85810c120ccc3884499809a126414180a303223c9c39dc4050ac64214398d0c303bd0b460d882ab05a202fc05e82e181aa3c943ab8f2685a33c9c07382c5009a06c41708283014e0b440309085006e101478f84611e490b161628e2a85db020c74781b11d9e0aac05c80d1008a0bb40a780770e621cec03f805d1c82072c074814d0666160480b911308e2033c1678f2b08ee1044792473b82b23c9a176c7310e763b3c74782ed0506011406880a705561f5c0d880e7017204dc84e807f00ba3c9c3bc8f292072073c6a280d1010611c406782cf1e5611dc79284630ec91f5e7478ecf0322064c86f82831c560bb439dc0d10e76059472042ed83620aac0f582ed04e91c7e018871e8f23066401c87908f6711240494793832a1e46143871e8f1f0f941f485f708d51e36370878ba0e61cfa3c4c56303bd)) (q (ReplayFast.packedGroup 6 0x222430181d91d3d0d0640e88a10d82331c1a0881491371ec4406819b0f623294361889a994b1ec40cd88a11135328e2fa82a091370ddc40e480d86ee0dac40648598b0619ca42ac7ad10971a0c34c484184de17aa412c30d1931208e0ba88888fcb02243f0875b0fc91fde2bd85928feb088c15147bd994a39aa3dbc7bd0fe90d0604287ad101a205c0ba81d91c99066e0618cc710661ec4062819b06821f041c48cc7102a0ddc04187b70f7b32ac70c81971bb11ede04180850fe90d06061819b10661ec40628083010a0d041bf87b70f5a20340ba836b0fe91ede1bb81370fde1a0c18687b68683066c60e88330f620d0436485710a7e32c43de47f5995a39323dec7ad102605d47e7473d861a05d487b43418186066c60e88330f62031c0628089010a1fdc1a086a3071209ac39e87c50f7a141c1bb85431e911cf636380c7018a187c04281750fea21e439e889b06ee208a39ec3770e791fde3d68cbf02ea1fd21a0c13706811fd604180850fea38521a0c825061a1a0c1a047ef861a1fba3face53033237420cdc0c3018a0e240cd47ef82ea0d7a3d5c4c708d5066e3fb88330042030c0a680f90f620e6c0cd81210fde1fd466187aa8feb0c3465183230fe91fbe32c87ee8337331c42580f910661ec442087ad102620340ba84cd033614a40ec853f0ae2205a420c137061a1a0c42087b78f6e0d9c1a04841994621042668cb9197a13a2425c833102a21543e047f7998e20cc3fb884b102a22043e086c910ab328c422484b90661ec406380c51992212c3e286c90d8a1edc30f87cb06ce3c7430187c89097031c0628085194605d442586c70d92226c30f837710462252425c0c7018a021442586c50c3e21641bb8e790c062152664c0c7018a02143d6881702ea1b24362880d0c3e206c1b588191047180c73c47f78042030c0a680f9198e20cc3d887f70242208c4098815099a141c27448758a8614a2411c55b198e020c042882310ea0ddc3e08e751d3606546fe4cc781120214662c4d90a49208e1bb873d02ea1ef428388228e7b156c04480b7018e030c0428e751c9a157c135873c8fef156c04480b70042030c41987b1018e0064042813309a2149466287ef0fee1eac0ba826b06ee150c39e4cc581f219643d84521a27e1482661c30d064521d643a8507110121e643c85071129330633d86ac997f204c2838816997b2104283884a997315c429f8cb186ee3f62411c087010a39c477783591e311ec641187b11067020c04281a8905f020c04281aa904b0d941cd4823904632c406380c50186022404286a30d8e1b24419826b0c3e209c29a8825105e150c3018f349963030c0628389196132de169862c996b124c3174cb18736208a657c68b1f8932b670981991b9932ae0c981951b8132a60cb8ddc994f150c41248239046202406180c506fe328e0418ca306de32966f781951d19328e042836f1cd5328602880a6993f051c26884f10a0612346494c9b8c1a3fba64cc26f06b9325635386a3040b080c1028672875b0eb426883eb0b820f92649c3a91a49324657091b4991f020423c86d2991b079c1094c8b823a0cc2644c15b027d321e6428f590ac23a92642c55d0ac63a9a641c0d3052a029a63ec1c7030d31ee024807698f3181c5ca4c778782165a63ac3ef0059258e268896298df15ec2ca4c6d85b20e3a366c51b0d9a1baa322c5e50c8931ae01884450125319e029813098c31794215472f8e5e1bc262ed13f01211dce020877298b3021c16380ce98a7100c626c4e50a31310620184e51882018a625c2c1070d3106877810a987703d47f44bdf80b640e255fc1e9051244da4fdc5890d2219ca4b3c2a903d20a1413a47fb890e1fea458c1c7058e0dfa457c0d3014d22b613786031df922461608388910715e42c9487785de0e7a435c1190659218e111832a909f1b0c356413581d6061a097c135003604ba1f6c6030d710a4614883ed110601f4040807b12c221dc55f8fe309e230ec43547c789a613c21f6c6a1010201fc45683ed0bda22ba1f6cf73116219d435f89670d590a6606a84c485233dcc45883ed0d82224414888770532218c2828b3911061afc45784a117be1b0c427807b0ad215940ec853f0f8e14dc28f81a31c1611fc3fdc3b107f50a46148817a8fcf15d42b8839f087e0e6a1f6cf73114222c2148c3ed052221dc1ed89fa85230fb414887e70bf60ee414c80f910c631043fd889098833dcc45886750d822ce44418c2b8d421ab2148c863053203e41dc83ed052221dc3fd889109d61334620888294b31afc35648a18d163f0a3fdc50509d90a4602a807907b60f34450845d0ff6045c016831500f601fc14882090655117603d807f089b083c14843ed90d60ee4040807b08a10a6660e8a591122113414c845d185617ec1f1c3e3003e0fb222ec29910c6307443b8a59112214147b988b10cea01ec22e8c4f18d61ab435f88af0942382c22a84be88bb0a644318c1d10ee296444885051ee622c433a80811aea3164356886b0d7e126c25f8f528533218c60e88771ee622c414c83c118950a664318c1d10ee2964448844d0a0a3dcc4588675010201ec03f8d6b1e9e380c77f82990d5a1afc45784a11ea2115c25f444d90c6307443b8a59112214147b988b10cea020403d87e7189a22841e08c531ad63d3c701844d0d5a) (q (ReplayFast.packedGroup 6 0x34ca68ac0d31a75335601c8d1491471b1c66a487180fa1a84040908e8ff31a840c68029207e032c8da81c7016d03de0e480f68fd31b0445045fd82323f5a22ec04f046d113e3fc844f0fd211742208871114617f26bbc01d003e09ec066843a91471fe42278d770fd121c643887e980f601fc45a87e90be211344514d7d80fa01fc5304d7989220b240674d77810201fc2e482911aeb15fc2f745fd8bfa020403f85ef0afe170c14848718bf217d4436c9bb11491fa645a85f50fd1113e3fc87fd01021174354807b138a113c44984930ae914b603e80810996134c296887e88bb020403f845d0be217dc434c86d0bda21c222ec45d10d217cc45287fd1145117622e8d770bf635d26bbc9bb0fd135d64dd886c8ffb020403f85ec8ff335d43ff85f10ffa26ec3fc4d758ffa35d414889bb0b861fe26bac7fd01021e5a086c4e5021935ce074801b005230741f44d71a04e01826b6c2c90c3935ae0e785589acb014c0994d61878631ba693c10711c2142c47748c19186230428588cc9953349c6548e529abf181c3018b8a98bb1a4c8e34bb197aa0f0c5d8452f8062317207bc0f70a5d0bb606882ec9abb40b409f488581a222126adc04701d205940964d5989a614da6a8c1c90269351e2c5802c9a7b19fc34b4c378746110c214453b8b5e30da0fec1fd0a75317662e806099d708141404cdb8912336a30dc6c519d5186630c80cd0c3534ee14a805101451066025841900ed34e634086988cab0c1432a4d178332345a36bc6f10dae085269bc68f0bc134d607c8c1c9a6714c40c44d2f83662f7a696c4cd09cd349e0cc81931ba134960d98d2381c204ea68fc4551f0a347661e83e49a2f0a2c048473183661cc268ac1990125344636a871c85c300e41704d0f8cda12c2372c3390dc91cc60ab873100c1025614580949a1b429425347038e061b3c2a44d0984de3da22d3c6070b4d341e303836f1fdd340e0ec856899fb0aac3698bdf0dc200140304cfba1b20da267bc20f064d22ce15888b2993f1a4c64f4cf385164012675c5f50d5933a6326832299cb170c1f44ce380fa42ba670c5c9098d1cbe397809285c306641704cdd8cfe1ada66dc5310ab133662fd80a108dd1bfe0f386fe85c3024c170810a99af17cc21d4cd585ee0e7a668c5f90d59333e8a882de99971a1430386b6999336ac0ac8d88998f05446c4415382a6055c0ae8e0e82a7385c0a98e34828305041214cc382ae3a5265fc36f1f9932f60708bde997317e41188c45988a0caa37fc2ab0dfd0ae60f382b904791d3e251874f0ed932c602280d100ed32b600f8025005632ae7b784b0994b3eac1fd4c37891e0fea456c0c1017e188a44dc3ab08712256157901e8a5f14bc7f441818a46060243cc4db076e19ca437c5311f79219621985548ec306e4073819302a21d8240ec81d0ce5215605085fb08d521160d481ad01d63fa240ec48b076e10ea40dc0990351206626888178d2619ca40ac68d1f85204e1e088118af61642407c6930a0520261df85908f371e6c32785e88fcb3554167861a8fc306a40d3804d014d1f7e2bc85908fb3023c22947d3986e0c8a3d6c317022e0cba3cdc5430a4d1e5e300857f0bd11e162fd80a1054118161b78390884f181c78e44219d863b3c2f28ed686230c4404643738106021c2fc823105450c46041808705de088c14e40fd84460cc2046c08d195e20e44258808811b023465787ed01fa22e4187c30d06ee3262136c6c30a79067624e8628827312843144105893e159207ec08d195e2072046c19b01121e6c1b9883310961eb440b87d3011a1d6c40a408d90261e5c0418079010e02140ba84cd12c214a40468811011e10846e48dc5033e0674136810501fa1e1409c408d88f205d43cb808300f2021c04287cb1036206413784271b9238c41b1808d03821944188830f0bd616943028ffc8fa70d0440a8175010e02144228e5a8f8301d40b747a986ee22b234dc3c30b210dd62f886ac86e7020c04281a910aa1e6c0cd8087010a1ea41b98813068220540ba84d106ea211473143758a2a14443ce880f1fc62044047819f01f205aa1b9c19b0f361a0c2ad8089010601e404380850d361a5c28887c1061a09bc64c8e5b1c763794775837506e6065481d847308f2159a3e0c1910106021443c8865068213443e08fe310de372a3d4c5070d391e6e3e9879b10661f643d447db9c2e38440ca8dbe8fb31a0c3ef8c2921f205d43f2479b8fa6066c44a83410fc2022404180850f3620cc3d481751b9639b471984d109e239c428b815b0fb236347f184170fb6111473748958106021444a87a9023606aa44ac3410e7a1f82445c10306451f2e2f987ca91130c14191488181fe0c8a437c08f10dd211613788189047083c86a47cb8112020c25b846a8f9303140618089071202da3e0c8230f911ec626684e8868302240428340884b1334284810309d10dfe10490d48683134c292419b8682031406188330336226c1c48caf0f9a020c04287bc8683226c0cd88330f62030c062837f06821f043e6830d06be05d4212888e8f8b05d473544258112021426c84250a7e3f323e0c0c7018a030c45086c10d7e331c2ac861f110221143e087c50f961f242a186031e9921160ba88449103022404380851cba39cc73a8e771c9a39e42af85e51129211642288811116) (ReplayFast.packedGroup 6 0x6147d5514b830614da762cec51b012a0e5408a830a0e2a227c0cf81225e452a882c691225619ca53fd10514fd452e089832c94b70dac52d514981c234ba8a3c3a9225d450e3a08166a28302fc05e8384a27f282c1378a54a27b1a4c70b5137822600b2898c9cd0a0e272a897c315062e00b2837c3d120dd44ae18c912a8e530144394512d93aa27c428289e6a2570c6c016512989061302893d127123214545b251278a1e141c48d51238d6e1af43428b1106d62d3a67ec05d19f941be09391228e77058c39d4a7f959e0ddc53f50399e2e158c7464aab955640e48378bc6a24b0dac35d51238f5a0cbc18a802ca2432c543068b10a23b049c198511b8d26137418d8672a2333dbc016811509e5445e0a38348a22b04641984a1994322a6250bca1716422ccc2828b44942f285c2858507163544463428ab6a21f3c64785838d1d2544366d18e2902ba3a32884cac106ee29c2882c36f06d629b2881c36b06b9440607680ef0ce543fe07581a8a1f70dac6ed50f5893643d287bc4e10a6d28a6514849b144143d61de85051ea143c612e832aa1df051c3e050eb8d823f0a874c6c5096e15d2872c46b11fe10c47d250e38d76438629f8570a1bb0ee40bd50db851614ba86cc0bf017a0e1a86bc245069d434e856832aa13f0f0c84f50d188c615ca867c9ff041e295a866c6c90ae9432623386a90ae9431e3608574a17f094c1a7509f87822d8225cc601213d12ae25c84ab019d42f62bf85eaa17313cc7c38ab2a16b1a3c3398d478b12351a858c3cd096142be359872aa15b0864114802ca1531a4c7ef50a789b616247d650a389b627ea850d1250945427e3fb862b050a41ea84ec3c307822d625eec5cb17b942662ed8be0a12f14fc35d460583b6181284ac49f0ad12ee628481031b092d8e5dc86030272177c5b1509382060c9a847c5df16310e4e16c8392a117180c83d50878be62962840c20f06430c843288592a0ff12842b2507b8af617aa83ccfc711d541de2819075891a1562838c1a703520134098506f8a262dba836c1db11ad34b66968bb2a0cb127c24d8b6ca0c701440d5506189363caa82ec6031c99416e16a8cf8a0b30b64301862aa0ab1aa41cf504d891210ea825d0450645412624f90128727076c1c9504782e6411607c81a69eeb13347ba5041879e13da555caab207140f6283850b0a1e246a555c5090a1a2e0250ccaab0a0a2a2250bd03d16511de63bc8a23148a1414519477994321de42888a16943328642858a2ea07b144458c503b9522142c5415039928e249428289388f57020c04480bb018e1eaa81bc4c708cd40d62c3821b09ed40be24f84a114293a762bf86010bd53a6674c8f450ac63a7274cc55f0aba3a6274dce9b1e8615847a44e979d2e11b2816c46d01aa131a815c10b204a077a810c3ab087534f628b8d3ca03b108c3cd4f2b8a263caa774c4231dd1406630c8f30a027180c31450118c0e18a2805cf7317c51e5e20e8796a0133dcc5e35001850a18aa7ffcf7317e9192630185e90c921ae27fdc6070c553fde16c862a9feb0eac7cb4ff1809a028a7f3c5430d753f8e1078f829f7f2a8c7dccf0113d53ece348858b0ce53e9e4448aaa9f47013406980a29f3f0f6c0bd4f998af613445b94f83864a3e0c2ca4f9180aa0f9a7c3c0f911112dce5b985909f070ee407c84b09ee3015c02984b09ed30dbc1c74f5d87860f045af4f598a0a0f042734f4f80ae0fa2696c3bd0a0a34b2259c4b319b112ee25d856e9e7f177450f4f359ee62622795c1db0ad13ca6348834e8d131a2434c4f27809e02aa78fc20f0fed3c061078c469ddf05cc29b48598d1e2162774c57f0c1a17a2771c08f03413b8604784508d3715ec34d4ec981aa02921dbc3b70b193b1623f848b0c8d3afe23f843a9d7b041c759c65309d53ac61d8848708753a9e113829e9ba737346ea86b51ba53a9636485709d4307640ea893e9d2f46d423f846e9d2b075c2b44911922225c2745c2090b2d3a1633c8c2a9cf30f6c2784e73804e00a414080cd236938ce06480cb1c6539c616381c7070939a607c86589cc705cc5304e5f8052007c0984be58c1a2f9272ec6750d821ab272bc4db0059393e17982a49c9b1a1c1b786b89bb31b146ec4e419ee6268271ecf73162938ee08386589c6f122c1648e33850200ac8da4e31838a03c40c44e2f8916187a715c3650d71388e26684ea9b130bbc6c44e1b97ae181c5e84e198c0618345c64c018c0618346004bd38c0618345e94e1789ba19ca709cc070a862fca708c1071111383e2a18fcc94b319d452c4e0b8d8a15ca43ac4cd10e938160e381a8909f19d44274e0386d62c32700cd5f17210f7e1ef8def846613da6efc651064537764d1810717b5376e3038fee9bb312dc2b94dd184120c9a6e2c107064537060818107118936e608383269b4f14142838b889b4314142838b929b373dcc52a4d95878231ba6c4c227054924460eb891085e30bc41524d8589d2194e32983229b070b2430f47798a0a141c5114741839a1d020f5c1b70ef106ee0dd81ea868f01fc1a3410d808204322d3c6850b4d225603d88949aff0efc3ef479185521e42176c08305d9025601d80948f37180c3cd4181837a060240cc6791031323601a8c8c915700e4455442f88f610ba377c0310ddd30de2398c3699b7072466d4d3b8392)))) (q (q (ReplayFast.packedGroup 6 0xa8c88382a489bf00a426f91d58a4a475428f51fb823630b280bc4330a9a147a6f7c5f907c237ba6a2c2a31a4f034c0524c5f8b0e087c5f8430b84460a7a07dc30b01f60c8a61cc6a70ae926264a3849f125901be51983c3145500fe037803f09ca26240818f730cea19dc50bc94b1022253a4c4c6770cea19ec4c491fb149617343ef8a50931319ec285850f142e2382471cf731465159e2b386b50c512326107888280df00fc464806f0cea19e4471406f80de00fc07c815f02c206b46588c2491c73dcc49c48c98cf2177433a85cd0cee3dcc5e78bdb17aa23062bc85a680df00fc460806f1191230601f86790cf619d446089891872238a4c4c03f1182041c464cf731311230633c8675119a23042e68d39119130e66938a178cf619d447785cd047b34e4474406f8cea19ec28781030202256201fcc39242201ac8fe86752422285c61c806f243219dc2f0825f04b20984673803f0b42350c1ff8d4919fe34ac1fc8539098601740f382ab2412110411e8735202e41f404a8c5f08ae35143ad80810746005c07080e3192e403465952199a8630e4908865d0cea19e42728b6f04b242a44258a809acf100c2028d66a42f079c90ac2ab047935c683e8cd4987330cc50b92111872053c90a86770cea350c2f085a123fa16bc2da80571aa633fc6738d710571485661992110cea19e427284031ee62dba909c0510e6d30e633b8679005e00cc02087371871484603a80f902e1483e2308902a41b0934131520b8dce182c902cf730a35285e50b86a7240a15c2904c6a7240f154c2b8520581f2307e27f816a942f03e42ee816b0cf219d40a38a19026e19ec3bc8687164a307c50b52039332041c5e34da7979e369c5fe52018a1648025b3cb791b4e2d9a900c511177d47fe0258720a3fb19dc33c8720a3f719d433d88ef0a1a288a49acbc10a2a24d28fcc8ef041e252a4c4c6750cf219ec519893901fe26224a0c5070a1e25028fbc989020625628fac5070a1e25128f9c94d020629428f8c68706ee1ae28bec2d3234144f62928d510a3d1df600e877ca05701340554e77a27a00b2184c309064507862b081e09c9701641548cf88e170e34156870a9b9703840d9902a96a301148be4ac9809e31422bec4d116a10eee60e805509e1085630185ea802b2b247258dca80130a2c00a80090e6a41f42f18095042a15f41dd85909c3b03ac07785369c2b06c40db81b51ced2b260cc8dca94f32b241bb8a7895a709bc568842315a50b2616482809baf09841cf4dc39b8638540ca8e1c9b97375c0c98dca9c97065c72546d780760a2c36b80949c8b00d40314cc99992058c0ab8e44a3df19e47c751ed804a0f9a8f5c031012147a6880812aa3cf039c0be51dd8d92479c36485750ae2120c33c86ad073e117c8ee51e784d20e7a8f2c20504f5478e24485311135478628e8188875f0ebc1f351df8bfe078a63ec19118f9477631f80db082a130a36cc6d90a31476e0188062a3b302f406584c2a04311fc81051d7811e236a8eac1c9030d474e03f807d1b9147468298724a39f00ac014831d0e311abe35786f69d37177c6584e999d323a6a8e6c0470261472e354829ea39332c413151c78bea0a7a8e2c14702dd470e0908330999f333c03241f180ae07c411b44a588e612928e0c057046d46fe897802d021e0cb221cc489087146f633886650a0546e68dc88d90a0e23528ddc9e713e2142446d51b98a2a143c4ef51b38a9205f48298780a33f467c1f651b19ede13c28cfc365233d46be115813ca00f11d480351a18af646842c9429988ae0a628d6c47908ea11f47ab51ab8746010c2d851a98b6a324a691c1c11a45469e07181b102f946962af81b7066d468e0788d3a988300cc6204e4789ca0f12661ce47198636b2330c66f0cc20d3a8d0d07b0412099414f519f85a60e628cec5f91a1e13da68bc0391a2d34960a88d24a337028440f43df8bf60f7a5f8c5f717e10bb60e782eca3331b042b851978d1a43aa38dc1550e350b360db82cc8fcf1b243f34d278202349a8cac40105eb00dc03142e785ea0b9c0675193808e01da8c8c05507c9463e266918d820213a28c5c2a505460b9c140461f8192032c30f5189810602242365187810a022429251858ff606bc233518382920e0a8c0c149069d44f6895913ca2ff051c5a88671069945f606880a69507414c37148f186d623c22aac51f0a4a15540e480ce94332a0c50c506f87c241ba702ce05162545ee02a8130a2ef0c6c7f4423f8d2608fa174c2a3054a0ba41404f81846a3e0284dc26f14c1361e0d681a9022645da663c54b15c1054e0a98d93198e361a1b4d09b06d10d86132817306c132b61e88caca2f319341af4e178d1e385a8bbc085005945d61b5835ea2e714fc57050f7830a43da40bc4d9102d44d63569135035145c61358534a2df0af413d47b3807a1eca8b6c1f704fd45ae0e280f10299459e1cd9165838e3fa27fcc1a9035a021481980eb1ff2015405b83ab0059458e7cb8585075613da8b0c13b001a1b4a8afc2f7054945761638280a27f44fc4d542758bca09d2819c02b004e1a847f49033019640ee8db80b6950740ec2888a82a2231aec7e69110a2b7068c0b842cf859e188a8abc48d07f5454e3438c1ea2a30dac1c8514d8626205a270c4e1030a45348a7d04d0a49453628f85370876) (ReplayFast.packedGroup 6 0x3eca529c4d11f8e147c0c44a4d80a63f42523c28723d5290602883ab08b60f9a51bc47f219528c60e38c58872b0e543564a278a623e920f5c15903d5287e1d4905e91d723ac6cd495785a632d2475cf3f11d6289c4ab8a3107fa4a3c5209067097e43d4508c5d507c5255e4758a47146e3cfc9478a41144e294c24f8a551422340c830907912ad26a62fa8a6891d7452c51885df143e4a3c6498a4114aa28445238a5309423cac7b588eb23f626a2523c5d5148e177c50f85c5149a15e494c8590a297175452385df143e0f0451b84e789ce193c2c84c938bb6294c4ab8a5514224a3c5208a371a06128479f4a378d1628dc35f8fc2946f294c9478a41192628dc2a18ccb25113cfe2ef8a1e9927177c9478a41143e14145188c9314a612848a5928899271f1c2e785c5250221946494a55a52628c452a9295143e4a3c5208f3f14a61c7c513849f07e64a1a949ca55251e2904283929294ab32bc52a529b8a86159279fd29b252a3cfa94dc5db14ab1a7452a43758cee0dd294cc3b9078205ec518529783ee0b2294ad28f14821444949ccaf14a94a461ec84b0a51f3dcc3f48a54a51b17ec5344529899a1ec48238528a51707548a8434984960d22944c5cb14994a1e8088a4ca29740445294cd18cee3342833c5cf0b8a291c6bf8a4ca07319e46114f0d8bf20bbc7534881860e22026facef31bea0a1c7864e3f9c7e30643068c1a9c7f180c3038c168b4b38fc6d1405d8bee10d41e7846c8013079c02e828b007601ec39a800920fa178c2d2818f01f6084a701c3510299327e2ab914a939f01fc83349cb8a961d6c701856e935b40e478c48d391a626b44e78f871349234e4698fd5137d234e4e588d30d1a327c87589cc993f076c8a889b49397273c4d280f91396172c64f49cb8d1a3f0c35f89d3232e27344e589e31b09273e2ed89cf13a632bc4df87e9139a278c09e8a5b07023c62942ce831c72055c6cb42cb84c60936165824ca50707547ed4b73865619947e149cf89a217544e785cb13a215e45b9528189a23074278927f80aa0ea41f349e3a4fe278c941855b0a0e44b42e6928113f14a0e2e592810bbe2742940c6070c52157466549e3a4fe272c2ef89e70b9a278c30390110aba337293fc55b07fa141428884a1225a172c80889e28d5f00f41e286af012549f61e084eca4f7183485e527985f60e7a93bc1b303bd49d60af8788a48f057c3b94c75901e052463a418d8912491a0c3c187031a072428f4c6188f63182939c01d004e04b2938c40f0c8149be23c855f0a9149b6201926ba34a430c215502582be1e248128772a4d3038c6205267848a42a2932c26f1d39395e0778e56a4c71544240856e9d0b17d4742526181d60622764c04d1d91497e02680a4a49f19ec897903b0ce53f7e347824b1fbe445c0a386710cd619743378503228212340e783f7019e4414160806b249e098a2a7c54f229509ce32b865f04e54976015827ea4b7127c3144be78be6308a5f2cbe517cd393e2fa82251c9d4966897832ea4af0f742585255827a014c7eb525386260474197525186262fb2927c053009205b2926c3132151492e111813ca49317ec1525247875646d2516c029003e04aa4c2d247130a03fc51652478202040c4aa494193fe27c424f89da926b250449a52458d920e6a6c9c5f50bf6130a664ccc91b250c96183820f213609bc22681970649490e3008628a1fb43f41c252418bf213da91fc6c7198148f61dc841d233548ee1dc820918dd48e61178129065d48de354846708da035405148fb88b63fd2478c8f106de0ddc47d470b83321c2a31cc2c30c720c028b0c45718a2007c75f4c6187463182893c03708020192873c41521971154261434592b60e5a0ffc1ff068a093230ec5af0c3942ce2ce826295570ea45554c8f836e323a810c0db204140f6373908484770ce411d50298a6e46d22d6c68f0b5a19ca19ec1b70679409e25184411f7a14742a450218586439a215c16300c509d615a8274848740a48424141874610aa007c1bf00b60ce4007901f2166432c0088242801f00340078140867b11d419e4e938eda1da484191609d0f06d415686d29c6b08ec81390849c0711548104aab881614ea28bcaab224e40f428b851112612b1e2b08e8694f30cac7eb805302591f6e2878515177d0c2e2fa82f30615005600a87da94ef380c5a44a6594ca29dc1bb8ac694cb0dbc1b58a6494cf29e41b7836b14cd364e7498d9302b638d253aca7506ee2b128ddcb3312ea041c50951b9a37246ea91ac14b101d48ce603850917b12ec65d88c0e894b110c25285e50ed63154215523180aa04ca252c443094947f620284a903e6018a479c05123f923c647888f2a45f0dac1b78a62a45b03648c94a5b86de296a915c1db22a148a60ec8fda9f5b13447d6482f824e20ba651c019004608dc9108ca29b8717dc91447f58106021c3fa4ca99952370a914c3db231136262fc8d88a443006401192289b0f0314061838924410d061a08083004a008400c8023025a361c098522985e608da8b8c6a1018e030c044808522e1489e04180870d520a8a651c083010e328a71fce8d02ae38fa912c5f70f560f548c45223832a077a910c083010e023417789b30d520a8290fc7fb035e11aa90ec02b00520c7290dc223222948662fa8a589a1f0f6c6878bf0a423)) (q (ReplayFast.packedGroup 6 0x28621ecc3d909e12b7e1e083bf15bd33ce884836f245e48ac52f4c0580f633ca11ac235152d27be4f78c0515520c3c5834f1b818a3cca348c3130d22092c1a7867b0292428c8564e6ba326098a714c22900aa0cc2645d017215a0cc25e5c315202e495c8974b2b8c06467c31548afa25e22ba587c67109ae2a7e26a90d287b30f641e589e5a02e23de7b784f291eb02f498748afa37e009c869423597ae27941878af28443049c54f84b1046a0882436c86d11690a6e14d88ae8a2b08a4645450791ee141c28a88f4955b0f2c0bd46838556333a340c6830d022ab2549ce6b1e2a368c78d8e8d1c522a0e2918a82939f17944e7493395de2a4c5e589e11a122caa47bc8f70a1e2a423edc7db126517c62f88677161d4c96597822904322b02597c32b0662048c8974ac1a26e44bc19649c193822b041878b2ea647014c01652e7862a4b9a770c3b91dc108861108f6ea60314fc980436382ea0d8a990d30d18794c7e1159114a63b0f4418a9016a5df19e49774dbf87ee4c0a564c12f1b7d046633d886b023244543358ac896170c3c585531ba20204b298cc4dd230547d617792cc926f17e47c7422da3ea2f1428a8936843708b410d802ca5a317e4968531789a248d298ad1371fad460e34991828e73071c39c52af8b0a4aba989c1af08d12ea65d48c0a927f3f0488d4933927e141c49949498796446249dc205053d24a64a4893b1dd224a2988cd5909124c32987c1830fc1327e26c8c9ea61b134c89e530b877600b2984c0470961405e0949016a60f4c1c27984f1079a432a983c4d51ede432c1ee84f4a60b162c3368589219613ca981cf6b07ce05ea980c41d15ed4bfe0e780ce895b12b42ba52fda1fa40ea97dd12b230204aa80bc1170059153617d8396886f153428f90170ada10dc75f52f7822a00b2929c22924a5274e78089d2a16b136c85a4f0b81d604b25b2cf0b1e592d5e5b28b569b9705446e551dda3ba05ea956c37f2491483e1bb8e0ea2872e4c18789d4a1c74bdc5928ae19ee6438c5c08b2115ba2a241bb86871fce1aec5bb853f241e2b82564c3171591438e7b992f70d8a2b7454483770d0e438a7e6c54b25592b260d6861b17ce2b245a891431c151bf637e83f70ff51dee1bb8fcd0a7e4bec3bd47d381f20ee43e952fb82e6356297cc6c907394bde7b98b9515122b748f88603172545ce0b991730d752af6301906494df20cc3f34a5b94b62af45374731806a1cc255eca5b06ee2af297ac20504fd4bce0ec8ee2a5e3435456e52ef89a242d28b2c2e519dd33668b2839c98a331442ba495792ae3362976d1cf07cd4bae06b8076a5d3049c7eb52e7a4e60cba120c2fb04814b9612e8646a5c7172c48f4eef9dde0d7a970c2ef2491411e82390eca5bf19ec7bc517d8bf602841515065a2fa18aa5b2d06516c94b760698300a5b72dbc84f8b88a5b3110c5ad52d7879a13c289bc123226d4b562eb83eaa5a704ac60e52d184620a92967c49f20214b36364839ea59314fc7524a9f824e4b2454f523f8be648fa907c173241d4b2e28e817ca59319c4258524981424922963c1b703bd4b1636292bea587049c258867106594b061158262a57f17d4660506380aa418a574c67109e52b465748ad1093e2b6a574c49b09422ba2958d2b10c514af644292bb866a437a95cc6a7073d4ade5f4854317f94ad60478dbe9b9f01ec0408dce991f15846474f3381860e1273bc3c308a52b361bb8acc847f08fc73b4f0b9e66189c785500f88ee189c2544d658d82452a6aecd65246213da541d00d15064aa2386c15b0e19122e0fe900f06950ce6245843a847706fc19c8d5d047535e60438d788e2b01f438a4c8f88e6323c39952b3817a032c26352b1888617a2957d1571f412736285850713994ab626c8502a557376c4fc52a98066057403052a781b6131a952c9df13c6279207bc0f71aa213ca951c1c909123fac01491b6a543089c920529f9cf219b45f8529d8cb225b294cc6851fcd490e2509242a31f14248c7529587821f7a949c4d109e24a4c2be5089812a422485552938752455a947c4d1183a432c944c3a909e14a1e102829ca4db102c0bd51ed803247b291ac553246945fe1c2917e930b2614393492f80ae167439b441f925e107a911c217044a00b24c2d0830e7d24be1b5892e92bb03141c2492f86ee2572472c985125e041c47251f789a23e342784a3386ca43b2080d22323ee040407f8a32a44724e4466810711dd483e1b3877aa3f70ef424d850509da15a40cc8452a31b07648a8465381fe194c8c6488b860e222a8afc4d922bd47ae604850917b5457e8af851ea3a7172c3fd51a784ae451414e42b3856e0acc761515f89b22b8441586fca29b064c8a8514b8a9615c2891c36b21d94446332865d0cd619c467550e786ee3f32865c111023e00b283cc1b12445419e01b926c84770adc11d4c71836631c2830c47f21cd3eb633c8fac89bf10d426f4e4b80fe392a270c02709c13a163638e848c73036c31c505f85ee471a6c1c03100c90a6623f82989a47122c6c1415582aa348a806c193234d3f462fa915e9f6701ec8e94f6b89a20eea79fc1c520193cae06a920e9b371a847dd80b699bb3374891471b81c21c6a2aac4d90aa9340e7ec911085d317d417444e180361382033c16300cd324e33d914c902f1a8440b4a558632) (q (ReplayFast.packedGroup 6 0x19ec08980c7004a1a4c1298755069d044e12692550626155c7eb8113195e2b921b9cb8b1bb62e42126c55714de155c126866b10d60e9c19582cb84ba4cda126c557049a1554165823119720dcc1d48b2e8aab1b1c95f42cb86220b2c126422f965e08741178ac08597155c992822305de00ac165424d811a155c4f989950aaa0e5c01583f7049a4b022aac08d0aae27cc4ca858500520bac17d825d1fda31146cf8eb109ee155435491670fc12a361fb861893e727cc54686c7073d2b9633d85e1216a4c92546c08d0aae42fc99242cb8596098c2da85e093b32b945468bab061e27624f9c25d21e127b658589f28f532a945818bf90f5227b2585cb0b1561447e5df83bd174543c617e90f093af0efc1e089d6a1e3155c0468b2f217f32bc7a84b99877e0f045cc4b0b96163042781c17b0e324c0a2abc5571e064b32856c5510add3d461fb85e09e0709742ab92cd1e060bac2ab832b128a154c0e591bc9e0749142ab4691a2ae46f22abc1ed0aad1626137896c8aaf32bc59285890aae46bc2f045898b92155c2c491af027a08243488083011202ec06384c708d20ee47b985971151155e2ab923f0b113b7664d8c0e961f266c5f48b0d0e7a2aca3f7c7ef1571155e2ab93490b123b741fb8b0f06620cb418b90ac961f4d142abcb0f0b124b447a8855706620cb488f83171b3e11a41d890ac8aaf162458792d11ea2155c7814f518032020c044808d08d20dcc3904f038ff60bac1778fa31e0608ac114872108d24acc2d14f038ff60cac7818d9f2625155e1fc92a707f20bac17d82ef019e3e8c878858907ee367c23485571f753c0e62285e09c33386455c4edd811a17ec3d54b0f8b120c445874589995e162230ecf9d217d16262c48b25235e17848d7813d04121a447b988b90fee22a22c4ccaf268e0bac17d85890c3a09741888331065619c433283151dba04748df83f5019e05140b74edd8e86007c613d15707f63b74281461d8b122c941888c270bc116269a38b2506220fdc2c482eb0d1e0bbc25f867b04ba170c30e833106560f8c87193290ce204748f285171ee63ac499c8f5f1ea23c0c7a985e52665155e2ab915e8b1316247d68317062a322a9a3cb25268e4d269a4822b0bc14d261958263062a4cfa9a3c311268e0cc4196822926514d1e18893458cf64d0c02983290432395c7d753438b6a098a9a0d0b7072d4cfe12683969b3f38a48a34d999b32367a1d3c9630a2e0e9a31fc5750ae2036c31f848309854cf67a184011e754cee1d48fb696b3110c5ac4edd819640c24a2c13d071124ae5ca8b61093e2e0248bc923122e127c48d49279256251424e89269c33268458a873d17e5380670c8e009257126c250892a9b3b3dcc49242cb8d86172c1654d999b3236742018edc9b3310141ff8d98a6733d945da8bdb21ea302299bc6c3073d3b9602a83e89dbf0cac18a82ca9b3f367c76f84011dc94cd67578de105123b0a999cbd9077a2eca8dac5f923691fbe4d08b150fde2fca998c029003e04b2997c743066131162fb83cf18894b4624092a6a36b0cc408e867b065e4b4414f80a5017e33aa1ccd1b516fd0b2e1658398a4f31b2493c4b0f961e13c427983cd022e48565e590d2984f2c3c6138fcd09e12bbe1ed84be8013079c00492148b1717dc53445898cde16242c5901706592786577826f13c14cb613789e6a657266c5868ab30fde2fa297bc49b176946d656d8a87241e2dd285bc0cd216d3e76195832d00a63e728a7ce3f23e13f362ce931d0655343e995833089cf0f042734cad8d26051c7e64cab8d42334262fcafb22562062264cd0f1b860f6c2fb8cad1d2e013c6558c5f0146030406a91b5099145362698d590756149257ec9fb1a8e4412547d24922fa0af46754a71a246453432c42f995fa1a62174c2f9014a0ba24afca7112be297c547817522e90cbe1978373046232e4195811d229d49661dc8452a083164432784ea87bf021c04182a2865f08c42fd832f07be19bc82043df84620dcc19792590cde0f7a4e5c9cb02f53a9e1698ea6a5432bec95052c5a58a19ac43152c58cf617d407e822305e6218c5f3811d054a0be40524c3587b630d28a7c3cf225d3566269914f1ab14abe35092c4a533160c7d6526f9a1e2fc4888c125022a2bea17cc5f5017e0be4888829e952b170c11385f90bae24424abc95724912a465488a9525322a3a934cc111a0e302a5ebcbd71a0e2f425b5cbd1173635fc5b551c987de44ba837c2f30bea244281acf6704c53a862fc82272482467481a8585024a4bda110c22b0441244614f82a51ece4722463c8c71d42244459f4bcb8ce22f2a417c583255d04662fe8118844341bc4178220a07f071c81f51b38aa615ba8d5c6c31365138601484e09b9f01f46e750b189aa42c289ec6a5264d129623984a48c3b123c30e4a79862629e2749c05b1d2506f60de91b2a26306dc937416182c249a2896c4d9227908e60db8238801f0adc00741e1836e07827c0c081235531060b08c40939b273489649959f022cba463c971118e076c4ca49cda262273428889dea65701543a1506f905e41ba81cc5f52071092612482e504c50bc62fd809d05e1469e0268047234e098a994c3f7225d4c9e1529311a4ae0a8a987d17d2492495e1728280a33f4c3421d80cb026a4c428c8c6730e3213bc8c84f339096) (ReplayFast.packedGroup 6 0x134034832b25ce0b2c727806d045a17342ef84af068219fc34b89350d12141a257c331265e01341c0832b062e199433586710cf633248188495081e032412682d3095e3c6474c84c5071e2d12262c84b0a0d12be53f84af0a1e33ca094c381025112be34e8a7e859701b411683030b9a177c2ee82cb206233242ab4341929a23e448a8d0712a10b2e06480bd07b1092693680688253231c746406982520b2c034824902520b2c03480bb04be0cac338879c8493097c99741879c023c72094c129045a0e0427483410336021466488f10f3e1e643e287a28253061c09484af10c6088c07e84c5062e4cc42aa91bd0aa612348ab824919de4d0a2aac743009a4cc4687916b2062125466380bd019615bc6c98e97098512be0c384af065a1994875822d095e0cc41968229225e0c0c33581870cf615545f3866f02a6155a337c32d062e0e048b587411ee63ac453f8a928aab08ac7a844af82524cc4257822b065617442e188bf0d2112be0c387e90f4a08b409493310702061c2aa84af207619ba3dbcbd919322bd22aac22d025222fc66488f12662061c3db801b0aa91ede570812d01d6331c7b9894f2656204c49c47a5845a04a40c3867b1f2a15d436288bf0bc233242d585b322024c6c00f8555a1a60c0c2ab43678af216446bf83c115be2a2c1b38b228253155443180fd0ce204a43ced14709e11d563608b728aab15542accae90659155608b855909e23f342aa45598ce22a7a2aac117030e1fa40bd83b90aaa36fc2ac8cc90bc21b142ba8f730926236c46687d9125915668188495240e15bc36291d88aab0f3490a4187845a061c05d8f1b059613a41a0819b018e030c2ac85550b4a330c4068ca7104d15563ce87a50f3e483c3d144e98336020c042815311e21edc3cc4187845a3dcc0c38863044603f4332831509d21d0c02688cb1f86469c354931089d3061c43182230ce21994262831501fa04a480b84e925ae3d442e58fc30d5224441728d2705020a8a0c3c555104a0cc4196825f045a3dcc4688229225e0c5c33286710456082411688910b963f0c12e88bd228e0ec48ea8187246e02ac3aa48bd870233248b58741029a02f495980a311ae22f474c87b7130e14344bc48bd917a299246bc381221e32a445e897091233dcc4654825912208b47b9882511a3176c465c517070229fc78c4825845a0e047b9867b117e3324478882506ae17542e588cb045204b47e0868b2201232e1958743003e1a42412c8db121223e4412894e917f49cc1168f9d20620ca405e83ec917b0e042c988830af6299c3db899c8eab0e0447887550f6e232c45f830f11792246023825f0e851eb614489d687db03241f6934307b119be33d863a8aaf3dcc47888db121232644a745558aaa086411489e5043208a47b792888aab0cac3d68671062a4a2464544e98ce24c7427844cba67a36c2262c2230b9241ba1f8c67b059632c406b80bf04990fb606480bd06010f66180920c873f1fdc4418c168623137c8b8802c845b08b4188813d04a64932188c113045a145418883ef115d08b6089822d1fae0cc4196831104524722116c22d259a097411686c9022619ec195813d0ce219ac332866f062a361c1ec839f263601b41f6813d0226173476f43ed845a04f46c382eb24f2044c1f880cf081e46ca1cfd279259a0bbc3649245259a3e3c44881c7039e06a486887e0845b08b4196855704463f5c04682290aa908b659281130aae08642e6822b045a0fbc2c6422d8aae235c0898219045213141cf85cd15220d9409385df065219ec11f84cb045a23444a288b90d0a0fb2116c22d1bb624d2265c113043208a42e68a91024e177c19480f90cf6324c11f84cb0d3a13a443e4a918c32097416e48d7898a1a4c2ab83290c3b094c1a5439f898a155c19486930c3a13142ab811309a208ac10c825d073e1a8c64988d7004a0fcc2c644c5964a155c111808d0432131489b83ef022525164a68bd50a12300a468d1eb12a1233e1e18bda8fb72a445e08e0f176d13162ab822904320c44468839f11ae04b4089822304560fcc2628e1d00521a8c33d858d09fa4402262c39f2682395c09680eb00521b0c35484c50ab2102c20787db205248da3edc2091e4e45b430c88cf23721f6c71f8df4898b00a410480c9017a31cc31084c508163a5a262c4c5119e25143edc7db110624d2467cb65119d251670c88d98fee2c3a46bc113022e2ab464548d184ba155a467c69d13462f6c5fa8951231e30222abc113065604f4188855700da47222abc1130bba044c195813d062a155c13185cd267d155e09e811306620cac188855702464722435c9ff18362c5c1878aba8aaf044c2ef85568eab233c46888d9241e235a2abc2ef06623e8c17582d3022604f418885cd06560c5c3328671066203e409e81130aae04a4714840f0eaa0e6c3a28945039e140a3aac6a908de21ac3aa8eb123a921ae435862b13e73dcc71f486b93de08b411a850912a11d5634e8e3f0c5608d43d88bf48aaf0cac2aad1c902250b2e63d8077008e0cc2126cceb0539044e089824d04be04f2126cb25049a044c1888fed045619bc6cf84f70d52375a126c2cb0622088c657824c8597044c12f8caf011a093619581130662011c99485e08227155c537824d0aae17f409e811305960e9a089cb25049a46bc1268313027a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c33d831f0b4209341098eb4849b12bc26284950499131635480bf019a364c2ba421385060b9469382811bee3bd401d81e904261cb42f190570dc622cc3b18ed904aa36ba257c2a5092b22149a142e99a8a0a7a0ffc06d01fa01a41118863062a1994338851503fe131417482f30616451414082630192059483b430d9ee629fa174c06d03fe218c335822d0d964b7a114ca65025208a493e41ff80d201b411191c310c60c54141822d070214540a7831f1ee60ba453f81ff07fa01d418683179c7e186475d8db3006a018c37185e3042632340f48edb1ece3bf2186c069045a0e04036822323863dcc43183150a2a0ba453f85cd03ff0f8c24a8ae0823b141c2aa8bce80db07fc2ed85d103fe0474116838100d2145433d806d0f962f9c25b85f3115e1a8405b8f73086223fc53f90df06ad01b611680690a2a01b40ff830d0bba2b841f180ab07023dcc1b38a7f0a0e37dc18b85071aae19ec1958eb50ce20c0c33292f505963bd4144881313f90c362e481ff80d208b428a81ff1ee60c342ea822b188a29fc19588af060622e441c8c990fd90c3608e830d0fd208d21b9c7f70b2e164c1b983c10af22f4211ac22d04690c362e5822d00d207fc7b9811d14fe1734186806d1ee629fc57084af04121fdc70c84df0ab3152c8af44af86620cac07c8303095e0b2a0ffc069045a0e0428a80ab03fe1754115832b062a3dcc13f8a7f0b86186471f8dff1dfa3aec1448fef13f107fe08e87e903fd0e665868c15169243ec60741ff845a07fc1b3ca651ee60c320ffc069023a01b411681ff046a1d542ef831784120c463fb85971eba2daa11acf731c7e29fc7f78316845329fc285812883ff01a4036822d0b9617347b98a7f15c2141c7458331065603e41819041059504a6884836b06de297a08ec1ff0bb608b40ff85df0baa172c1148a65046a04a40ff85d5045227b41168a6500d214542ef811d0b9618641c08311043245b426287a9094224cc2828f4b0aca150c5f24311870219ec198832b01f2043c338866b0cca0c5418892f50f521284314893317ca14143d8422983fe01a428a822d0bbe04742e58619070208a452d8e01073208241b343999aaa19ec198832b11a63aec08786710cca0c5418892f50732400477e422980d21454094822d03fe177c08e85cb0452082410c8883098a299c63b87da84530cc419580f9021e0c0c18a8311045212be1e09040846b2e0c64d8b84845308d44af89c120ba2f5a08ec1ff0baa04a4116838107c60474104916d0bb6172c25f8619068208a44f687a91266276487a849f1c023d1a114c22906cf1fdc1b942298b26220c2bd899d17fe2dac8fd8bae823b07fc2ea812907c608b41c080690cf60cc4195811d0ce219ac181866501564bd42ed84bf0b9618641a084e9045227b43d484a11d6e3d0c6fd8ef90512278a114c4bf06ce08a425792a516d608d464c924315e113a630c8e0111a63aec77e82891bfd12be1b38505045327bc5cc82291bee1f7c79c8811088a2eba1b3ceb91bfa3bec3d68f3a8683296c532836714cd08a63848b990fbe2e920ffc22903fe08ac1168f7314fe0c3410485dd1106173418bcf731c7e2d3c7268ab6861b2c345598c13061a0d02114c1ff045208ac10c8209045a04a40348ae11ee629fc18b84af098b0c4426f8021237d12be3f78b0f1b2a2f1c54c8bbd241e2bd218bc22d025207fc104822b15c23dcc53f8317095e3b7460944af8a0e0cb64418c6f182d0c5e2e4822d03fe08ac570812904520864104838100d23dcc53f886b04fe12bc18b832d021e0c4446c87ee862f29fc181831709d20b2a257c3e3097e3d9479c8ef92666141c2aa89e0892b12fc99c8f431e72141c6d341ff892a177403483310656047424a81ff045a0e047b98a7f095e21aa0ffc0751f46028c2e6826302de02fc0ff44af86560c5413f85cd1c7e186475d8efd1bfe0a24955449586560c5418180690662047408780f9045a04a41c084c50ba22b8424a8a7f04fe0b2c25783110fde0d0493e89cd143214141878b08895f0f8c05585551d6a37dc79d84af1de915561de83c11759141e1df83c1173913161958315060601a4198811d021e04a411683811ee629fc283886b04fe155426283110b8631143f78e3f0c3246fc77e85578fda09bc41c45559512450c56e4507845a29fc1c08ae110d609fc16584c509d30c443f78813161d131625f80ab1eca3adc7a18dfb1df212be14489cc892b3ccc34e441f861e304a1a0cb0d193227d2165c7b713cd09267b2892a825301a4036c1210ab101a603485df045a0b2c4318671060601b44788f73121223e4466873d0d0e1aec49e853f1ddd01b603481290492177c1658223265e01b4431822d07023dcc53f83170b4a1254207856e859701a42ee822d00d20b2c47883f31ee625446ed894c859709241a08229045a0e0403482cb07e6107c12f85a4883f29fc69c8a66868308b41a088f1049201a4195932f00da0cc445f83f3237a14fc681434180d20924997806d066222fc664412980d2177c094432983ae07545a242cb9f3a066c8e44129859608a41158223049201a411685cd04be082419481290682220c49a894c8683164c34e8579129904a6478812886530e04194832d02a60c5c8b5814d017a028c8868015083d0ca61948f9d19910b2e124932f0662) (ReplayFast.packedGroup 6 0x1a4189867b049e0cbc1fa893f059642a4188c24506cd0b2e189867b24e60d02127c0690d26046435083130cf6131c197411980d20fd41ec806907ea046434983130cf608d409e8a791f3a0944127893f06d20d3211ac06906263e741a7411980d23dcc1168331046a177c7eb80f9098a05ec0348fd70232086409e423589a201a418982350baa14f435183bb10320ebc0bd423580d20cc4116924b06263dcc33d8fd701f246bc16585e1076e08d425783110a0e15e427684e88a0f2c444cf8fdb17dd13a65c98b611dd22dda08ec11d25b50cb619682ca89bf0e6426f84e889db20245d3898315d648a45d044eb919e2ed2274c5950c9e15e42758bd489bf220c5d844cb894212744bf44c7a33e21e498644c58f9a1e9c41c885b2506223a257c91511b624b446692f3128d12567648574846b271c4ba8b27046a3b8a218c02d1cae03a4281441f924e245a1fad1af00d10fc68a0834a87db4b947f2861c87b30dcc09e43b78d261b148a5817b262e17747fa8f0321fa02da1d9c817076e1d6a1b9c2190cf64944926824f04a20da449f8367862608b433d925324a23c6c11f83b500590d0640b83b722590cc60908fd6865f3f5c0344329827a01a218bc5790b510c56340869884430144110431183b607544cc430ba45e29d2165cc13175a303c7748be8849b134496b9017183908d648a832912e9088e13290bc82330f2c80b40fd983a0f8a064c94f0c062542036c4ed013501a606485dd045a01a4036867b01923dcc3f48a7f0702046436280fd0be62f9c3e584b7185602dc1ab9325086232c447f40fd845a01b43f480fd04562b840348f7314fe258c1c083e3023a3c4a110c223035903f6034806d01921b14195866b06ea44742ed822d0cf63dcc53f8be71846186c1818671070203f47dd83670596177419586710cf619ac33292f50bb644741168f730c4a0f8c570909f1d6a3bd479b86310c7a08843228f0e819301b43f480c90469088e05380bd1fd1084e916857481fb461c18a875a819308b403687e90b861734570806912c60fdc9928f73117221f440988a880db01a420f83a900da084c2f98069005603f4116830b0bba09fc7b980c90ba2176c57085c9070219ec961824d0442088c1e08d570c760ec4233422397b218345ea42219e7a3bf41e0809a842701a403680fd045a17742e885db15c217241d48f732586093428381878fbe204460b40fd8b920cba064c22d0bb60c32036c3a907de01b204dcbd9265a2bd2036c06900da00ac185818724ba0fdc11683810442175404d89ed0f52032425086290c062d1c9348aae813703f411683811e2603f4185806d00d200ac0c383f704424b0c92e83f50426026c1048372813708b41c08069062e0c2c7008f411b36061c2208331222a13a404d8cb103460fb41ec84c71b663a7c13582a71e8e01646478f4c84274b0c116838107823c74094cbd31c3503f61fb822d1ee629fc2ea8129077203f2094c22d00d23dcc53f85df14b6175453283f7258604a41e080fc830f088c98740fd94ca1f7c533406d87de01a418583a925860fdc1168381076600ac11085d500da0d040c38317016e486c11188630cca0fc407e85d5097e4b0c5b986a9264e068c29284af0426132c5f28311092a143449444af96f22e145ad8b87203a2dc224acba9181630343cd8bf686232f243038bcc830f08b403483b307524b0c185831707ee08842ea806d243603f41a08381016e088c431866507e20a0c0158b730d5224449938257052a068c2928187097e0ea41c082131b320c441e088131dea1f7c36f431196d618343ed406d80d20c5c1d483f7076600ac13f822d070201a418582210baa4b0c1a084bf00da082412f8311019227b43d489330a0a132a036c381258612fc198832b222a0c0c036849513da1ea42508f430a0a24ca036c38100da13a40d18524892b125479e8f391e763cdc77a89270a2617942868bc2892b0f0456f83bf13ae32645cd406d870212fc70084951e8e3cf477e806d01923d742218ad3139108861168f73070229fc2f08e3f04424c7c28b8f4a892b296c1c08e0100da032480a8f3d07862d7a185c22d070201a418b80b7061620cc99283a9151a17cc660863708cd0c2e034830b083f20cc992430b80d20c5c1d492c3151a176c01582c9061608b41f78f7314fe00ac16483a9003e123c1c085d115c2047479b8ef507ee22b43118641014e0b0c79c8df71e1e111414389da865f088c90d85dd20dd0c5e044831587624c92126cb0d1566107c4fa41ff96ce48046d340c997062e1c5428d07163901b65b48b6d1632341c540406980d201b4064851504460cbc2fc82e910c60c54332866b0ce2495c8da40c980d201b4111851503fe176c2ef875501920bc42fd87f5115e093443185fb0fea451c3fd83f5206d09362e581fe819301a4036822303fe218c18a80fd0a2a2dcc35482e9050202fc06480cd24be4842109cdb31e7a10047a341ff80da218c335822300d2145433d81ff04264b7c5f39227115e09341f785e0849b01a4036822310c619ac10992df0a2a489c99442298c062f6a109c1ff00da01a4962806d04460a0c116838100d2053c18f821307fa01d47b98a7f0b9a0c5a109c1ff00da03f407c80690446470c116838107c62b841148f73023a178443183150cca19ac33882230a2a)) (q (ReplayFast.packedGroup 6 0xa4c219916485272154149851e917b0b4404282272492098419484df9e7e01a40b784de915b089c99347558abe30022c3ce331fd5137e05084df0b0e1d52167c2cf16211e0e86a8209071e1e0c1698265238d0b76113917c859f22b41678b4f06d6131c16e469da2660b4c956464b8c963f9a16ec99f059e29c45a742cf96220b7460c85d1059d0b7631282dc859f0b7460b82cf17aa17746078813171d0b3e16782dd8d3a453c55b42cf8d3a22f436382f70bea3a144638ec5059e22fc60142cf8cf23e3c05b90b7059e0b72463c8bf21d2300a45fc69d156e22f41bb86871d0a3f9c5f748bd93f21a7455b8c17061e2c4234ec8bf13f22c4434e88bd0bfa2944183832301f2069c0b9909b182d22fe588869d117a17f4528830705de412c1cb817306ca0d7a45ec8ad117a196458848bd81f23f5c8f98c1d17a91a7634e8b1100d21964528469d80d2294407c8c1d0d3922ce30c8ef28a430c4c09e81f70d261482457cddf0bd522b60348a50887319dc27b86a50ce50a3603488ea84cf14c421c420b8de611e404088ab19f20774105826720b60a32448c48325fd21f680888ec8a8301fc2a048759ee62aea435c02d2256435a433c0e30a4606f242dcf73020109ae13589aa8d333db434c482584da3dcc5ca426d904a2b6c42d8923022628843f48b7f0cb2040c1368b6c904b1fa45bf885b12462c7c0ed88250721216e4338a87195e2c7c45085cb10b632fa433c82510ce32bc4508fdf171a216c7e948638b96455a412c5d5170e218c543836f163e044c51089d310c62a1c1b7882490c72b6c1b58fd5163d216e29f86c116fe150c5ba84d90ff6147a136d22b04da2c7a425c4d10d1605ec27983d1184d20961b291ab163d205e63c8b8e83af03fc0eb8fda84672c841b58adc843f08cc10f802c901b2e3c3068b9290131aa423747a996f2076c58e44d78f5206b2087cc3d09e613d426b810e8fef36b42918d8c8feb13e47d8423783ee01a411b47ef8c06192435e85232245180630090648fdb398c66247cd841e1f323edc381016d1f360348a028f97236c13789088f8b152c75247b788e6110c57347ad8b86455a3d4d0ff23991e9651692fa8f4703a4664479f8e62325a3ced1f911b51e6e013801b046d106603b84192611155e2ab88b88f332c4c89c82a08cdb161c33684f08ec726244a847558bf24c9a265c9790996265a2c3c5f90b0e087c27b466d8cda37bc7b745e39f52178a3a9c3ef219519be349866e8ea3099474e432987b60ca2399c73311b51d0e36486b70d7214fc1b28573072e124c65b4733925a04bc08080a9256a2332396c6790dbf1a44949421b8752086a362c9a1020e2f6234ecbd5020e267a135c9e7020e254a062d197018e03140618089010a2284351826b22fd1a5e408923d0bd11a462688a55251d1a2660089428d0305d451d466f8636460231ecccb120918de51690b08c4721e47cb450b8c46142a318c12520c612c2311c1252521187e1f8911907ba049427a461d89424042124c24918124bdc5ca45e3840a0ba22cbc8110b2e1f7c475820f13ed16a61258f288b4b014c11b459f8632499a2c9c08701060a822c6c66b0cba3de22aac71f252514868ae9145069514561258147222e3ddc91a895d1fbd006600c802507d24622285c9492361141e14f914504c513b60f9908489bf028461684df035113a6866845f08c23fe47c744df81d645ea26ac61f204238bc42a44c98cbe2b2a263d0470cb113160ba8874897b01d4177829f0b9a40d2257c6d10e65129603a843d81b2130a1fac02926310fc626a92d687db1a847dd80b7039e0b0433584ff0cbe26bc1c44255a1fa032c1c0824b059e1d4412a81ec87b301a43a943b7874612921dac19111c90ece30192b0875f10744b943a78c0e067206ecb99223d01c625e807101b90e7e9498340873304a42858e0086e719b488884b086d313441e8918306cf0f841e88c5e869b4c8461e87c70756467a1a2c4d10d26051c83b4341983a3dac2688a2d230604aa198c14702d50cbe78682ef152a0d147e4432d85de0b72194d24122224672188c0d705490b2e1b2878285373b840bd42518a421d8a126c6c5185508fe38c8218846b008c012858c845b12ac2ba422b927a108c4964221887a38c428142199f52167a091c04f0535046607c806c822f48e4195821d13c901b661a84c880d301a4189806d04961a3c1a5822d1e3601b4189867b045a1a3c125834b1e52052c87e90a30292434a087c1ad0442069a036c11900da20cc992868b0cf601a418988150d460cea036c11900d20cbc03688a1249a043c351831080db0ca40348313065e01b408c868b046901b608c85db0fd201b429e871f09a2045c35492d70f56434a08cc22d0cf608ac03483130bfa3f5c09e86930246086408c823f10664c542ee824f074e0cea11fc06d0be604f4189822d096e1b141f6422b80d2046411585d106520dcc0348693046908ae034813d04a601a409e82190d2601b4189822d06963c6c1264119845a3dcc194820904560e7c1cc406d823219ec03483131fae04f4091821900da20543518833047e0ed4992424f84a20fc403b406d80d2492c08c813d22da08641048fd701f246bc97485fd06263dcc116867b00da177426f406d823a0f8c19683b30a2e01b477f423584a608d208cc1190d42) (q (ReplayFast.packedGroup 6 0x365c06b83971da60a5c6cb80d71d8e0e3415681b500ce37841c481d11da2158c331807b2086211c41d80710f410a5e0da80671bc201ec1c481d11da201640188ed30ac6058c0fb842b0dc21b9c83986d30bfe0db483c8337191239540c8882b1c71019e0e88ed101a2034c6cb8ec71d060e340da80671da507de2b18163217610aa001c38903a23b440018ed3052e365c0fb8de101a63b1c741856302c612a476684f90cd20eb42158ecb0dce0e340da91de89f333fc680847708e63b5c76784f909fa116c40e43ad83ee37842548ecd00a23b4c14b8d971d06058c0e88ed10ac6034c7638003071233fc6808669085647f437586250c4e1acc76b84a3092e11041d685b88cd3001474182971b2e3b4c001838909fe38e40d9870c89533b4c14b8d9703ee3784741816303a23b442b180d31d8e000c1c482f50dce1bac2ff86b3095202d40f1838b071a3b2c62e90d883ef07dc74144af88e63b3a0fbc2971b2e00c476980030712074476885630856058c37186e70dd641f42ff86b320f239542578ecd0cd2110422281f68cd30e240e88ed1017a335404984a31c4211cc33444af852e365c7698031071210ac37586b30dc641f40e88ed10ac6000c05e84490f661edc66a8696852f3b4c001838903a23b4405e80d11bc23a0c2b182971d9a112437b8191033206547108e55096a4984767851d08e612bc61b46f781a237840e88ed1052e3b342248ed31d06158c00183890f661bcc37b85ff0d66128c05a87890cc7056419cc4ff1c710a5e00180c119fe34041d4840d0fe9099e9308e54846f39540fbd1e31d9d000e0e88ed11daa000c2ae8ed280e70a5c2ce8236800707447688ed508ea000c0398ecf076207dc6f080d101a6365c76382af09523b5c3b683392182116c33141f79daa0744768847503ee1bc437b90c10d6612a476380d704ce365a0fbced5000601cc76783b101761c0c6cb80d71d8e3a0c15782a91dae3b0c19c84411f76025466a8eaf1c4238740fb93228e0701cc76780b303a23b4423a838904ce1b84375877f0d66409a2dbc1951ca9099e7418031071216da039c1d11da211d41c480730eda1dac8608c5520fa099c76380d301ae37847418d97006216de2158ed284cf0e240e88ed119fe340415682af05523b2c76b8ec30e06378422280951d5e07dc3a78ecd00ae360c6cb85b704ce3a0a3a7cc370f6614742918191207e39522dbc0c101760ea4206802d07f63edc2db91008e0703446cb8ed703a23b445558663a24e3b32039c38903a23b4425184450886378476680d31d8e0abc27d400383a23b4476a847500e6378406880d31d8e12a46cb8e8303a23b441c4822100b21db43b490c10472000c03144a98712074476884a9201e16ae31287d71dad01ce0398e8289f72aac76b40739daa06dc03d81d11da211d41c480730da61c0c3b4851d0946110422285aa80e70e240e880591b2e01cc2b7885e8713074476880c119fe34041fe8ed3080a0ffc6cb8ecd01ae03441d48aab1d8e37847418ed70c4e158c157874f1daa0e240db8fb10cc613ec02d8e388e9f07447688ed3080a365c06b8ec707fe3b345558ed7055e11dc741856301a2378403d8627017a13fc71c805b02b206cc686858d0ece111434bce210cd312d4767438983a23b4476983ff1d9a10146cb804b075202ec8958e830ac6035c2b78389072e0c2c765466383a23b4423a807b1a1a1c0c22084450a3a16ae7de8ece8b1b06643c98d24871302f405f80bb22560e2226fc2371d8513562018aab1d9912d60c881951caa03ac69941d183a23b5c31987d68443058c76941d19da6088476680db1d8e0abc06c8d9700b203546f0803100f63a0c201842b0dc2074476a847d036e1b4a0e8c0db01b203546f08e8304423b346cb8031080610ac0e886e320fa3b1c05f84b51caa065452380911d860a0c52e44b58dc641f437082211d9a036c76382af01b2365c02c80d51bc200c403d8e83096a3a1c3698ecb036638e407884d5088e3b3c2988f3e89ab31f404944b581b6036406a8de11d06088476681d10dc641f406080bb19fe340423d8ecf076221bc22084b519aa1fec7db8e2109f216ac8808a4c83a31ba436e86e320fa430476382af1b2e01647578d17012a063c1458e21088e06440ca82db1d9e39540e880eb112a34ec23e8ed484cf33547104221881203041d48fb71f16036c76382af01b2365c06a8de1006201ec7418ed302c6088427f8e3909aa11ec76784551f0a099c28e854b1caa12fc3b085bd1f22388226ac1b320d1088606c8d971d063b4c0b180db1d8e0abc02c80d51bc201ec05e8ed50abe11f40db87670e0606440ca851d04423952264ce831b2e4a140ae90311c4110e649881d9118510ce2bd869686a3172c5e0432d84fa033481d41ab8356099473143298d1a0d2a16ec2dd0586135216ed249252e1e12168c36b0fdd0a4e202874e84d344ac1a842558bf219a432f86670cd61a842e185d1044e186421c8255016e23ec13482a484ab19ac32f832d21fa0e0412a910a80bb17e433b80a100ba3de47bd858d0992199c7fc82270871017616e82930d4630b416880eb010a028433b8329043e0f3c02e919b10f238cc61d432985a2021492483290866098426f4433a4920af414986a30cee1364675429385a2021433182dd044e492415e88bd0306) (ReplayFast.packedGroup 6 0x1f0403341bf817601c478585b71189062609f8ecd017603a40fa413f9da63b4406e83fd017601c410d8ed50aba11d4741813f1c72000c6cb919520ce1bac0c886b303c22b9a09fc1b708ea157403881f70a92147409f8e5501ce1cfc0f5871703221acc0f084a2827f01c407581bf03c2062425181c70eda3a4c765908306f204fa0dfc191034606fc6f041f780e218d4367876f0e56128c0fb927684373a0c10d8338800703a402381650005086e06e821b1b2e088603a81b31da63b4405d807100d204bc8e6819101d61e244c28e54843704dc7688ed30ac602ec038805f232a05bc37385ff24ee064403341f78322078600084410892497c6f040dd81f202ec06e8ed300d21de428b832311120c0c8548a1881bb037434a8ed303c23b34038800111421afc7cd8ed107fe07dc6cb91950dce182c0ae851a83ef228435f8ed303c23b3406e80011f363b441ff826d0d863a0c2b185cb04c22c6c5bd8ec7071a376a06ec6951da6078476680bb00023b54450868b0d521afc0fb8d97008e01dc0b2825f1d06140c7d084f70abe172c29c84db0ff646147688ecf01ba2d5c84e92d883ef3b5476981e11d9a01c401b84031d06078e2af86cd0855078602a80bb19fe340439083a907ca11040f08e5503c607d401380ed01d238e40fb85831c2d07de1d480710ff60fec8ab874b1d9e03342388ed50e7e148c3878c55085a0a0421041f580d248c20f1c0bb00aa0ea41f2872103c6008c01092250b7a32920f1c1e301760154390859900aa1c8467f8d01220216cc5558ed70d163b4c2e883991c7d078e05d80550e420ea44ca83e500ba078472a807d088201c401681311da62aac76b81e302ca098474185d50ba21eb471c8ec7139a14e476a805b055e0b3476841e384362aac76b8eaf1da607941d484410b1e365c01a81e30ba2170c3d692d10ff63b5476891ad0aba0a4a0f1cd971d5e11040388ec7211a1b5c3758de10d6611843898ed083c302ec0afc0550e4202140758afb07520f942fb815f0346170c90f415f80aa1c841d483e50bee01a46ae40bb80e202ec7688ed324da057c71c81d103c2078c0b7891a83c702ec768815d1da5078605d8ed11da649b40af8e3903a2016c7418563036621840f18ecd03c20ec41f88b591d9d078e05d8ed11da649b40af8e3903a23a0c2b188610366016c1d481e184c214ec7638ed7201e11dc15790a483a3016c00083ff080a3b346cb84ef04be098455584191d5e3b1c76b811b1d0611dc15786270ac606cc6028de11206110422d8d0d01023b3a0afd26d1da602ec768800102be0ffc2028ecd1b2e13bc0b2841882bf3b4c05d8ed124da13fc76a855d00e2246c0b28d971da602ec768840509c601c427f8ed50aba1464305903c82bb158c741414da57611a205dc17b082a053467f8d0101750536000848102f60f4c6708f8a81e71cfc72a407180e23a0a06bc12f025603bc27840bb8c7612fa04ccd97012f1014769407180e207da039c4490d5d01c60388e2102be3b4a038c14f0442365c000804700ee01a407491cd081a05ea033c069025d00ee22284a2800701a40984001817602f400186651d0600046f080d11b2e00ec0c88067029e05742648e21062601343d24067800237840688d9700b2034c76380671daa3a0c0db81d11da2158406b847500060e2405e90850dc21b9c37585ff0d6630ec0f186f91caa0b5c38a403b800237840698ec701a2365c0338ed51d0606dc0e88ed108ea0e2401d87270bfe43047258ec300e20bd472280631d9a3abc017807280e3000c0008de101a2365c0698ec703a23b440338ed508ea3a0c0db803b0bfe392c761820300e203cc05e80bf029e05742648e210626013413d8099025500ee0008de100e2034c76380d100ce3b5474181b703a23b442b08003017a07840ef838d029e3b2c1a184c88003019c76a8e8303a23b442b08475071201ec0a684a30ed61da43b7907d0bfe07d40f08093000200ec01882391d5e365c12d8ec705aa025a0fac1f51c423a0c06b80bd03220654133414d83a23b44224814d1d9907d60e88ed100ce3b54741856108ea0e2401c8199037e3b340a690a10125053606b81d11da20304220844511363b3a06bc067000619c428e853701ae064400180bd0ec9035e74181d11da2019c76a8475000602f42b081b701ae3b2c0a68e390a921b3c39581df02b23b4a0dfc44921421eca06bc0671daa074476881bf03c20e3476380d71b2e469476941bf80ce3b540e88ed107121cac35986f90d6a16aa0a6c0f3036e0d0c0a68549029e1b3c39581de80e3074476880671daa3a0c2b080d11c724a1493b8727218207d2033c00303a23b440338ecd04860a5c6cb91950dc21b9c37590730bfe1acc27f8ed31c7201c439f8ecb1caa06fc07a8e830ac60cdc3db81911a763b3a14bc24300ce3b3400181d11da202f40688de11d0613fc7698e390ac606cc2c68e21052e1bc437990830bfe1cfc93b8e5503221d9214bc1d11da21ecc0c881951aa23952121ce8309fe07de76981591c71019e0e88ed100ce11dc27d41f59b2e0e2484240679da6019c0fb8d9703ea058c74141f7800602ec02583a922563fca0fac0670006365c0fa8e3906863fca099c069026507d61c4824300e33a0c0d9838903a23b4463881f5066600141c0838b03ed019e7418ecb052e)))) (q (q (ReplayFast.packedGroup 6 0x3884070805b033200e40408071000234942c6870f21063ed42ad907d20461c9c66a810b0212110422384e31d9a012c20b83e522520e8476a820b0b61039e6928e3881bf00149548e2081770014710819301c601c476980df0ee6365c0738ecc80bf06c403881df1da6017c2af80ba81cf0eac02584171a3d037e0028e21036249d4768805f234a02ea02fc1b1000a38840718e3900be365c38d81610e3a3b340be851d1f09017e002816b1c723884071807102d23b343b9878b0e0900f600080870eae3b540028e2100e212147418a31036e39540c9852303be4744806403b888211141f280511bc100de0028e2100e207340e48e391d0639540c99276806346540f987b6800b037c002817b006e38e406f8ecd1da600c46ad8d97080604ec7414005806e38e406f8ecd1da600c4002855b00e21b9c305817b1ab6365c2019204806f037c766807100be03ac72a803d01ce365c01b878d0075039e02f80ed0002001406f803101d6039c6f08cc724be3eec0a640ed80be03bc076802919fe340424084111f6100f607780ed0052037c7668ed319fe34041fe83ff0079017e06f8ecd1da600c402f8403022d017e09b80df0062050472a805f022f04cc6cb405f9d06037c7668ed3006200142ad80710002017c09d816f0dce17fc83c8de1010601347f8925f025a04ac1f88bcb022d05fe034812a8283050476a8ed301be3b3401880711d0604cc6cb80371ee6078a099c04702f604ca0a0c0311aa104ee01b842a81e7116c92f40df80aa3b4c01880050ab601c400080df0276365c206807703ea05942718e3902823b442b781d10a321dd48d9854b20e6498407941418276365c2068055000201dc0b280df006207d40028cff1a0205fc8fb845f0ad504ee09d8de101be0ea402a803100e233fc68081411da23e2c34781f509de05fc2208e7904a20a0c1ec93351f5e021c101802c82ff10247c5848100aa000450f85bd0985050609d8de101be0ea40188005028211042228ecf1f7a102c2ac414180e23b4c20291db0dd61acc37385ff006200142ad84a308ea11cc76a8ecf1a76050472a413b9da600c40388f2b1da204ec6cb840509da05fa09dc0311e563b441d4805501be020c0008ed3000a33fc680840d00ee07d40b2856f218e13bc71c915703a2351c88290e281bf0ea402a8031000a156c0388001004e008406f80e901d638e472a81b901ce378492f8f2b1da2057c09d87170d6605fc6cb8077260e15bc3d683e882ff00c47958ed10002497c76980050ab6101404b415f80e20ff420681c11b2d039e0748e3901d639540dc80df000a156c038813b21061c9c0a0403d9da212047d840319da600140188de102be01c401e8ecd01ce3b4474181a31caa06c42ad819103be1cac35983ff031205fc7de84a308863b3a0c4c071007a3b340738ed10062378474181a31caa06c4002855b0322077c39390c1232a365c39290530a3a1f1c8f380031c7105fe23981be82bf01c401e8ecd01ce3b440188de11d06068c72a81b1000a156c0c881df0e4e43048ca8d970e561acc392905319fe34042208be71da615bc86483ff094611dc76b82ed1a463b2c761835902fe14747dd40e7807a3b340188de11d06068c72a81b1000a06442ad807101ce365c01b81df0e4e430403184031da5039e0188de1034639540268191000a000467f8d010902104403b81651c72039c053861b0985039e073855b19fe340422b84631d9e15ac76a852308f206f201ec0311bc20134000803d023711840af403d80623784026800500020ea401e8d97081a15bc03b9157023605762e18720807b00c46f08e83034639540d880050ab601c40c881df0e4e430401e9084812f110422d84af094500f604b8ed0806300140c8855b007a3b340ae8d971d0600c4768809700e2476c0c486e71daa17fc96340319d0605746cb803d1d9a01540028ed303220004018815f881212040af4031806233fc680844108be024c2b586f31daa17fc8d2415f89863e2c2de8a1e81330264768415d807a3b34000808b03520154206815f023601da05aced7055e3b1a01eced30772057471c803d03c202d46cb41e19caa00142ad80710806476c37385ff028341e474140b582f6000a01ece8302ba38e401e8191000a156c03880b50882024c37985ff03be06dc05d40b59d06021401e8191000a156c038800103c2024c37686f30da217fc0ef80b5036e06d476a8ecb091a21bc51887571d9e10840a0415d807a06440ae86f3012611040f0c447037f3ac4767415d832200142ad80710bfe49dc741413f8836365a06ec27923b502ee27f8ed480cf0a9c0674005800a103c06e403b9b2e01c403140059da23b4c0ae80dd01763a0c0028003044238e2002ced11d06001476a813f1d9a015406e83fd00e2365c03381e11bc206fc8ed818902de1bac0e686b3096a3b3c239803a83c301c4000925f0383110422d8ecf08e60b12033cd971da23a0c0028ed5027e3b3406e83fd032206240338de0831301c401891db0dc61b9c83e85ff012631ac83c8441046d019e0c88d971da63b440d18e5503621cea002ced31da202ec0338191000a38e40018d971d0606dc39d400580ce064476980dd07fa01c40e081e11b2e0624839813b1d06001493541e1827e3b3420680dc83130ff403886e12109019e06e80bb0312) (ReplayFast.packedGroup 6 0x365c1d180051c4213940208071203e3ff448786d50eba2fac39183c50882111c6f08045110a2d440c882830e9a1dcc7638011190609d4761405f80b2100c801813a802b3b4c76a800d1d9e00147108001039e017c2418c591d860244766804109ca0e8c00a8d9700b2100c09d86e10dc6430436885e7078a111c6f080830eae3b5c2a0842f036206cc28e8e551e7e38e200ac0051c423b4c0488ecd09ca3b540068ecf00e2000400a8ed705da1d5c6f08085088e0b840718e54802b001471080911d9a010476a81cf0002017c2418c591d86003476782b5012e10fc04280831caa069400a8de10f2a111c6714097801a3b3c76185e51d9a0014710800119fe3404763841b04be3abc0f489670f221d1c6f0817718c21104260804f0985024676a805f0122365c20b81cf0002120c62c8ec304be09847578ec7012e43cc76b409783d2003476780051c4200042f286450f2218940c58de081233b540e7800100be120c62c8ec31da600347678081000a3884038809109aa3b5c27f82b5229238e2048c0051c4200cc76a81cf0002017c2418c591d863b4c21586e320fa025c6f081990122291c99a825d1d8d025e37190230dc243140028e210066073c000848318b23b0c0068ecf00e2020c3948f2b0eae224421f828303223b5c21082a71d8e09d413b896700221d2202fced31daa003476780051c4201c40008ed10026158c6f080830eae3b5c02f8d97006600c4202842b23fa3b3437086eb0c4e014486286b31d8e025c0538c8302460a0c7618eaf03d209d202fc0131bc23b547688ed30ac6022400080830eae3b5c0e7800d1d9e123402f80cf18b20a9c1608ec31d8e403c3138771076e1a7c7668617075210343884089800a0ff4030cc1f1961017e006800105da073c62c84208027001471081990025013e30d8b50801b001405d8de100c201140068ecd08b61034099400d80be02ec6f08061008a013c76a800d1caa3b4c0028e2100e20004052845708b63b4476683ff0aba139428c80051c42038c0388777204602cc3b94061809e018476a404f800a38840068e5501c602ec6f08ed30112116c766804f1b2e02cc620404f811202ec6f0804f014200147108ed308b63b3427284571da20ffc27a800d1caa03bc209897681df001471080b383263a0a027c00501763784044845b09ea3b340008e21001a3954071844108ae3b44027805f0145013e0028e211da6139402083ff00e201140278d971d5e465437185e720460f1c086820f11aa13fc0b640898112007c826408981123b3405d8de10002029402fc1911d0600147108ed3001a395407180710ee61b540d8902500be3b42044c0bb022e3782006c00d1daa0ec4513400d81fa3b4405d8de11da610740028e2100e215740598e83036e0ec40ef87272106055471c81c5001a3b3422d80ef087500362ae8071036e077c39386d50e46022420e80051c420004923800b001a03bc0338238816702ec6f0841d01fa3b440598ed30aba11d40028e2100e20644442844108b63b3427283ff09461b643b640fd8176378422b847f076210ea05dced3000a388404580391d06066407e80131daa02ec72a85311f0a3b3427281091c72372c2ad8cda821306b48d140bb9d060014710819900263b4c07181b100be1b5492380bb1d9a1c947c290532595017e393805e81fb107405980051c4200e47698071000233fc0db81990abe1824009844108220ec42438fbd0986130466b824c81bb098476340b39d9e018676980611da215746cb840500e2001471080332416018a030ced31b2e0184059800124e102ce0028e21006601c4220845708aa3784766840302120372030c55b1da600147108d97006601c403086e70c1602cc6298ecc816702cc00090608167365c0598eaf00e200043128643096e18cc7638ed7055e423437486dd21560b7c6f08283194102ce2ce8005082a03f40028e21088211846f080b30213066474140b3800a388401980710e5d02661f1877d11ed024e757828b1d8e022c76b8013000a10543218825035a180c4bd401382123b1c0598d970026024c02b80710b3a02643778283050e137a084c25d012502ce12f809382123abc0028e210126038c72a80851da200e4038800104c23b1c145818f1da63a0c37a856309321c2c36e80b3036e3b2c16f8ed50eae04da084c1091b2e01c42974109825a365c0028e210126038471c80e31caa07147688039011601c40009335220e0184371907d18d603be2438ece8127004c0028e210072022c0388093075603bc0a08d9701ba476c37784410dc60a0c811810b0212138c18f814d266a05746bb83ea82bb3dcc2ea85d702e224920a6c59d03e105060098093000a012c20687fb183a0572099c3ab1a3a3ef2049ced1000a388401c80711d9e111404986f10daa04cc08541378c4e3b5a099c01300e2001471080391da23b4c76784450266365c02584e301160ea4206878e8267101406e40139da23b34009807387fe3b4a009ced11d9a01c40028e211da61ecc37886d509ca1dcc0098072825b365c757807121b63b1a08bc005183a001408b805108b60eac96a4117983a313a077c3fd07561fec002800101de045c7688a370b7a03f208bc49307fa001404c8c1d00960f92077c3fd0ff60eac0028455013230740258ce481db38e4075c1b3000a)) (q (ReplayFast.packedGroup 6 0x462e588e8801b02840d5917c801740240068b290bb6172c2ea800b177d00368048351071600440068bc48023176c804400d965243ec576400b97822f1400689df00164022006c069119228ba005cbc10c0e1a1471591aa800b29fc74640019d06002c0db80111da2158403880131bc2007c766800100621104481819103be1c9c84180150a7e003476780051c420ea401d8af7034e3cfc07340318022007c766800b1da2158429f803100b2365c2b7826115563b1c76b8627112e176c7b9889c8063002c0088ed10ac200347678479036e02040028e2100e200c43b38191032639540068ecf001611e40db8081000a3884038882b197a38e2018c0110026378400f8ecd00163b442b0800d1d9e11e40db807115563b5c15782b51d8e3b0c0188d150c4a064425390af03bd00c615380110026378400f8ecd00a2000467f8d0105760ad47658ec319060a5423283950601007e00880131bc2002c7688561001a3b3c23c81b700e2110c0188d9700e60ee4251876f0bfe077c0c892bc802b002c0088ed10ac200347678479000a38841fe80151d9a01041d1844309461db43ae8e471da500561fe8011002637840058ed10ac206dc0028e21000210347698d97003e057c0c88902802300dc0068ecf00223b340058479036e020467f8d011da6017c6cb80150c7614e200aced300223b340068ecf000a3884272800b00723954022808108f206dc01b805f1b2e005401e851d1c6213d424081910abe01c40008cff1a0229bc31d826109863b1c8cd876710f620f416c87dc808b0034767808100223b340058479036e00dc02f813e807b0044766800b1da6001471084e50abe01c40228775007a0ff428c403d9da60034767800b00223b340408479036e00dc02f8d970746000467f8d0122621e0462a842909021104223803c808b0034767800b0efe44c201ec6410986013c6f0403981c6064c29192471a22403201bc011006e365c01c8d971d9a001471080711da605c4272840309ea246201cc0051c4200447668041001601c41fe80630dce182c769855f189900de01b8e3901ba000415682a9055e3b2c7618ed7010e0d5201bc0b1054e003476780111d9a0e8c0028e210082002c0db808100e203846928787006e365c0758de1007a00e4763403d83ca096c75781e91d860a5413d40398016003476782ad05520abc7658ec31dae00f42af8ed2806f3ed437380de8023001471080391c7234947da86e700224aa46cb4011807238e40028e211a4a420c393801100e2011493b855b006e0ff40068ecf000203ac6f084610e5212fc26082f3090a02d2022c00b007238e40028e2101c200347678479036e02040388bde8073004401c8d97008a395404281c51da601640068ecf001611e40db808100e200042af848100ce1d9a022cd97000a38840068ecf1506002a01cc011001a3b3c0058479000a3884769855f0072219c72a403982d2012c01b83fd001614fc00681c501e20ea47c58a5319c900de7698011001606dc038855f03be3404392907d006e33fc23080051c42002c0db80110abe007c6cb81690c7612042524037800a388400581b70022157c00f8d9702d205ac6f08cd5088200dc0d28085038a097c0028e211156004475780931a2e40847634037882e012c00287b9013217547b9897c803f00cc21590c3066d00460028e21032206647958de08017003476780051c423b54769800b08f63b5c008801f1b2e00cc21586e120e613fc073401f9daa0034767800b08e63b440028411014e3b3427f8015800a388476984e5001a3b3c0388e3902d6038465880971bc10046769800500020ff426a8d970a7613fc00f816b00ed002e7698ed500163b5c00884d51b2e005400980891bc100560058ed71da6004426a8d971daa003476780911bc213fc076401180163b5c00a8ecb036a3b4c76a800d1d9e02040028e21000200e46cb80330856018437186e7055a0acc83e85ff1d8e35e40088037039237842b18e55052a3b440c981610e523b3201cc0151d96011401c82ad01b9011676a805b067100e676a800b1dae124400a8ecb036a00347678081000a38840008ffd22261b4c83e86dd0e4600446f08083008a00e40c881930146395414181c9019e0b0c1a98ec6807306d40068ecf01021b4c39180710e9a0372008c1b5000a38840388199002622ac3a681dd05063b1c1c586388017005476581b51da63b540068ecf0102001471082bb00163b340088de10072004c05280611b2e029e60f816880c3016403040a5800a388400a8ecb057606d47698ed5001a3b3c04080a51b2e016480f871b067102961fe800500163b3476a80010096307c03b401180163b347698ed5002202940448d96814b0144000840502363b42008c0151d960aec0da8ed3001a3b3c04080051c4200446cb805900660186801842a8023002c7668ed5000a1034030400b802a3b2c15d81b51da600347678081000a388403883b909ca017c6cb801100b6002c71c80971bc2024405284431da213d4208885c814b003476783a3000a38840208071078a1d643af86d105fe10a4085851d0322064c7188e54812f111c1704011801a3b3c0408ed3002a3b2c0da82bb00be365c0028e21002202446f084471ae23ff2048c3fd1daa001403040119da60054765800d1d9e02040da82bb00be) (q (ReplayFast.packedGroup 6 0x3ba09dc2f3183a17d40d1811501260a840a0801b1162057435f86a31162049408a8085005a049c0b986791ee6099490e82c914fe429c09d8f1c82bb29a407180b682833a1436382f719b104de946805719a24a0205dc6811415015e2e680568127455415240058702001202bcf7300ae177c0bd83b9030d015e2ef817b07ae01a400d84d1062a42e4525404d8c062c5c8738aba80932acc5fe8be90047483c586401b89a2050400d802300921c7c0bd80570796013435084f31f2e02dc2e68069042e04fc0498ca31521013600d8679026e0504024817b0d2613442e6823e8093050405d804d009205242f081558d8e26a20a4c6a310ed012633c84d10d2604dc0a0801b009a008c024823f10323ea411a8f712361012602481ec809b006c112804d049619ba026c04d026e008c9778c1d106605fa026c01b04be07b2011c141026e13442be848d00464a4c1fb804d0d461a841f6903b1ad613c4828930308c215d2026c4d10cf216b485440238afa12347e3801b028204dc34984d10cf21c7c1f983ef04321a8c35083ed207613cc6b5849520a1006e0a081370d26134433c804d02f6006c1f98c1d0046167c3a9401b803601340a0877d23da4a3a00dc04d028e134438f85fb02f613cc1ee801a8047008c0418235227a19ca026d26d183a05240a0804d0bf6134409b86a50cf227ec98141498282013405d85f50bc101360a4801d009a4c9a0a4c14902f6006e1ef8141026e134440783a9091a455c1f3801b0d461a841f6903b053e0b1c6b581cf0459006e268867900362bf20a4c3df028204dc34984d10cf205240bd8055005207b438c83e7005a08148be8069027d053610282a28283175c7b5813709a2095402588190b0a17e411383df07ea317a05dc0bb0d4614f205dc1410bf205ec09b84d11032012c2cd83df0175050665781370d26134433c8141028e2284062834f0d463f849474141983a13441dd817b00d204fc0a0814d01423fe20a6c40b2501050609b86930cf205ec38c8819183a13441dd8069027e0454657853d004e20cc35481fb040a0804134829f0cc20b040a58384827f006c0954137826e05ea09dc2cf2242298402d41379ed60c6418d8137010604ea09bcf6b06360c4c2688137246a30744e58845025647d48778515073d04de7b58319063604dc09dc3a9005904de09d831306320c6c09b8f6b23da43bc41992d282770c642fc88ac826f134438f85fb0082370c99387ab2442164a014ccb1062201da013c02d106604aa010c4d109e2006e33780290036009c0108693086212348d4413398fe3204356412da1aa01b2091c26506c5046e03480de823306b427a808b24b1045e21c890c821b015c1ec40d782063aca036c10b023201cc036853f0a86240408691d310a101b608b89070216172c31e405387b601b494f805301ad04663f4810a822f176c085410d8bbe042e7b9890881af035c27a40ef81de2482084c231027903f62a186bc81df367407786c30b96176c48f88250d0a2caa077cd9d01de1a1497140ef921603bc41286030d720dac47e40f18bb62092077c5db1b3903b612a858a81670dbc7b480b3072103ae2e9817b0176212a043c6c1010d039e0da874c81c71a842c340e187ae19b206fcf7314ad03760e38c3a819f0ec424391b70df50126024824e81770f5c1b440b5806a41a2058c6a30dbd024605285d501223dcc2e88add104a170c16788170d0a43ec3a18b20812317444128f7315ba2e4c1838603016225f46e2832316de046404840b18ba220947b98b930c062b74314824900ba170c4ea9265059d029e5388b20814b02942ed80a7163a3dcc6578b88814f02c45428825014e02ea058c0b1016902ee6838b82816b01a456b836b14360c1c1c58323072203e43d48331123902ce1828e4d197e311c19f847d036e1bfa053cf73014d02c67b987e91711029e2e58b88814b3dcc5c440a3954e0dbc5a040998132029c47580a3014a28f42bd860320ca20442fd83b31449029e2ed8a428147028c0538a4311d628fc0528a3d0972269a053cf730b962912052cf730baa2912051cf730bb6291204ccf731489025e80a862908861642049c4d10a1502462e184bf04924062039cf731612177c7b98b090baa01ca044c9570fa630b2039c0731ee62c22039c06914122c0c03980891372083c2e5888316090226361887680e7172c5828ad5160602240398069158a02442ed8b07160a181c7fb89b90bf61a3433a882709a214f460e929306820fc41fa86a30c3e02845268c95054502462e5809081134a54005407381122c2456a8ae30bb62c1c24e901100e5022656a8ae301122c0a048c5d51606177c56a8b0500d2282453187df07720f040058f8709e902261df82f8810f1b0c18540738b962c12038c4d30a4a11648a64045808a26c2009d1cf1f21004603988e100e223b404388e709420044009408780261a2c00980710d82172c40a88dd11d223b47e28d0711bd01ce2ef801280e301c42ed88ee8023189443e801080e3172411e40678bca23aa031c22b129d018649e8bbd0a1a2dda02fc0691445016e30688ea80a324b48eb88cc809f26f41b589c6809719dc42c40458f9a2aca020c3f1261500f698386368077180c219403992b60a8201bc101159100c665884d6803f19dc49b401586ca4912009cf7311dd) (ReplayFast.packedGroup 6 0x1f54403836f1dee37e406e883105b23c4415e92dc81bb020403f86bf06ea20a44b2882c815f058404ec07d015d01e603e8079013a02be41090f91015027604e853f00f202bc65f880680f3003c03480d500f21f546be87ce81ab20846be87f280f3003c03c81fd013a336c29f807d0bb602bc41882d9071e0d941948e67040645ba03cc09d19b601e204ec07f01ba027477840afa24a1a14057409d81ba027403f815d0346424406a815502be038c7eb844f14b20a640b440d5813a05740d180dd02d60e0406a416ba12201fc7eb844f14b20a640af8169958e3bb20aec0dd02d505561b7916881c7202c1b5880681ab01fc74480d51df215840af40dd813a003c33a870702aa14cc34592f4813b003c04e827d04fe03340158c9081ab11fc14c845701aa176426040af8b960a4204ec07d00fe39940078fb300fa01fc8b08e6102be1584724407980fe01f472d400f81ba027403c8dcf00f6020403f8de9001e37e48a08a30801f020403c807b013a003c704816d02b9003e06e80e3013a01e46e7808100f61ce46fc808100f6373c79f8dc700fe37a4631800f243235b2007c0af010201ec2d085bb001e378a06ec0e3013a01e46e7808100f601fc6f480cd019605e203cc0e3013a05dc06e807b00fe316c03c8fbd210e0b7206ec09d1f6601ec03f8c5b01c619d40b4913b070203743c2868d0c4505a604e816d02d105de0718e3702ee2c4c0aa816d013a01f403d8dd282ef038c719416d813a05b40e481a882db038c83a416b80f601fc6f2416980f601fc6f68deb0d6a379a0aec6b51c0d038e03480e3013a17ec350921902ba060c3cc8079010201ec16e816d02d637e40b48e0882d71a8490c80e3013a0574299843502d505b603e807f105a2984475416b80f21a8490c815d030a19d43459223151d057603e807b00fe373c6e48d231c0a37546e686b50d6205740b4c60302d6215a0aec82d224a214a071c6a12432027403e807b00fe05a40ae816d1b9238140718dcc82db1a8490c816902ba0274040807b00fe060c7588de9162637e4071c0e3138a05ae1b5883082d301f403f882114c201a43f9415f9092057603e807f186201ca04ec08100fe027435f815f014205720b0c07d00fe30c20a6c07d00fe05320afc8930bda22620aec0e300fa01fc4e2814d90ae30c441840e3810201fc434409d8cea038c04e86ac824b0534071812482ab38cc7398fe881c7020403d807f0d4221c40aa8c5b01c6318a0aac87120661a84050909122ba0a0405b80cd1b010536360808100f601fc09288710e0e316c690901b254615ca092c069024905062ed85d51149038e73980e2810b02143f4809282771fe44384125889e3972068c9bb114e17443fe88ba810b03440428caf111a01f40408b4a81d716fc14840d1995e227a042c0850125033e2e28290813b01a4227409380d2200c6be8836810b01a422786a1109d020e19390d51212040c57a40779ee60472026c6790a2e353201cc0911445004e01c856f002605ec2e18f8a8073004c00d85d10a7e3dcc53f86bb0d0e1af40268ab8802705ec00989cb00ee37640c6803880ef004c4e585fb02f6015c03b8a4108aa43942b740778036015c0098c1d00ee02142a983f101060e048718551013a05ec23087db0bf63dcc53f85e101264c148c98f191b46101478b40938d1e3dac60e84d10cf24404927916501a10216009817b08c215ba03bc01b0fb6004c2fd867908d615ac00985fb08d605ec02b801b23ee15c46b986a30336004c2fd805709a219e402085e10d1e3ea40a640719f4e026201cc01b0fb640e2013d33b0a05004e60e817b00ae49fa002c4d109e6033c02b8fc7007213443188077004e006c0098f73070229fc6d18f19000a03bc4a78951080a404a002c38114fe3c646d181630009004e06784d109e2015c0428127004e006c33c8013239e0f4469b40138036361c01c84d109e2021409381150c62015c33c802d00e229341028a8f1e1a004a038c08500ae01c400f8273260501c6280805700e2032c7db407189a200e431881150036361c01684f101d63564432807101420b9c04940eb89a200e431881150036361c01684f100ae04947c686fd01d5049606784d1007218c408a801b1b0e00b440d84f100ae3e947cd80eb90aa0cbc3be40cf89a2015c7e380390c6201dc0428027003619e40aa90391ee6033c1c08a7f1e32368c202863b1e2d034600d84d10cf21a3c7d6831d03f224ea067c0ef16422e043028a8880ef01dc06881a8810b3f1c02b801b09a21f24350865f1f7602dc7f987452326140c1f6875719f5009e02b801b09a219e465780270cd60e0406780b6804f05ec7e38c1d0036134434583a9022a3f2c01c863100ae19e44198027149a08148be80130b7e03aa01cc4d10cf2021460e8125022a068c01c868b02f63fe41d48137005a2934354814c8073307409381a3022a04940428fc700ae006c268867902761a3c6a3803925d607b47d6831d03f2081454782a30bf24bb40bd4039803630740d1813b00723dcc1c0814114fe35020a0c085183a049408a8d470d1e049c0d1801b09a219e47d6831d03f24a1a01cc39720aa00e209dc13b010a015c0a08ea10bc1050609d80570bc2307409d8115024a3f1c00d916b010a015c2fc8f9f07a2087c0148f7319920b3c4a8892d074e))))) (q (q (q (ReplayFast.packedGroup 6 0x42e5c98add0bea435410482f30b920a7c167880d0445042636283228203435458a40efa53a2562076cb0d041e282a075c5110a0a2ef2073c0eb01ce172c59640e79ee62ccc84780e71662181c07687e901d503b607380b3166103ae7b98b3281cf172459685db1a722cca067c1b5055a039c2ff80ce803f095400f40e38cf23ea408685a5096102ce09c800a801f003c05940b5801e02d2070c00f04710376007833c81ab003c80340d3801e34ba068c00f19f9033e0078cf8802f003c00b40c9801e401201fc03f1a9902fe25f83e30492047479040af95a201ca055c15302ce00a204ed02f1451008e0118bfc8107270c83689e880fb141427340638b962eda029c5cb146901466e28bbc807f00fc63f40379346180c4d04029803a00dc4a880290ec6404c4a74037815e00a6014894f00fa245401b86c700a2252c2de82cf0afe183407687cb0bd501460348011005201f448a803700da0c1c2f986c7129e15ec0288f7f1fc63e0c46d820905ee4922028c94f00d20044014807d122a00dc0368307119a0c9446d90d51d0a0bdc104893d02460e9201bc94f00d200444a880c9006e252c78f86291022405446d849301c500de0648029129e1e9c1ed803700ba0dcc5f887cb22da170c4594037805201a4029402980d20374028895100d2004401b806d060e253c46d807d122a00a420e8c9906ca02dc2f8879d0105014601b894f003a1f2c0368069002200a420e893914c205cc74e82cf198a24f4291852907e6145a01bc07d122a00a401b805d00c63c34132809c806f00dc0508029083a207c1dc8a16806f007401b895112960a0c03e80291272253c0348011125a1d8c03183c300a202760858029083a01a43f6801080a315ec0c885e500da09c42ca845304221c043164037929601f448a82f70052107449c894f0d3624b405092492476207a014c03704ca253c02889510ba200a2028c03704ca253c4b28e9d00fe252a01bc07d122a00dc49c801d00a2082482f809d12960bbc1d2829d125a1d8c0458e76813b01f448a8f0d006d014601b805100fa3c3448a405180fa245401b894b05de253c49c80690022358449683270f0a040201bc94f0f96253c03480cf0f3a17bc2bf807e805325944a5401d80d2034404e80d501d6018c01488db00a20384080812f0e6600dc05f80c10156034c6c0801d1c4e387c13d82851c49038601488db013a03ac03180d5119a0a6c4964029813a03ac031893d125a035446680d100fa24543d381090052252c07085f512a2015c38480ee81c347bc3fc806d02ea0d6c65d88851f2e00ac8c540298bf2038400f91630cce0dec6f780288213035403480dd8022040432c810a81ab027403e89150d92035406e8cab09c2236c47a810909a610dc034801111b6253c03e89150f4e01b41838c9906ca09041ce410980d200444a7907102e6426c03640dd813a24b44a7807d122a24f406e8939099a4b247be40dd813a018c06a85d112a224b40bd83b907ae112c07740d581ba437406e807d122a253c03480110f4e035426984370a9e04240b9806d2136236c1738a3325f1042666380d5813a24b403180d50352022c22840d582e60274031893d00fa245436480d481bb037407c894b013a24b449c83c3021201f448a809d00d2037472f854b0eb63afc2b641099c4624f206ec94f013a24b40d3817301ba001449c80eb1eea24f2075c07d0f8a245206ec1a702e6253c034801111b6426c085409d81a201f448a80690022027497088db01d603744a540eb80fa2454068809d0d9219dc0f785f70cce13a427b409d8216027403486590021038e20e83b906690376411806c81a30824067c069025a0042057c5d1129624b42e482cf0bba35fc077409d80d203e460e8100812703e400640858bf62af2040d01526021ada03ec07d021501fe2e182ce80fb01a4008807d14e2233203ec36b00d2131c008407b9456256404789aa801f3dcc0074079825e19e48f4400f80d201e4007809d00fa01ec69a819e80f3027403c807f010225a43f1408180fe01e404087eb0bb6024a040c07f00f2024c8cb87d10b96341c148407f8102024c03d807f14e611340a0408180d2024c2ed8a730ffd003e007808500fa01ec3da87f314d620fa03cc0af010201e406880cf001601f403d819f01f214b427940cf967221fa040c0930d8201e4040807f01ba35d407580ce81bb01f4040888701ab438429540cf810201fc2f68d75019e21b2068c0af001e1f0c04986c100f2003c3df813b00fa02044b081370f7502be03c800f00fa02040578b4b0f7d02be4b48079010a01f40408b4b108501e60498079015e176c45a40af80f202740498085015e053406885cf12d2020403f89651099034603e807f01a230c442492af0fe503463f892af00e502be040807f1afa02bc4b28828815f01e46be85d1106101e603c809d12d2021403e808100fe2084429864912ca29841bb80e3109a04243f94079810201fc2f68078813b003c042807d00fe1ebc61887b480f3024c6b28892801f003c45b80d1001f0214092800f013a01e403e808100f637c473681a31fae0352007c09d0d1a01e4007808100fe02bc1b28eeb03fa3a3c1a5838d040645bc78440af80fa0204736808100fe02bc7388eea815f020478a409d80f2003c040807b00fe1f6c1c0809d015e) (ReplayFast.packedGroup 6 0x53c33b86570cea19e4355865b0006325c281823b1a7e073c62c829f1a323dcc14289f50782279a026c00d1a9a0ffc01a8d42807f353400386a70cea19e428b8213007d00d600386770cf247fa019c3ff0019001e019804d09fe35340068c33080619dc33c8065000e00d425b83e3193a013466981b301aa18cc6b782af02b6152c7de8d6308f6034405a8d0504a633b201ac0190d4e1aac01a864680cb353433c8675009a13fc0b785168067103c019404d8066103c0068c330cee1a9c33a86791a9a15c4201804d1a8602940b8403380ca00cc6214065806635ec003802f0032001c35386ab0c8e00cc2008aab1ad100ce0198007187e1a9c00c86ab0c8e177400680359556359a019cc33000e1014017c5dd001900262e6800c800f00bc37486dd0dc2030c01a810b00120254003801904c600342e680dd1a92189c6a980010556016433b86570cba19e433d80c7199a0b6c07082831a9e1e6c24b8c671a7e0d2c3a086e5192d00be06180350216002404a80070032098c00685cd01ba1a9c33c86ab0cf60194842802f006604cc3d1813081bb00640a7908525721ba436e820901ba19d433d800105560b6c092812d1a72284a096c6770cea1a648408b48824b19d4072cf73059d037602c80c785ae0b6437486dd0dc23524666862701c20d4c6a98d4f092e34fa003c0190186025402c8009001a042c01a86770cea19ec06f82630b9a35240008ccd05560374072814f000e031c34140e580324ae46a48ccd01ca19d433c8b5501ce244c5a6850f1fb904367b98b5481cb0aac02c80dd071a3f6433a86a70052076c2ba8c08800f0aac84286e90dba0b8c0038cbf1c69031e1418f73182a03940f28f011c69025604a80c3187e1a9c33a8575188630942b18f7318110256004800d0216030c61f85cd0c4e186462440099866030c04a80091ace35ea004c09507fa19dc33c83e3018600d4685810b0d560ea44798f4f243e319467885a1001102561fe810b006a19dc33c8401012a34141f188f3125e2aac2208c5719be344c15786272111025620080c7021610141fe86770cea178467a85a1080a10041fe92170e6a41f46b486770cf20f8c220809511e631a2085c0191a5500d60618d4904a6006461985b50cee19d42f083fd1a56339c01a86191aa5039633a8677182a19e4355867b238211746a1846f09d500d601a86750cf6189c06f82af0cee19e46678065041e1bac60a8bcd0d6619fc614900e81ab006461784031a61030e06a801901864d0a06dc22917b1035633b8675081e1782061c0c3018f350c33c892e818730cc207800d0806353204bcb170c062c5200cc01904c230ca00cc019012e051c66686751a9a058c053cf730051025e04b80190cae19741a740978032092c085401984ae042c1fc8019012e361c12040978216098404b814f01a9025e061810b0b9a098400c82fb05d61a9c086855b04ba339c6198097073633340c884cf0f3d025e35386750cf21aac33d812f01c9006608585c9003219d406380a701b6160404b40d584ba1684619800119ce423437085af20ae0ae46a940a78216173400682611a92029c61940c7818e042c00c80d50396071c12e85cd04c2049433a867b009a325c6738c33199a32cc2ad8157006a1cc4008854703262222092c00d0cee19e490492b3028a059c6a483f7186610047728d4281ab0b941c340c780323dcc33a8a7f1a7d006600c814b021619742d440198cae197400c82c1057e0d2a00cc0d50216197433a824b0b9a42a400c8c390099006633b86790d56036c2d180c70032130a086c6750099042e7b9867501aa186471f8d5281e3183407840fd9816180c60640f18c0e304206ac26101a9039642d8132800719e4001803e81ab30cc32185dd1a920034053c4051a99029602a8720812f0c3469f40918bf6028421a83c908d9019e1b585430a4e3f9c07e864d00ce0d72006c00d012e16fc04b858f00d2029c0488a1c812f029400685db104a03540538097021a42044e88abd171503560068069014e172c50e40a7814e029400685db11822092069c6850af21954726888906de454c1c880e50c2a184c0a880d2813b181c34286b90c521adc0e183170c560adc06a4097801a1a9404e9219104a17e4078806911d6180c2fd8a15012e029204ec09d01e201a45068a05134a0dac0858c6d104903c6092812d013a04ec00680f1025a050400685cb13a243ec4da41419fee083c86a860315b104ee84089be825b1a9400692190bf62094096813b16be2df42e58d5f24b504ee2bd800d0d4a486441285fb0276172c2d38b5c827700343529219104a04de30180978af6025a096c7e90019049605380a4821b172c006410b8bb60032053c5d500190276657800c80bf027404c400d9ee6003201cc36b098d003602f803912fa003456e8233098d00e656e80a7001b00340898038801b044c511800d21022752006cb93001a25f408588250226288c56e8e3b16de180c8f8801b1511003656e810b104a044c511800d13aa04345c9811da4ca01fa086c11d13a900365c9811314460c1c0858825021a0c8c86a80f9041200340918005017d048e2e18f0d0ea20b3a086c11314462b743648b93002a21dc4ea4015860e005464c410b821a2754034810b14450436034810d1445047641180a4821b1744052820f25e1)) (q (ReplayFast.packedGroup 6 0x35c00183490b520df48bb8345179e07fc26287b1208a266a06bcb0d01ba0c1c45480eb1336042c35080d6807f43bc55983f3059e1774586803f1829012607f8b49006a012207fc0dd071629dc58684c714e2266a070c99b01fe0382087c425021d042e6e28bce81d700d40348a4b161a29dc263403580d200d40858124806b03ac034803481d722a40488c2d01f203aa048c113012208ba01aca4b175a1364586810b17fa02cc60a82ef072e41541b290ed006a05cc04583af0a4902ce36380b2824b2c345fe89f5149622a418380ab182632641b28865072e327c120410f800a2f3a085c38b002b2d248fa8b4900d227d45258c13002a2c32055c0ab15661a1c1bb855b21f245cc02440ab8156252c081810b021d02ae2fe8a4b0cb203e40d68b51028e02aa085c0f9024e19645254103979e01a45dc8a4a81d7292c070c659161902ce2fa80b281bb01a4525405380a63e42049d0d50cb20824049400180024bb206cc0010bc502c600080b081af000434840d380020932068c0012321030e000833a816b00047d740b3800230aa047c0010c7d02260008f788107000488d407f800244d2036c0011f1d018e0008fe080a7000438c404d800219ca003c0011ee20f62001c007195e000c00385db1676023c59b807f001a1fa430e8b34800701a4001403583520d8415040038006001c0298003000e176c51c8ddb00060dac503401d8c0623aa001c003018e0132001c0070bb6001c2ef8007003a00d48cb806317c20134001800d1f8e01f45dd4063803a00d4026808300da0b641908209000e465c2ef800d011202cc2c8864f00c63d645ee406380c6001a059c00307720efc1e08b9712ae2772044c6070fbe0f0405940839f8e000a036c01d006a0e3c1b2833101f20c8c1818bec806b001c01a85db154100d600380b5006a2a6c00386070bbe04e40064035800e46642ed85cb0a7e2a846658a9c803b0074840804c803b001c01a801d213201b401a808300060014026801d0016040c06b8327078608240448b9e803b020c0018005000e00740618b631775030e5dc806c814b144c0064083806a0e2c0419151136d02561b5878280db000c01c806c809b0134001803915f1023e2e5800680ff177c003404d8baa001a01ac7e9000d00762ed80079ee6001c00e8ba1006a2fa4001807f0786013203fc03517d220445f9404d800a2ef201ac5d117ea007401a8ba0803b00745fa80a51602000c03f804d167901fe580807f15460ddc00e8bf500062fcc047830f13d5023e00086c70be61ab40508fd105ee414412f835680ff000400e8bf50be6000c03f86c70d5a023c4f580a105ee41444d9408f800201fc00e8bf517e61b1c2f986ad160209bc78f8a3b0a42346a03fcb01167a000c026c04d13d61a74047404d809a2c0200ec003003a2fa402e8095079e17dc1ed83d507722fcc30189eb0c4a2c04137807f0b8618643f2832d1a5101fe00680010c0601fc7c78b3d06d6326432686b8812b2fcc3018003003a2fa402e89eb012a15dc4208b00812b2c0400e8be90bee13dc104809480ff2f8c25080eb080d01966ed807e803b000c00e8064812b01a486a8a3a811f01a451d401d80762fca001c0d91ee6000c4c9801d14e22c02028c49d0019007603480951ee628ec8cb8a01003a030c001401d9ee601a42ed8a3b0ba23dcc00e85db17d2223c4c980510b3e4a3c5de81071d6600be1e0802e80a33dcc2ed8003154601442d0800e80a3000c2e88f7317d22a8c06982ce8007000c03480d0803b01447b980950fd20072030c3c1001901467b9808f00c20142047c003167a264c0ea91511601018606c8061012a000c00980d91ee6023c5f480dd01c203fc67b89ea811f037407080ff1ba2000c06c8f730ba22fd406e8b3d03aa038407f8061253e2e840d0808b011e27ac2fc8bf305460c8c13286510429038603480d901c1018606c806900c2038669e8a3a80c3053c06e8069076a03641fe8f7300c236145de40dd81b234f44c940d98fd20252063c0d3001d025606385db0129031e00180c71ee62cf2063d00b1ee62c0403480c7231a2552063cf7314e2264a04ac0c7012a2bfc0018b3b231a264204ac00300d20254068cac312de283c18386591b8a03e460e80e6812b031c068896b06d63dcc04a899281a3076406880d587220144250856681a307648a88f731601031e0348099000601cc59a8a711315030e51c85cb1a0e28d205ac5cb153902564c786030d721a142e5898c80a3177c0064003995e3dcc003800300d228ec4c98b01060e006c0284007800e2fd45808095014b17445f4409593d6013603488231475001e4f580691476001c5f48bf30b860b3c9328b00800f083c86a8b00800701a46578f7314762a8c0268be91f72000c0068057000d000e0018f73195e01345f4809517e6180c0ce8085174102566578f73009a2fa4032c069147642044f540079ee632bc0348007147501367b98caf0b860b3c0018aa3160200fe30391f0806b175c00683a700fd00662eb800c800732bc0018ffe800f264c5518e111779000e7b98007000632bc5f4801905ee17d46578bf30b92468430682ce803332bc7df4007995e3dcc2e88bf4800701a46578f73147500060038413000e01346a480d9007e003401a84811a86097c00c8d2b19ce001c12c800103ce) (q (ReplayFast.packedGroup 6 0x23c0b484ab0ad905a603487e9011e063a07ec0fd0645023e01a806d82aa1964059405b80b61fa417e861913e601b42fb86a50d92175c047406d9aaa01b2078cccb10e9016e3f482ef05fa0b4c03480e500b600544648ffb0215016e7fd80de806b1fa469a819300d247d40b4801902c600d42e8801520f601a402d80f082d3065c0c9810700ca34d403491f502d2006401a927b01ca208c0c241979a6a064c03491f511c63cd496682d301d606740cb8198833b064c0348d3523ea05a484d8018833305a401a828e83273a9407c81a7039220cc966818f8aa209020c6c0df00a20502042c4890109062e0a0807b00a237ca0c4cf2f0a4639ba0c3ceb10fb501e69278078830714fc03e417f87ae2bba0b1c01d02c5054e004805702a6037c636836b0249054e00481530ba200540c1807b028212ec0bf84530926382a0c1c00900ae054c0c180df05b232d42b741839bb2054e0a9812482ef020403e4153807e463404c400d8802003209fc4030019048e286800c81a7128400640c9880a0032062c5050019021628e8d8080071494001408189b2000a037c6a10005019e2ea81228057015409f4025804a00aa00fd1f50fc1004e65780c48013002406f812500de17d400c805b01ca004c00180d30012037c451806f0c22183c096836b0506054c04c9151071e074c06440138012037c451812d06d6004c04c864b00cd004e00480df1146007c00a801311c6171c409800c80df002406f88a3025a007c00a806f0006049400c836b0d72405432686bd0a4645d2037c0190012037c451812d003e0054092836b202a1ae420e81768013007c00a8625010a006400e800901ca1a143ef8187010201ba0bbc6bd0c9a14fc0bb835e8013060c00441878bf641920c1c625003a007c00a8019202a10740ce8811202605041dc8493066905f62e680e4810b006400f8003002a180c80a8423010a050200fc5d101be170c00f801901ca05040be92cf01321e5c3ad417d9dd2000a05dcc4f2541007e02e803f0032174400e817d003e04b40c1812501760dac8bc86b88307007c096805d01be417408c8cad007e029c945812482fb174406f801902fa048c096417d8ba209541c586cb03dd058e0b18019030600640b185c302f906162e180148307007485e80e482ff0efc006417da0f6005207ec307060a03f20bcc119024a015c684812c82ef05cc29a4175893600320b8c5d1002900f600c8f99002900ae015803c81e31724072401980d200640788b531c8223ac5388e3c81e30a3400c8b531c7a0dac078416d8b86039201acf73006905ae7b9920281b73dcc06d40159ee6005204bcf73012d03b67b980ec81df3dcc077411d9ee60472091cf73024501ee7b9807a817f3dcc05f40379ee600da038cf7300e102ee7b980ba808b3dcc022404f9ee6013a0b4cf7304d5059e7b9855682c73dcc89f41619ee6433a0afcf731bb901be7b9806e82bb3dcc124415b9ee625020abcf73237505567b9880482a73dcc40041519ee62b3a0a7cf73168905367b98b9c82933dcc4ed41419ee628aa09ecf73164d04ee7b98bb482733dcc43941339ee6268a098cf7312a504b67b98a12824b3dcc50541199ee6280a087cf7313cd042e7b989fe82133dcc4f841059ee6271a081cf7315d504067b989bc81ff3dcc58b40fd9ee629b2075cf7315e902ce7b9883881233dcc41a40899ee625d2032cf7312d9015e7b989aa807f3dcc4ac40299ee62f6a00ccf73007e000c58a8029134200645ec80890e7a2ae200cc01900ae0192044cf7300322c5401f8003005226840ba806511723f3c29f8e3b11d604f492a8fd7043a395c63a4029851a3dcc01f8003003247d46038e130112306c58a920f1572196404980f91766127c082811924660cc4014408991460062032cf73007e024460380650d8e00340018019029226a40448d2d17b102468fa801880cb3dcc58a811311d60c1c0328091180e477408440919ee6019458a803f0ab603aa032cf731836003401f801923ea301c70984a10aca36840028bd8807f3dcc032803f00d203f4475403f9ee62c5400c88b9007e024400c809311d500fe7b980190166306c03291f5180e2f6458a8bb3093e01a447580ff0116114c73b80150bae00fa07fce69035901967b98019162a006c3bd8ab880333dcc03488eb13fa006400a820f020100667b985d1183600641b28064803349142e88f73180e306c2e182cf0c3a006207ec6c50cb22c52078cf73098e2c52075cf73180e000c60d800d094226840ba920f157201a447584c503ae2f64014857d01ee3e4c73740e19ee62ae43018aba81bb3dcc4ff860313f9007600e80de81af43dc00140ab81e203f204dc535000501f628f8002809301f4006403f877a003201ac26b013644fc08385890d89008e6438f52802b008c07f801480472c3406e8023005200fc07f8b4900920374011802917fa00d408780028093008c0148bfd161a03fc5a48103009200d405592b70e3e003428981248093037401180e1005100fe440899a804700fc55980490046000c4cd8b0d01ba035c7348c3c81af03745868e3b179d00fe06b8b0d01ba0c1c01f80eb1336042c0758555069900fe07f8b49007e22a4096834501620df41cd412da56e00345fe80ff169207fc092d07f164a305206bc0ff1692051c01f8bfd161a) (ReplayFast.packedGroup 6 0x180c420404180324994072403f8032009c06e803d00760414034805705a2013c0408649083a060c35e403b804e00f401d8101012e3fdc0a8403b80ba005401e803b003100f6013811b004e043401c80fe805f01a40924027804e17440cc402780d200bc0968151004e00bc020810501ce00f401f813c808300bc034812d00820542025c12d01ce022471d8150805f01a401780eb11c6025408780418ba2064a01fc3c302e100f61dc805d096605a2017c5d1005e0052015ce3b0265009e0ab8658804b175c02840238b9a0312010c5c30bae0574003401b8a7e026a003d01101c9001619080148007042c0698108800305ec00083b9033230740bd859d0ba23e7c00183030002008400d80f9000e46f429f832300d2046465f812c80070084936817b07a2008c0d78025000600040bd801b01f249b400384d1215a01a4013818d0a7e222401f400380360004001802b014d000e00080070042008c0728685000a0484001800101f2001c07e402580020084003800524da12fc0ae802301ca03e4034868513e618640388f5f00063aac444855f01e1008e0038187253100860008023014e05ec9368113000a006c07c803d004a46f4020888501ee0082020c01b0002008c0b780a6804b000400d8023014e05bc000801b24da008c053882f02f60f44088811f00823eac1fc8259004a081a020d26d000200f40ae84bf02f61344013926d105e13446a584fd009900f68669263087a05ba011c01f000249b4089800502ba03e40038071014a3a54077400580023f1c0538005000e006401180410ba2049c07c803d02f10106000926d0ba2008c0028007011a49bc0ae84bf1f8e029c00d802b9c863cb40ac8e908047007c00085d1000e00aa010c17f02ba065c0778e6f032a3a4200dc001004205ec1ed83e10656006c7e385d1004617e4174802d8b860096132818a80470004010817b07b60f842e88007033603a457d83d124da134401180c11fe640ec068804b0cfa27cc2a6830d0d71008e00085d102f60f6c1f080210656006c7e38165000e066c0748afb07a200b41dc926d0046081c85982d3057a0c043f3815d0c5e04ec08587d90265008e00083db07c2006c0b28007033603a457d83d1005a49b412389f30c3202b428080d08037001c074916b206204ac05e801a80431744268817b07b60f84003819b01d20f44016866b0cca2bec01090311f8e009400080230fce00ae18685c3011d00962fc80d880470004936817b07b605740bf800703360f841e880e915f600848188fc72056170c4f98619031602a470682891d810086332866b09a202f406581cb038a051403c801b800a1f82001c12d0312425c0a94001983a17542ef817b24fe134427880070d1600042ef80030a0640c406585cb1f11000e1f885df10c500063f485db0b96006c141811109a229ec2ef80690d1632bc0038001004a05ec2fd83830f5605140b280411142079410b8c950d460bc4151829f00c603cc7959165189611c409a800309fe2aac010802b0046014c73e8e751ca63a042b08086804702e40118c011eb5014e02c85231d5a3d8c7a48f071dce385415b89ce80571fdc6db4021805600846c78d911b16158c043402180b203240108e591cc239ec73f8e150562273a015c02b00b2032401080530a463d847a28f050bca06ea029c0b91eaa1d547ab402b80561fdc05c8c85180236ea015cdb50a4636f2000c5df023e01a42ea868b000e2284351800102f5006e2ef80f900d2175434588a10bb61fa42e586a302f60ee401580530606006c2cb80ab0c52034c0288ba2805700ac26880690baa1a2c45086a301c61aa42e587e90bb6044453d85df004a1eac1c1804102ca018c131402b91421aa42e584d114f601a42ef8fa30056009490f402b8b961a2c2ed82d3114205ec1dc86a300d2177c07c85d500a60c0c00d8597015618aa00dc59706462922009c0af0cb2017a003c0070baa001c0bd83db07ae004c349801b003e2c94015817f02ba3bb46a5816706ce1664041402b8916080c13f40139ed6004c60e40219d523a8c2918e50802700840038f9f0036001c01580690256174407c801302f64c5c1e8805500da317a02ac6a50d46314403f4013803600ac053801300d2067401e812d0132037c0ed80a5212900f632c810100e605441c980fe8057307426880070afa12347cf802b00de021427880b70752073c97e402b8026001c0a3882f09a21a4c026830301f201a4396832302a9004e2eb800780d2307401e817b002600ac419803d000e1a8c40a4007983a00f40bd80130056134400d8055022a32bc34980070bbe49fc1e68041225621ac122814b1c0645041c282c11cd5004e00988a1081602c20cec1410cb2040a0ccc019102200520cbc15d097e37ca0c9c8230029062e0c580e4831f031494d418b803227cc85e418982320dbc096415b80d204b2070c0150b86175c0728051202102a6085815b0c51023e07289f31fdd01ee034800880b70624792403f81c233a435b401fa59a01a43f480350d920b4c17e82ef05f60bac0478ea500b6015c06f801f015200fc03d828f033e05cc0c587bd06b204920c5c0a902aa073c44884ad0315007e034815505f6007c0e4818e80b71fa4177805b006a19642e1801519ee0402047c6c9240e023a0b4c0610029023e17580690fd2)))) (q (q (ReplayFast.packedGroup 5 0x141918003001200d40b5400580060c7c002885b0cb1001600f8017000a0074087401f800a005c0018e3b0262007632c90d501f2083c6108015000f034c0034005802e00142fd801d002a007c2e680e50c02006200fc015002e1894069804901b618a200ec0170b86175c07280d32021001600b855b0c4a008400a80090506005c1c58005029a04e4024809d02f9001600b8015093e18a400b862513e6036c2e680488007005c004800323ea001403980b301d6007402e85f9044e3624012809f003e4a6c2b280810a7e01f406b85d70175007e28480c5014e43bc25e401d80060014075800923ea01cc00b8015003a040c012901101ca008c2b2853f003e150c20e8176803f0f0c36d401d8006002417785fb0142413c1cb40058006024c1bf8005000600248fa82ef003a01d482a8506803b005c31280a71116002c06d925b0299001600180170c4a00248fa801d002a0bbc141838b000a01dc0ae862f041a20441a382cb072d0076004801700ce0062001c009003e007400380190052009c00b8625003a047400140078b86001c00b4029804e005c0c880eb020201cc04880c501a615a42b2818f0a7e1514040807d083a006430186490bda18b406782852125009e2eb801c804b01cc24f8102803b0014004801f002a083c08080170c4a043c084888b014e0124877804501ba47c200dc01f0011005e00b8b250011005e08d80ff005200ac07f801b002e024c08d4017802e005407f806901be058486a4017803601742e180e5002e006200dc13b0052006400d80151ac200740348160803b007400d800923ea173405f401d82760064014801b002a3584104800901ca27cc04790bd05de0d9413291cb1365006e00c8009003600b4786401b82da005e085927b04de03fa004c0270012005c08d815f0cb203fa00bc009002e01a40254017804e00240128017003601a400e401b805e00241b586bd0a7e01a40a940178032006c3018107064e00dc1b583710122371475e80fb061222bc32880430bd20e8c7c0801720d6456455f864d14d6060435b40378d7219346e2401b8032019401b836b22460b4432486bd02e6107400d402581d601a407380091e6a29c4471400980d2006401f8009004a050401c8102804b009400a81370079009601e8603007e00ec00480250282040c0a483070bf2440c1328ea70c55009630180250c5100fe004803d01ce04f400c8603007e18a4824849300a2053c2b785c10a7e337201fc69b002900ee01d8009027a00f40ad815121aa083c070403b8032416401e400980d200ec01f8093001100fe00c803b007a00fc020804d0af60612026c03b007a) (ReplayFast.packedGroup 4 0x3692006cf23001a36aa01ec09901a6293a01dc4cb02ea034c4c04017802e2b3201cc0170145000e8cb8002806f3a6c0014035902a000a017c8a1000500b600b8b408057005c1c04029802e2cfa013c0171699009600b8a7c8043005c5a1401180c21f7a004c0030bbe000c2e580031e5a00446a580010ff600846d4813f1e423e24065848d0d1605dc02d802509ba050c07a8008804b000c45086a923c2456c2358a108043000c00080110bb601ac2ea80250e6e009c0108f20804f123c3104025800603347c485d51e421864010cf31015601840944011802201a40008021006236a2010c003000e3cb4010813f1e423e24555848d0fd2176c7988f2f1d22157c3444011802e3a447968069004200440118001025e045c71680c51b81008e3f480028043000c00c80010fd23cb400fc123014a002a00ec003003a1fa4005401d800a005c07381d9003a005c073915115e5007600b800301ce076406a401b8baa000a00cc5df0005005e6578002802b40b425f4009818602d41c140078b96000a002c5db000700040348003002e18940b1807b0007002400380050202006c00b80eb00320bbc03380150006422c1048265053a0e940458103004a39da003c0070007001407580031b720192003c005003601cc00b831f01da175c0034005860e)) (q (ReplayFast.packedGroup 3 0x3c553401380260076001802a8027004c00c801b000e001400e8f890c3202ac7a580331e79007600980230926006c002848f091a3a642138bfa8027004c0018493005626b2009c0010032008c0098005000601a404c8021018e2aa2009c0d30022002a006c02701a600b2001c01b0002000c90980070032124c00d80350d52000c00083e30ff611aa001c0130662000400c8005006a000c2498069001a00dc0188809083e00ec02f801f0ca60072009c019000e0fd40008069002645ec8e6800c802703e400180010032001c1fa801b000a00d4354849300d247142cf8047194a0ec439084670025003600680330192) (q (ReplayFast.packedGroup 2 0x8c00384810ff60052000c01b000e001400180010032008c007800d0026002c00b80110051005e1b780111549004e00c80d3000a000c0078013002e0092009c01901a60014001800f0002006c1b78ab100922a5a006c00d0072034c1b78ab4801f008c03480190006124c0038005002600f4006801d135a) (ReplayFast.packedGroup 0 0x19000200240038f8b005e1aa400280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34244 : (runProg 6 (evenMask 217) (s34244,get4 s34244 0) p34244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h92 h93 h94 h99 h107 h108 h110 h116 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s34244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4305,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z5319,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,Z5844,Z1831,Z1831⟩,⟨Z2826,Z7010,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4624,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5444,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z6132 u28 28) u92 92),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3020 57),(R Z7392 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z453,(R Z4818 u93 93),Z453,Z453⟩,⟨Z1232,(R Z5564 u93 93),Z1232,Z1232⟩,⟨(R u107 (R u99 Z2235 99) 107),(R (R Z6412 u28 28) u92 92),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3388,(R Z7674 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z625,Z5009,Z625,Z625⟩,⟨(R (R Z1601 u93 93) u127 127),Z5691,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2521 57),(R Z6692 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4371 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,Z5360,Z899,Z899⟩,⟨Z1876,Z5964,Z1876,Z1876⟩,⟨(R Z2876 u127 127),(R (R Z7097 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z293,Z4675,Z293,Z293⟩,⟨(R Z1126 u94 94),Z5485,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,Z6216,Z2047,Z2047⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7462 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z482,(R Z4845 u117 117),Z482,Z482⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5596,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2308,Z6472,Z2308,Z2308⟩,⟨Z3447,(R (R Z7743 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5052 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1659,Z5730,Z1659,Z1659⟩,⟨Z2613,Z6823,Z2613,Z2613⟩,Z3997⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z5399 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R u116 Z2921 116),(R (R Z7251 u28 28) u92 92),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4739,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5511 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2078,Z6284,Z2078,Z2078⟩,⟨(R u126 Z3302 126),Z7560,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4884,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5633,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2403,(R (R Z6536 u28 28) u92 92),Z2403,Z2403⟩,⟨Z3521,Z7786,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),Z5237,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,Z5769,Z1726,Z1726⟩,⟨(R u116 Z2695 116),Z6892,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z4092⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4487,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5423 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1963,Z6068,Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z7338,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4787,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u8 8),(R Z5534 u93 93),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u121 Z2128 121),Z6352,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z7619 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z561,Z4958,Z561,Z561⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5661,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2463,Z6600,Z2463,Z2463⟩,⟨Z3641,Z7847,Z3641,Z3641⟩⟩,⟨⟨(R Z782 u8 8),Z5271,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1758,Z5820,Z1758,Z1758⟩,⟨(R u116 Z2713 116),(R (R Z6961 u28 28) u92 92),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4316 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5333 u93 93),Z864,Z864⟩,⟨(R u99 Z1845 99),Z5850,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2831,Z7026,Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z5452,Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6168,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z7425 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z461,(R Z4824 u93 93),Z461,Z461⟩,⟨(R u57 Z1244 57),(R Z5570 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2255,Z6428,Z2255,Z2255⟩,⟨Z3415,(R (R Z7691 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨Z647,Z5019,Z647,Z647⟩,⟨(R (R Z1605 u93 93) u127 127),Z5696,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),(R (R Z6754 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4399 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),Z5370,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,Z5976,Z1893,Z1893⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z7128 u28 28) u92 92),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z297,Z4688,Z297,Z297⟩,⟨(R u7 Z1132 7),Z5491,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u8 8),(R Z6236 u80 80),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u126 Z3201 126),(R Z7480 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z486,Z4853,Z486,Z486⟩,⟨Z1322,Z5610,Z1322,Z1322⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6492,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3472,(R (R Z7756 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5204 u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5738,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z6843 u28 28) u92 92),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),Z5405,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,Z6026,Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7295 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4746,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5516 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2082,(R Z6304 u80 80),Z2082,Z2082⟩,⟨(R u126 Z3306 126),Z7582,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4890 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1388 u92 92),Z5641,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2423 u43 43),(R (R Z6550 u28 28) u92 92),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3545,(R Z7791 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z746 71),Z5247,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,Z5774,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6920,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4531,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1025,(R (R Z5427 u93 93) u117 117),Z1025,Z1025⟩,⟨(R Z1972 u110 110),(R Z6086 u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2959 121),Z7347,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4794,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R Z5539 u93 93),Z1212,Z1212⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6364 u28 28) u92 92),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3357,Z7637,Z3357,Z3357⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4968 u93 93),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1555,Z5667,Z1555,Z1555⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6614 u108 108),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3689⟩,⟨⟨(R u1 Z817 1),Z5285,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,Z5826,Z1762,Z1762⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6976,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R Z5348 u117 117),Z884,Z884⟩,⟨(R u99 Z1851 99),(R Z5857 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u63 Z2840 63),(R (R Z7058 u28 28) u92 92),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z268 u8 8),Z4655,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5466,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),Z6184,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R (R (R Z7448 u28 28) u80 80) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z470,Z4832,Z470,Z470⟩,⟨(R u57 Z1254 57),(R Z5579 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2259,Z6440,Z2259,Z2259⟩,⟨Z3425,Z7699,Z3425,Z3425⟩⟩,⟨⟨Z652,Z5033,Z652,Z652⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5702 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6774,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4411 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R Z5378 u117 117),Z908,Z908⟩,⟨Z1898,Z5988,Z1898,Z1898⟩,⟨(R u116 Z2905 116),Z7176,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4703,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),Z5496,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z6252,Z2067,Z2067⟩,⟨(R u63 Z3229 63),Z7495,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z490,Z4861,Z490,Z490⟩,⟨(R (R Z1340 u92 92) u94 94),Z5614,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2336,Z6502,Z2336,Z2336⟩,⟨Z3491,(R (R Z7762 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),Z5220,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5745,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 Z2646 116),(R Z6852 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4453 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),Z5410,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6040,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),(R Z7302 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4770 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R Z5521 u93 93),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6316 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3319,(R (R Z7592 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z547,Z4901,Z547,Z547⟩,⟨(R Z1392 u92 92),(R Z5647 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u107 Z2432 107),(R (R Z6560 u28 28) u92 92),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3550,(R Z7808 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z761,Z5253,Z761,Z761⟩,⟨Z1746,(R Z5779 u117 117),Z1746,Z1746⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6928 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4195⟩⟩,⟨⟨⟨Z185,Z4543,Z185,Z185⟩,⟨Z1038,Z5433,Z1038,Z1038⟩,⟨Z1977,Z6104,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4799 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),(R Z5546 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6382,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3375,(R (R Z7649 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),Z4985,(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨(R u63 Z1562 63),Z5681,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6628,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3694⟩,⟨⟨(R u1 Z828 1),Z5296,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5832 u117 117),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u126 Z2809 126),(R (R Z6995 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4356 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),Z5356,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 Z1860 116),Z5866,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7073 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z287,Z4663,Z287,Z287⟩,⟨Z1112,Z5471,Z1112,Z1112⟩,⟨Z2036,(R (R Z6196 u28 28) u92 92),Z2036,Z2036⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7456 u80 80),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z478,Z4839,Z478,Z478⟩,⟨(R u121 Z1276 121),Z5588,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u43 43),(R (R Z6454 u28 28) u92 92),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3441,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z663,Z5040,Z663,Z663⟩,⟨(R (R Z1654 u92 92) u94 94),Z5710,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u116 Z2589 116),Z6810,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4416 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5394,Z917,Z917⟩,⟨Z1919,Z5998,Z1919,Z1919⟩,⟨Z2914,(R (R Z7217 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4716 u117 117),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u7 Z1148 7),(R Z5504 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z6264,Z2071,Z2071⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7535 u108 108),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z514,Z4866,Z514,Z514⟩,⟨Z1358,(R Z5628 u117 117),Z1358,Z1358⟩,⟨(R Z2345 u110 110),(R Z6520 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3503,Z7771,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z5228 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z5764 u117 117),Z1712,Z1712⟩,⟨(R u99 Z2656 99),Z6871,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z4076⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4460,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5418 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1956,Z6052,Z1956,Z1956⟩,⟨(R u121 Z2950 121),Z7327,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4777,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1197,(R (R Z5528 u93 93) u117 117),Z1197,Z1197⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6336 u80 80) u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3323,Z7597,Z3323,Z3323⟩⟩,⟨⟨Z553,Z4950,Z553,Z553⟩,⟨Z1461,Z5656,Z1461,Z1461⟩,⟨(R Z2451 u127 127),Z6580,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3632,(R Z7837 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z774,Z5262,Z774,Z774⟩,⟨Z1753,(R Z5784 u117 117),Z1753,Z1753⟩,⟨(R u116 Z2709 116),(R Z6937 u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z4208⟩⟩,⟨⟨⟨Z194,(R Z4576 u117 117),Z194,Z194⟩,⟨Z1049,Z5438,Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z6120,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7369,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,Z4811,Z440,Z440⟩,⟨Z1224,(R Z5560 u93 93),Z1224,Z1224⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6400,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3382,Z7655,Z3382,Z3382⟩⟩,⟨⟨Z618,Z4995,Z618,Z618⟩,⟨(R u63 Z1571 63),Z5687,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2509 57),Z6672,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3727⟩,⟨⟨(R u65 Z845 65),Z5305,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5839 u117 117),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u126 Z2816 126),Z7003,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4307,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z5325,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z5845,Z1833,Z1833⟩,⟨(R u63 Z2827 63),(R Z7012 u108 108),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4631,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z5447,Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z6136,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R (R (R Z7413 u28 28) u80 80) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z456,(R Z4819 u93 93),Z456,Z456⟩,⟨Z1235,(R Z5566 u93 93),Z1235,Z1235⟩,⟨(R (R u107 Z2238 107) u108 108),Z6416,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3390,(R Z7678 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z629,Z5010,Z629,Z629⟩,⟨(R (R Z1602 u93 93) u127 127),Z5693,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6700 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4372 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z5361,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,Z5968,Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),Z7101,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R Z4679 u117 117),Z294,Z294⟩,⟨(R Z1127 u94 94),Z5486,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2052 u8 8),(R Z6220 u108 108),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 Z3195 126),(R Z7474 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z483,Z4846,Z483,Z483⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5598,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,Z6476,Z2310,Z2310⟩,⟨Z3469,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z683,Z5054,Z683,Z683⟩,⟨(R u1 Z1666 1),Z5732,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,(R (R Z6839 u28 28) u92 92),Z2626,Z2626⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4439,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z5400,Z943,Z943⟩,⟨Z1925,(R Z6014 u108 108),Z1925,Z1925⟩,⟨(R u116 Z2923 116),(R (R Z7252 u28 28) u92 92),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4741,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5513 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2079,Z6292,Z2079,Z2079⟩,⟨(R u126 Z3303 126),(R (R Z7568 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4885 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1379,Z5635,Z1379,Z1379⟩,⟨(R u63 Z2404 63),(R (R Z6538 u28 28) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3522,(R Z7787 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),Z5239,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5770 u117 117),Z1729,Z1729⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6897 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4095⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4495,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5424 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1966,Z6080,Z1966,Z1966⟩,⟨(R u121 Z2956 121),(R Z7339 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4789,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z5535 u93 93),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2136,Z6356,Z2136,Z2136⟩,⟨Z3352,Z7620,Z3352,Z3352⟩⟩,⟨⟨Z564,Z4961,Z564,Z564⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5664,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2472,Z6606,Z2472,Z2472⟩,⟨Z3661,(R Z7850 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R Z783 u8 8),Z5272,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1759,Z5821,Z1759,Z1759⟩,⟨Z2731,Z6965,Z2731,Z2731⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z869,(R Z5338 u93 93),Z869,Z869⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5853 u117 117),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u63 Z2833 63),(R Z7027 u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z247,Z4640,Z247,Z247⟩,⟨Z1088,Z5454,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6172,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7428 u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z462,Z4826,Z462,Z462⟩,⟨(R u57 Z1245 57),(R Z5574 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2256,Z6430,Z2256,Z2256⟩,⟨Z3417,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z649 u93 93),Z5029,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1606,(R Z5698 u117 117),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z6764 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4405 u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5371,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1894,Z5980,Z1894,Z1894⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z7131 u28 28) u92 92),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z298,(R Z4693 u117 117),Z298,Z298⟩,⟨(R u7 Z1135 7),Z5492,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,Z6240,Z2058,Z2058⟩,⟨(R u126 Z3204 126),(R Z7482 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z487,Z4856,Z487,Z487⟩,⟨(R (R Z1336 u92 92) u94 94),Z5611,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6494 u28 28) u92 92),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3475,(R (R Z7758 u28 28) u92 92),Z3475,Z3475⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5206,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5739 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u99 Z2642 99) 116),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4444,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),Z5406,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6028,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),(R (R (R Z7297 u28 28) u80 80) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4747 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z6308 u80 80),Z2083,Z2083⟩,⟨(R Z3315 u127 127),(R (R Z7588 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u107 Z538 107),Z4892,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1389 u92 92),(R Z5643 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u107 Z2428 107),(R (R Z6552 u28 28) u92 92),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3546,(R Z7793 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),Z5248,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,(R Z5775 u117 117),Z1740,Z1740⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6922 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4112⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4535,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1027,(R Z5428 u93 93),Z1027,Z1027⟩,⟨(R Z1974 u110 110),(R Z6088 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2960 121),(R (R Z7353 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4795 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R Z5540 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6368,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3359,(R (R Z7646 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),(R Z4971 u93 93),(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨(R u63 Z1557 63),(R Z5668 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2488,(R Z6616 u108 108),Z2488,Z2488⟩,Z3690⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R Z5828 u117 117),Z1763,Z1763⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6979,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4332,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),Z5350,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z5858 u117 117),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u63 Z2842 63),Z7059,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4659 u117 117),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1103,Z5467,Z1103,Z1103⟩,⟨Z2030,Z6188,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R (R (R Z7449 u28 28) u80 80) u92 92) u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z472,Z4835,Z472,Z472⟩,⟨(R u121 Z1265 121),(R (R Z5581 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2260,Z6446,Z2260,Z2260⟩,⟨Z3427,(R (R Z7733 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z653,Z5034,Z653,Z653⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5703 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R Z6783 u28 28) u80 80) u92 92),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4412 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,Z5380,Z909,Z909⟩,⟨Z1899,(R (R Z5990 u28 28) u92 92),Z1899,Z1899⟩,⟨(R u116 Z2910 116),(R (R Z7178 u28 28) u92 92),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4709 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5497,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2068,(R (R Z6254 u28 28) u92 92),Z2068,Z2068⟩,⟨(R u63 Z3230 63),(R (R Z7525 u28 28) u92 92),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z491,Z4862,Z491,Z491⟩,⟨Z1341,Z5615,Z1341,Z1341⟩,⟨Z2339,Z6504,Z2339,Z2339⟩,⟨Z3498,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R Z5222 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5748 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6855,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z4069⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4455 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5412 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6044 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R (R Z7303 u80 80) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4772,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5524 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z6318 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3320,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z548,Z4935,Z548,Z548⟩,⟨Z1393,(R Z5648 u117 117),Z1393,Z1393⟩,⟨(R u107 Z2434 107),(R (R Z6566 u28 28) u92 92),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3609,(R Z7833 u108 108),Z3609,Z3609⟩⟩,⟨⟨Z768,Z5255,Z768,Z768⟩,⟨Z1749,Z5780,Z1749,Z1749⟩,⟨(R u116 Z2706 116),Z6929,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4196⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4545,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1044,Z5435,Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6108,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),Z7364,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4800,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),(R Z5548 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6384,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3376,(R (R Z7651 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z599,(R Z4987 u117 117),Z599,Z599⟩,⟨Z1564,(R Z5683 u117 117),Z1564,Z1564⟩,⟨(R (R Z2504 u80 80) u110 110),Z6656,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3696⟩,⟨⟨(R u1 Z830 1),Z5300,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5833 u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u126 Z2812 126),(R (R Z6996 u28 28) u92 92),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4360,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z5357,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u116 Z1863 116),(R Z5869 u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7076 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z288,Z4664,Z288,Z288⟩,⟨Z1114,Z5481,Z1114,Z1114⟩,⟨Z2041,Z6200,Z2041,Z2041⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7457 u80 80) u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z479,Z4842,Z479,Z479⟩,⟨(R u121 Z1277 121),Z5591,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2267 u43 43),(R (R Z6456 u28 28) u92 92),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3443,(R (R Z7738 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5045,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R Z5713 u117 117),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨Z2596,Z6812,Z2596,Z2596⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4421,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),Z5395,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u117 117),Z6006,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2916 116),(R (R Z7228 u28 28) u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4723,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5506,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2073,Z6272,Z2073,Z2073⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7538,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z515 u43 43),Z4877,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1359,Z5629,Z1359,Z1359⟩,⟨(R Z2346 u110 110),Z6524,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3505,(R Z7772 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5231 u93 93) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,Z5765,Z1718,Z1718⟩,⟨(R u99 Z2658 99),Z6873,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4464,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5419 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1957,Z6056,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R (R Z7333 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4782,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5529 u93 93),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6340 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩,⟨⟨Z555,(R Z4952 u93 93),Z555,Z555⟩,⟨Z1464,Z5657,Z1464,Z1464⟩,⟨Z2454,Z6584,Z2454,Z2454⟩,⟨Z3633,(R Z7839 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z777,Z5266,Z777,Z777⟩,⟨Z1755,Z5786,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6940 u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4212⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4577,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5439 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z6124,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7383,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z446,(R Z4813 u93 93),Z446,Z446⟩,⟨(R u84 Z1225 84),(R Z5561 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6404,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3384,(R Z7656 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z4998 u117 117),Z620,Z620⟩,⟨Z1574,Z5688,Z1574,Z1574⟩,⟨(R u57 Z2512 57),(R Z6674 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3729⟩,⟨⟨(R u65 Z847 65),(R Z5307 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5840,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u126 Z2818 126),Z7004,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5328 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R Z5847 u117 117),Z1836,Z1836⟩,⟨Z2829,(R Z7023 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4633 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5448,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6148,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7417 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z458,(R Z4821 u93 93),Z458,Z458⟩,⟨(R u57 Z1239 57),(R Z5567 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,Z6418,Z2253,Z2253⟩,⟨Z3412,Z7679,Z3412,Z3412⟩⟩,⟨⟨Z632,Z5013,Z632,Z632⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5694 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6708,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4392 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),Z5366,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1885,(R Z5970 u80 80),Z1885,Z1885⟩,⟨Z2878,Z7112,Z2878,Z2878⟩⟩,⟨⟨Z295,Z4683,Z295,Z295⟩,⟨(R Z1128 u94 94),Z5488,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2053 u8 8),Z6224,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u126 Z3197 126),(R (R Z7475 u80 80) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z484,Z4847,Z484,Z484⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5601,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2313,(R Z6480 u108 108),Z2313,Z2313⟩,⟨Z3470,(R (R Z7754 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5196,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1677 1),Z5733,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2631,(R (R Z6840 u28 28) u92 92),Z2631,Z2631⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4440,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),Z5401,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,(R Z6016 u108 108),Z1928,Z1928⟩,⟨Z2924,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z325 71),Z4744,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5514 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2080,(R Z6296 u80 80),Z2080,Z2080⟩,⟨(R u126 Z3304 126),Z7572,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4886,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1381,Z5636,Z1381,Z1381⟩,⟨(R u63 Z2409 63),(R (R Z6546 u28 28) u92 92),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3524,Z7788,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z5243 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,Z5771,Z1734,Z1734⟩,⟨(R u116 Z2697 116),Z6901,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4096⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4500 u117 117),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1023,(R Z5425 u93 93),Z1023,Z1023⟩,⟨Z1969,Z6082,Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z7340,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4791,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1209 84),(R Z5536 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2151,Z6360,Z2151,Z2151⟩,⟨Z3353,(R Z7623 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z574,(R Z4962 u117 117),Z574,Z574⟩,⟨Z1553,Z5665,Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6608,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3663⟩,⟨⟨Z811,Z5274,Z811,Z811⟩,⟨Z1760,Z5823,Z1760,Z1760⟩,⟨Z2735,(R (R Z6972 u28 28) u92 92),Z2735,Z2735⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4320,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,Z5340,Z873,Z873⟩,⟨(R u99 Z1848 99),Z5854,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u63 Z2836 63),Z7030,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z264,Z4643,Z264,Z264⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5458,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6176 u80 80),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3048 121),(R (R (R Z7444 u28 28) u80 80) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z464,Z4828,Z464,Z464⟩,⟨(R u57 Z1248 57),(R Z5575 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2257,Z6432,Z2257,Z2257⟩,⟨Z3422,(R (R Z7696 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R Z650 u93 93),Z5031,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1614,Z5699,Z1614,Z1614⟩,⟨(R Z2556 u117 117),(R (R Z6769 u28 28) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4407 u93 93) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z906 84),Z5374,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1895,Z5984,Z1895,Z1895⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7132 u28 28) u92 92),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4695 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z5494,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,Z6244,Z2061,Z2061⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7483 u80 80) u108 108),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z488,Z4857,Z488,Z488⟩,⟨(R (R Z1337 u92 92) u94 94),Z5612,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6496 u28 28) u92 92),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3488,(R (R (R Z7759 u28 28) u92 92) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5210,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),(R (R Z6845 u28 28) u92 92),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4447,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u67 67),(R Z5408 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1946 u46 46) u166 166),Z6032,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u57 Z2941 57),(R Z7298 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4749,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5518 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R (R (R Z6310 u28 28) u80 80) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R (R Z7589 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z540 u67 67),Z4896,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1390 u92 92),Z5644,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2429,(R (R (R Z6554 u28 28) u92 92) u108 108),Z2429,Z2429⟩,⟨Z3547,Z7795,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z749 71),Z5251,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z5776,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6923,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4116⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4539 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1028,(R Z5429 u93 93),Z1028,Z1028⟩,⟨(R Z1975 u110 110),Z6092,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2961 121),(R (R Z7356 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4796,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1217,(R Z5544 u93 93),Z1217,Z1217⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6370,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R (R Z7647 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4977 u93 93),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1558,Z5669,Z1558,Z1558⟩,⟨(R (R Z2501 u108 108) u110 110),Z6620,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3691⟩,⟨⟨(R u1 Z825 1),Z5292,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1764,Z5829,Z1764,Z1764⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6981,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4340,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),Z5352,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u116 Z1856 116),Z5860,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u63 Z2843 63),(R Z7064 u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4660 u117 117),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1105,Z5468,Z1105,Z1105⟩,⟨Z2032,Z6192,Z2032,Z2032⟩,⟨Z3071,(R (R (R Z7450 u28 28) u80 80) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z473,Z4836,Z473,Z473⟩,⟨(R u121 Z1270 121),(R (R Z5582 u93 93) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z6448,Z2261,Z2261⟩,⟨Z3428,(R (R Z7735 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z654,Z5036,Z654,Z654⟩,⟨Z1641,Z5705,Z1641,Z1641⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6787 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3898⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4413 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,Z5392,Z910,Z910⟩,⟨Z1902,(R (R Z5992 u28 28) u92 92),Z1902,Z1902⟩,⟨(R u116 Z2911 116),(R (R (R Z7192 u28 28) u80 80) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4711 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5500,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,(R (R Z6256 u28 28) u92 92),Z2069,Z2069⟩,⟨(R u63 Z3231 63),Z7531,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z492,Z4863,Z492,Z492⟩,⟨Z1352,Z5625,Z1352,Z1352⟩,⟨(R Z2342 u110 110),Z6512,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3500,(R (R Z7767 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R Z5223 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5750,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6869,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4456 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),(R Z5413 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1951,Z6048,Z1951,Z1951⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7322 u28 28) u92 92),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z364 71),Z4774,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1184,(R Z5525 u93 93),Z1184,Z1184⟩,⟨(R u121 Z2117 121),(R Z6328 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R (R Z7594 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z550,Z4944,Z550,Z550⟩,⟨Z1458,Z5650,Z1458,Z1458⟩,⟨(R u107 Z2438 107),(R (R Z6568 u28 28) u92 92),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3610,Z7834,Z3610,Z3610⟩⟩,⟨⟨Z770,Z5256,Z770,Z770⟩,⟨Z1750,Z5781,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6931,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4560,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1046,Z5436,Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z6112 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7366 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4803,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R Z5549 u93 93),Z1222,Z1222⟩,⟨(R Z2187 u110 110),(R Z6386 u108 108),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3378,Z7652,Z3378,Z3378⟩⟩,⟨⟨Z609,Z4989,Z609,Z609⟩,⟨Z1565,Z5684,Z1565,Z1565⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6660 u108 108),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3725⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 (R u99 Z1802 99) 107),Z5835,(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u126 Z2813 126),(R (R Z7000 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z5358,Z895,Z895⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R Z2874 u117 117),(R (R Z7078 u80 80) u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z289,Z4665,Z289,Z289⟩,⟨(R Z1123 u94 94),Z5483,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,Z6202,Z2042,Z2042⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7458 u80 80),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z480,Z4843,Z480,Z480⟩,⟨(R Z1282 u93 93),Z5592,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2295,Z6460,Z2295,Z2295⟩,⟨Z3445,(R (R Z7740 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5047 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5715,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 Z2602 116),Z6813,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4429,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),Z5397,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1921 u117 117),Z6008,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 Z2917 116),Z7242,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4736,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5509 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z6276,Z2074,Z2074⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7540,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z517 u43 43),Z4881,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1360,Z5630,Z1360,Z1360⟩,⟨Z2347,Z6532,Z2347,Z2347⟩,⟨Z3517,Z7775,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R Z5233 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5766,Z1723,Z1723⟩,⟨(R u116 Z2693 116),Z6875,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4473,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5420 u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1960,Z6060,Z1960,Z1960⟩,⟨(R u121 Z2953 121),Z7334,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4784,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1204 u20 20),(R Z5530 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6348 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,Z7607,Z3326,Z3326⟩⟩,⟨⟨Z557,Z4953,Z557,Z557⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5658,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2459,(R Z6588 u108 108),Z2459,Z2459⟩,⟨Z3635,Z7841,Z3635,Z3635⟩⟩,⟨⟨(R Z779 u8 8),Z5269,(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1756,Z5818,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6942 u80 80) u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z4213⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4584,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5440,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6128,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7388 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z447,(R Z4814 u93 93),Z447,Z447⟩,⟨(R u84 Z1226 84),(R (R Z5562 u93 93) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6408,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3385,Z7659,Z3385,Z3385⟩⟩,⟨⟨Z621,Z5000,Z621,Z621⟩,⟨Z1585,(R Z5689 u117 117),Z1585,Z1585⟩,⟨(R u57 Z2515 57),Z6680,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3732⟩,⟨⟨(R u65 Z849 65),(R Z5308 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5841,Z1818,Z1818⟩,⟨(R Z2821 u117 117),(R Z7005 u108 108),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4315 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5332 u93 93),Z859,Z859⟩,⟨(R (R (R Z1839 u35 35) u52 52) u164 164),(R Z5848 u117 117),(R (R (R Z1839 u35 35) u52 52) u164 164),(R (R (R Z1839 u35 35) u52 52) u164 164)⟩,⟨(R u63 Z2830 63),Z7024,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4635 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z5451,Z1079,Z1079⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6152,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R Z7424 u28 28) u80 80) u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z459,(R Z4823 u93 93),Z459,Z459⟩,⟨(R u57 Z1242 57),(R Z5569 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z6420,Z2254,Z2254⟩,⟨Z3413,(R Z7682 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z646 u93 93),Z5014,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1604 u127 127),Z5695,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2542 121),(R (R Z6738 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4396 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R Z5369 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1888,(R Z5972 u80 80),Z1888,Z1888⟩,⟨Z2888,Z7122,Z2888,Z2888⟩⟩,⟨⟨Z296,Z4687,Z296,Z296⟩,⟨Z1129,Z5489,Z1129,Z1129⟩,⟨(R Z2054 u8 8),Z6232,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u126 Z3200 126),(R Z7476 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z485,Z4852,Z485,Z485⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5606,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6484,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3471,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5201,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1678 1),Z5736,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2634 u35 35) u52 52) u179 179),(R (R Z6842 u28 28) u92 92),(R (R (R Z2634 u35 35) u52 52) u179 179),(R (R (R Z2634 u35 35) u52 52) u179 179)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4441,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),(R Z5404 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨Z2928,(R (R Z7254 u28 28) u92 92),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z326 71),Z4745,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5515 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2081,(R Z6300 u80 80),Z2081,Z2081⟩,⟨(R u126 Z3305 126),(R (R Z7578 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4887,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1384,(R Z5639 u117 117),Z1384,Z1384⟩,⟨(R u63 Z2415 63),(R (R Z6548 u28 28) u92 92),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3525,Z7790,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z745 71),Z5245,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,Z5772,Z1738,Z1738⟩,⟨(R u116 Z2698 116),Z6911,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z4103⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4504,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1024,(R Z5426 u93 93),Z1024,Z1024⟩,⟨(R Z1971 u110 110),Z6084,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2958 121),(R (R Z7343 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4792,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R (R Z5538 u93 93) u117 117),Z1210,Z1210⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6362 u28 28) u92 92),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3355,(R Z7627 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4966 u93 93),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1554,Z5666,Z1554,Z1554⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6610,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3670⟩,⟨⟨(R u1 Z814 1),Z5275,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R Z5824 u117 117),Z1761,Z1761⟩,⟨Z2738,Z6973,Z2738,Z2738⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4324,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z5344,Z882,Z882⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5855,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u63 Z2839 63),(R (R Z7043 u28 28) u92 92),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z267,Z4644,Z267,Z267⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5465,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6180,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R (R Z7447 u28 28) u80 80) u92 92),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z469,Z4830,Z469,Z469⟩,⟨(R u57 Z1253 57),(R (R Z5577 u93 93) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2258,(R Z6436 u108 108),Z2258,Z2258⟩,⟨Z3424,Z7697,Z3424,Z3424⟩⟩,⟨⟨(R Z651 u93 93),(R Z5032 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5700,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,Z6770,Z2560,Z2560⟩,Z3854⟩⟩,⟨⟨⟨Z35,(R (R Z4408 u93 93) u117 117),Z35,Z35⟩,⟨Z907,Z5375,Z907,Z907⟩,⟨Z1897,Z5986,Z1897,Z1897⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7162,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z310 7),Z4699,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z5495 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2064,Z6248,Z2064,Z2064⟩,⟨(R u63 Z3228 63),(R (R Z7491 u28 28) u92 92),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z489,Z4860,Z489,Z489⟩,⟨(R Z1339 u94 94),(R Z5613 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2334,Z6500,Z2334,Z2334⟩,⟨Z3489,(R (R Z7760 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z5218 u117 117),Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z5743 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6848,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z5409,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6036,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7301 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4769,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1175 71),(R Z5519 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),(R (R (R Z6312 u28 28) u80 80) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,(R (R Z7591 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z546,(R Z4899 u117 117),Z546,Z546⟩,⟨(R Z1391 u92 92),Z5645,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2431,(R (R Z6558 u28 28) u92 92),Z2431,Z2431⟩,⟨Z3548,(R Z7804 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z751 71),Z5252,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,Z5777,Z1744,Z1744⟩,⟨(R u116 Z2703 116),Z6926,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4191⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4540 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1032,Z5431,Z1032,Z1032⟩,⟨(R Z1976 u110 110),Z6100,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2962 121),(R (R Z7357 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4797,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),(R Z5545 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2171,Z6380,Z2171,Z2171⟩,⟨Z3373,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),Z4983,(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨(R u63 Z1560 63),Z5670,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6626,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3692⟩,⟨⟨(R u1 Z827 1),Z5295,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5830,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z6992 u28 28) u92 92),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4344,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),Z5353,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1857,(R Z5864 u117 117),Z1857,Z1857⟩,⟨Z2848,(R (R (R Z7072 u28 28) u80 80) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R Z271 u8 8),Z4661,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1108,Z5470,Z1108,Z1108⟩,⟨Z2033,(R (R Z6194 u28 28) u92 92),Z2033,Z2033⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7455 u80 80),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z476,Z4838,Z476,Z476⟩,⟨(R u121 Z1271 121),(R Z5584 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2262,Z6452,Z2262,Z2262⟩,⟨Z3430,(R (R Z7736 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z657,Z5039,Z657,Z657⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5709,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z6808 u28 28) u92 92),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z3914⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4415 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,(R Z5393 u117 117),Z915,Z915⟩,⟨Z1908,Z5996,Z1908,Z1908⟩,⟨Z2912,(R Z7196 u80 80),Z2912,Z2912⟩⟩,⟨⟨(R u7 Z316 7),(R Z4715 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5501,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,Z6260,Z2070,Z2070⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7534,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z493,Z4865,Z493,Z493⟩,⟨Z1353,Z5627,Z1353,Z1353⟩,⟨(R Z2344 u110 110),Z6516,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3501,Z7770,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R Z5227 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5763,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2651 99),(R Z6870 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4459,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5415,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1954,Z6050,Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z7326,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4776,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,(R Z5526 u93 93),Z1191,Z1191⟩,⟨(R u121 Z2119 121),(R Z6332 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R (R Z7596 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z551,(R Z4948 u117 117),Z551,Z551⟩,⟨Z1459,Z5653,Z1459,Z1459⟩,⟨(R u107 Z2440 107),Z6572,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3613,Z7836,Z3613,Z3613⟩⟩,⟨⟨Z771,Z5258,Z771,Z771⟩,⟨Z1752,(R Z5783 u117 117),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4571,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1047,Z5437,Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z6116,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7367,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4806,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,(R Z5559 u93 93),Z1223,Z1223⟩,⟨(R (R Z2188 u108 108) u110 110),Z6392,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3380,Z7654,Z3380,Z3380⟩⟩,⟨⟨Z615,Z4992,Z615,Z615⟩,⟨(R u63 Z1566 63),Z5685,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2507,Z6664,Z2507,Z2507⟩,Z3726⟩,⟨⟨(R u65 Z843 65),(R Z5303 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5838,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u126 Z2815 126),Z7001,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4369 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5359 u117 117),Z897,Z897⟩,⟨Z1873,Z5960,Z1873,Z1873⟩,⟨(R (R Z2875 u117 117) u127 127),Z7089,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z290,Z4667,Z290,Z290⟩,⟨(R Z1124 u94 94),(R Z5484 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z6212,Z2044,Z2044⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7460 u80 80),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z481,Z4844,Z481,Z481⟩,⟨Z1288,Z5595,Z1288,Z1288⟩,⟨Z2306,Z6464,Z2306,Z2306⟩,⟨Z3446,(R (R Z7742 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5049,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),Z5725,(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨Z2611,(R Z6814 u108 108),Z2611,Z2611⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4431,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),Z5398,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1923 u117 117),Z6010,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2920,(R (R Z7248 u28 28) u92 92),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z321 71),(R Z4737 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5510 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2077,(R Z6280 u108 108),Z2077,Z2077⟩,⟨(R u126 Z3301 126),(R Z7553 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4883,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5632,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2401,(R (R Z6534 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3519,Z7782,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z5235,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z5768,Z1724,Z1724⟩,⟨(R u116 Z2694 116),(R (R Z6891 u28 28) u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4091⟩⟩,⟨⟨⟨Z141,Z4485,Z141,Z141⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5421 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1962,(R (R Z6062 u28 28) u92 92),Z1962,Z1962⟩,⟨(R u121 Z2954 121),Z7337,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,Z4786,Z387,Z387⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5532 u93 93),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u121 Z2126 121),Z6350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,(R Z7608 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z559,Z4956,Z559,Z559⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5659 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2461,Z6592,Z2461,Z2461⟩,⟨Z3637,(R Z7845 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R Z780 u8 8),Z5270,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1757,(R Z5819 u117 117),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6955 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4623,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5441,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R (R Z6130 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7391,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z452,(R Z4815 u93 93),Z452,Z452⟩,⟨Z1228,(R Z5563 u93 93),Z1228,Z1228⟩,⟨(R u107 (R u99 Z2233 99) 107),(R (R Z6410 u28 28) u92 92),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3386,(R Z7663 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z623,Z5005,Z623,Z623⟩,⟨(R Z1600 u93 93),Z5690,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2518 57),Z6688,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3750⟩,⟨⟨(R u65 Z851 65),Z5310,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,(R Z5843 u117 117),Z1829,Z1829⟩,⟨Z2825,Z7008,Z2825,Z2825⟩,Z4303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34244 ok34244)
