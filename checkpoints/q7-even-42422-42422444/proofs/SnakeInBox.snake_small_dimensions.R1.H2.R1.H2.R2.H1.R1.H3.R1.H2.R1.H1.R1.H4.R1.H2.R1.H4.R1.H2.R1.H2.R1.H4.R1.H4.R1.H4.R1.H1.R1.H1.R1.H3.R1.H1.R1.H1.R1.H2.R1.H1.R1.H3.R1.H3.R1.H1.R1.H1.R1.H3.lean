import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32192 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117012562409111563) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 8043735279319965663286) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 8855473108646722584676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194349) (lf 855758702970912776) (lf 16175194349) (lf 16175194349))) (node (node (lf 80999653353768227677749252) (lf 8265123215508996046876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 1026922976736215098) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16175079569) (lf 1103489670777962516) (lf 16175079569) (lf 16175079569)) (node (lf 2007261) (lf 7969714097152671875092) (lf 2007261) (lf 2007261))) (node (node (lf 10182981059645553156100) (lf 8486484153190006341676) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 99517816152213) (lf 1026937269984591944) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853149) (lf 1130514568285077542) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 1071957877390688292) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 8855392017465150701620) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 136353669906516) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808365607) (lf 5534653800828964536328) (lf 61029808365607) (lf 61029808365607)) (node (lf 1080962875676033076) (lf 7453376426261984362564) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 1335431) (lf 774704902646890524) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 8855419040162426601526) (lf 30239724199971) (lf 30239724199971)) (node (lf 57730333745223) (lf 1103472077786349576) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007251) (lf 999873891047030792) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 1116978477548781596) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1080969471201968192) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 134700241584150) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 999880488116797460) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283269) (lf 9150666019036560490540) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 1026943867054456904) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160269373598) (lf 134701986414640) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342663) (lf 855775195645329446) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 1008905279691817012) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 1080980466318524500) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129454243941) (lf 7453151213295266594824) (lf 62129454243941) (lf 62129454243941)) (node (lf 12885426187) (lf 999917871512141912) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 9463472261) (lf 819740901202378780) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 7822284280641524072506) (lf 12416508041) (lf 12416508041)) (node (lf 13691871426) (lf 1103503963624030216) (lf 13691871426) (lf 13691871426)) (node (lf 2007221) (lf 8781316788803793485836) (lf 2007221) (lf 2007221))) (node (node (lf 1140957193) (lf 837764095804915756) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 125357211287616) (lf 12953460909) (lf 12953460909)) (node (lf 9002984002601856041108) (lf 16845176858) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 1071939182069088278) (lf 3244301) (lf 3244301))) (node (node (lf 12416376969) (lf 837768493851426868) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 8043735291414593568844) (lf 12953526455) (lf 12953526455)) (node (lf 17248821465) (lf 1130522266477199422) (lf 17248821465) (lf 17248821465)) (node (lf 116557292929035) (lf 972874283515314224) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 10625756967207516225552) (lf 8043618185729653817398) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033746499) (lf 131956697071716) (lf 5033746499) (lf 5033746499)) (node (lf 16175177957) (lf 7231844327605877866504) (lf 16175177957) (lf 16175177957)) (lf 1026932871938015243))) (node (node (node (lf 1368199) (lf 1080949679992668188) (lf 1368199) (lf 1368199)) (node (lf 12483674284) (lf 8265096210403906191418) (lf 12483674284) (lf 12483674284)) (node (lf 15906480325) (lf 1130507969470382092) (lf 15906480325) (lf 15906480325)) (node (lf 8121024600) (lf 7305703363693911605260) (lf 8121024600) (lf 8121024600))) (node (node (lf 1543675923) (lf 9150503889449974857772) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 9150611986836148224064) (lf 12282405043) (lf 12282405043)) (node (lf 52232909905995) (lf 1130500274499485732) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 7305658338692754096160) (lf 3227927) (lf 3227927))) (node (node (lf 972878684649324680) (lf 1035926877187407924) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4161232946) (lf 1008918473831350348) (lf 4161232946) (lf 4161232946)) (node (lf 1876069) (lf 134703462809670) (lf 1876069) (lf 1876069)) (node (lf 85769020735499) (lf 108864000032838) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 2617548835) (lf 12214403126) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 9150612001129799385178) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960495) (lf 7231916385199915925512) (lf 7449960495) (lf 7449960495)) (lf 15436144742)))) (node (node (node (node (lf 155655) (lf 1117015860944044039) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 9150539923744552026166) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027628456416746422278) (lf 9150666049822886068324) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 17248952497) (lf 7969876220142187741192) (lf 17248952497) (lf 17248952497))) (node (node (lf 95118293082253) (lf 9150566931048665137180) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 8855473085556978401338) (lf 7449485359) (lf 7449485359)) (node (lf 131956429389968) (lf 137998642249748) (lf 131956429389968) (lf 131956429389968)) (node (lf 7449862207) (lf 828759098391920660) (lf 7449862207) (lf 7449862207))) (node (node (lf 99516339626131) (lf 8486511174787770613804) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 1117009263874179144) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 137999850209318) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 972867686445547556) (lf 3260721) (lf 3260721))) (node (node (lf 120957017759884) (lf 125356405981236) (lf 120957017759884) (lf 120957017759884)) (node (lf 864796144299327662) (lf 8855419056655101018196) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407143526567) (lf 6493884492663606050824) (lf 131407143526567) (lf 131407143526567)) (node (lf 1116991671687872523) (lf 8191327254005001420868) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 1597603) (lf 810733699665920028) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109417990) (lf 8855446061760190873654) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166948361) (lf 1130500272620437512) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 5903624713299868942348) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 8855247897879028072492) (lf 385055) (lf 385055)) (node (lf 62126769446959) (lf 8265060184905422045248) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 137999446966298) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 720658410730946582) (lf 3252619) (lf 3252619))) (node (node (lf 1252017190627065862) (lf 7822239241346715402292) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015642841239) (lf 1117015860944044104) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018337) (lf 134703463465030) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178841) (lf 8191246172719034187814) (lf 3178841) (lf 3178841))) (node (node (lf 14966595743) (lf 1026919678201331764) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744801) (lf 125358956118106) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454243913) (lf 5903633718300100444168) (lf 62129454243913) (lf 62129454243913)) (lf 112159246352456))) (node (node (node (lf 11074117765) (lf 9150422815860589019164) (lf 11074117765) (lf 11074117765)) (node (lf 12416589961) (lf 864793390150582330) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 1103512759717183496) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 855760899175301132) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 864785693569187884) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 136352327729216) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332425) (lf 134702523744288) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 972865486348091418) (lf 3211535) (lf 3211535))) (node (node (lf 12416458901) (lf 105565196386356) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 8855392030659290234956) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 1130534361105285182) (lf 1859683) (lf 1859683)) (node (lf 810733698323546123) (lf 891817192172601406) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 12953329823) (lf 8855274924974350483510) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 136354877866086) (lf 15235326147) (lf 15235326147)) (node (lf 15906676909) (lf 720650714149552136) (lf 15906676909) (lf 15906676909)) (lf 14228185172))) (node (node (node (lf 9740205138888510980100) (lf 8412670146501176623132) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 9150539925943575281722) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1130514566540247052) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445854497302812229816) (lf 8191210129628363997196) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1812127763) (lf 8486457131592242069548) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 1080969471202246720) (lf 12550856883) (lf 12550856883)) (node (lf 51683154083866) (lf 1103490771363348516) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162395) (lf 891813892027105312) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 7822338320538517733428) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325107) (lf 1026932872340865100) (lf 12819325107) (lf 12819325107)) (node (lf 55531914428452) (lf 1130525565817438282) (lf 55531914428452) (lf 55531914428452)) (node (lf 94565113888779) (lf 122058139566174) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 12013838499) (lf 1035927976699035702) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 1080983764853407834) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16108085478) (lf 792708308187611144) (lf 16108085478) (lf 16108085478)) (lf 16107233392)))) (node (node (node (node (lf 548883) (lf 125351439925259) (lf 548883) (lf 548883)) (node (lf 12148056197) (lf 126456051843126) (lf 12148056197) (lf 12148056197)) (node (lf 12027736546106338197510) (lf 1117024657037197418) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 7453376393276635529224) (lf 974899) (lf 974899))) (node (node (lf 112710479093893) (lf 9150593952646429409308) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450159) (lf 9150666026733141884986) (lf 1450159) (lf 1450159)) (node (lf 5704933443) (lf 1130500273559961622) (lf 5704933443) (lf 5704933443)) (node (lf 7382745150) (lf 7969876226739257507860) (lf 7382745150) (lf 7382745150))) (node (node (lf 12147990677) (lf 8486529189186280128556) (lf 12147990677) (lf 12147990677)) (node (lf 34638307680279) (lf 15435874376) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690034767) (lf 1130507971886301232) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227973) (lf 891813892429758502) (lf 3227973) (lf 3227973))) (node (node (lf 2214846491) (lf 136351522422836) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 1008922871877861460) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143297191) (lf 7969624018563054534664) (lf 131407143297191) (lf 131407143297191)) (node (lf 1008906378532012043) (lf 909835983359918150) (lf 1008906378532012043) (lf 1008906378532012043)))) (node (node (node (lf 1409359877) (lf 810733701947621404) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 8855464076158700388406) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1130507969201946632) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 828743704692031500) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 100067101294636) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 8043735284817523802176) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48384216432660) (lf 16845832218) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178761) (lf 8781442895090918227990) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 8412535051706494795828) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 1117018059967332424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510280736) (lf 16443179112) (lf 6510280736) (lf 6510280736)) (node (lf 3318163) (lf 8781650069469870669862) (lf 3318163) (lf 3318163))) (node (node (lf 999903581619609750) (lf 9150620987438333214772) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 869299194036617376) (lf 136354072559706) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500738633) (lf 7969669054559328321544) (lf 66527500738633) (lf 66527500738633)) (lf 123154362794056))) (node (node (node (lf 13221798021) (lf 864776897476165660) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 981886979388538938) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336164282380) (lf 1130485979237498892) (lf 42336164282380) (lf 42336164282380)) (node (lf 16712130791) (lf 6493974566855176880140) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 11543314476) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 8855419045659984740416) (lf 16174686353) (lf 16174686353)) (node (lf 1549291054346960968) (lf 1103490771094913056) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3326223) (lf 972874282441244698) (lf 3326223) (lf 3326223))) (node (node (lf 14564139157) (lf 8855301945472603127860) (lf 14564139157) (lf 14564139157)) (node (lf 16711622837) (lf 125358016593996) (lf 16711622837) (lf 16711622837)) (node (lf 7181459523) (lf 1103503967650562116) (lf 7181459523) (lf 7181459523)) (node (lf 918820090991050763) (lf 891820490707484740) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 15100813469) (lf 105565330604086) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 8412724223781565628506) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 738665112659066888) (lf 62129856929895) (lf 62129856929895)) (lf 1026937269984591883))) (node (node (node (lf 1122437) (lf 9150539909450900865052) (lf 1122437) (lf 1122437)) (node (lf 26391299260428) (lf 126456320278586) (lf 26391299260428) (lf 26391299260428)) (node (lf 6375989323) (lf 1130534357749841932) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 891789699013197836) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 119858310889516) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 13690830920) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 1130534359360454692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178785) (lf 7305793446681575456800) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 8855355988668131672116) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 1117004865827848268) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099008066820260004) (lf 134704670769240) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 98965106786356) (lf 7969885257028256448574) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 15235080355) (lf 7822338321638029361206) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 1026943867457142880) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235950) (lf 972878683709308936) (lf 131957436235950) (lf 131957436235950)) (lf 1008926172358901850)))) (node (node (node (node (lf 1204357) (lf 1117019160485757030) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 8265123229802647207990) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457193447558) (lf 1103464381204840456) (lf 126457193447558) (lf 126457193447558)) (node (lf 64877763379250) (lf 7969903241739952013320) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 918820095555379332) (lf 9150611967044938924060) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433767) (lf 1008911876090298432) (lf 1433767) (lf 1433767)) (node (lf 14295916691) (lf 1130512368188047382) (lf 14295916691) (lf 14295916691)) (node (lf 17248952545) (lf 8191246162823429537812) (lf 17248952545) (lf 17248952545))) (node (node (lf 14295670933) (lf 8855473077860397006892) (lf 14295670933) (lf 14295670933)) (node (lf 531458844581576742) (lf 1008926169741606984) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 12913153249393756454942) (lf 1130514568956166192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 101166210678822) (lf 3211591) (lf 3211591))) (node (node (lf 2080595991) (lf 8855419039062914973748) (lf 2080595991) (lf 2080595991)) (node (lf 4362584112) (lf 8855464092651374805076) (lf 4362584112) (lf 4362584112)) (node (lf 1071983720075411622) (lf 5903624711100845686792) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1080966172666970123) (lf 8781650087062056714310) (lf 1080966172666970123) (lf 1080966172666970123)))) (node (node (node (lf 2483134469) (lf 100066027552796) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 1080963973644107830) (lf 12416508069) (lf 12416508069)) (node (lf 99739700883462732043010058) (lf 1103492968507588616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224480056518695862450) (lf 7453151215494289850380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433735) (lf 819749697295401004) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 954868681233039424) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 134703462531098) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 8191246163922941165590) (lf 3293449) (lf 3293449))) (node (node (lf 14563860629) (lf 9150404814656219037748) (lf 14563860629) (lf 14563860629)) (node (lf 12416639157) (lf 131948912394312) (lf 12416639157) (lf 12416639157)) (node (lf 15101321377) (lf 1130511271360757822) (lf 15101321377) (lf 15101321377)) (node (lf 3252619) (lf 101166881767472) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 837769591081353270) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027619828400288) (lf 131956428636256) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 60480320979018) (lf 909801896485797896) (lf 60480320979018) (lf 60480320979018)) (lf 954875280248963148))) (node (node (node (lf 319495) (lf 1008892084880998428) (lf 319495) (lf 319495)) (node (lf 12550774947) (lf 1080966172667084858) (lf 12550774947) (lf 12550774947)) (node (lf 13758980237) (lf 1130491476795719692) (lf 13758980237) (lf 13758980237)) (node (lf 66528440295513) (lf 8191075021639542636556) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11879587985) (lf 1080958476085690412) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 8855446067257749012544) (lf 3959857203) (lf 3959857203)) (node (lf 16711885013) (lf 1130525562998865952) (lf 16711885013) (lf 16711885013)) (node (lf 3277077) (lf 972886377069330458) (lf 3277077) (lf 3277077))) (node (node (lf 14564139145) (lf 12080185396) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 136353133035596) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 1130514570432561222) (lf 15369789603) (lf 15369789603)) (node (lf 1008892084880637963) (lf 107764488405060) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 12953329809) (lf 864791191127326774) (lf 12953329809) (lf 12953329809)) (node (lf 42336097181763) (lf 9150593986731289870426) (lf 42336097181763) (lf 42336097181763)) (node (lf 7584211047) (lf 7305658325498614562824) (lf 7584211047) (lf 7584211047)) (lf 14630838362))) (node (node (node (lf 614411) (lf 126454307012636) (lf 614411) (lf 614411)) (node (lf 15906218125) (lf 8486484160886587736122) (lf 15906218125) (lf 15906218125)) (node (lf 7449862223) (lf 1103478675661520916) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 101165002080276) (lf 2105589) (lf 2105589))) (node (node (lf 46732801122323) (lf 11543593004) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557179428) (lf 1117004865827602504) (lf 3557179428) (lf 3557179428)) (node (lf 1126021967331868874) (lf 1130507971215212582) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178789) (lf 972865487422292000) (lf 3178789) (lf 3178789))) (node (node (lf 18143888187405) (lf 8265096207105371308084) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148527) (lf 125358553464916) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 1130534363252768862) (lf 1892455) (lf 1892455)) (node (lf 1026919680147488820) (lf 8191327250706466537534) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 29140078338083) (lf 8486421108292781178934) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026937276964839618) (lf 9150621011627589025888) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584202856) (lf 7231979435594699227144) (lf 7584202856) (lf 7584202856)) (lf 1035947770123173978))))) (node (node (node (node (node (lf 155653) (lf 1026943867054456843) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 8265096208204882935862) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839556) (lf 9150621013826612281444) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17248952559) (lf 8781505937789120135176) (lf 17248952559) (lf 17248952559))) (node (node (lf 81000833945388945089052676) (lf 8412697168098940895260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 8855464078357723643962) (lf 1433647) (lf 1433647)) (node (lf 16107962572) (lf 1103490770289606676) (lf 16107962572) (lf 16107962572)) (node (lf 1941725) (lf 8191075026037589147668) (lf 1941725) (lf 1941725))) (node (node (lf 10537312403) (lf 981879283881033772) (lf 10537312403) (lf 10537312403)) (node (lf 1098979476296319140) (lf 1035944469373550664) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305045) (lf 1103500667102363686) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 8191210142822503530532) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682637) (lf 9150539922645040398388) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911309487) (lf 8265123246295321624660) (lf 105015911309487) (lf 105015911309487)) (node (lf 65428391780391) (lf 630578716367486984) (lf 65428391780391) (lf 65428391780391)) (node (lf 1080962874132037643) (lf 7969885260326791331908) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 1597575) (lf 8486276978811053899804) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 9150566945342316298294) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 1103473177297993736) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 1071931485487693832) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 9150666010240467468316) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 1116998268757803072) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369477) (lf 137998776467478) (lf 48933972369477) (lf 48933972369477)) (node (lf 3187075) (lf 1071938082557460500) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957683957892) (lf 7084369478396991160372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 1035951066443415624) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034212510) (lf 1130534360165761072) (lf 15034212510) (lf 15034212510)) (node (lf 3162443) (lf 8781505954281794551846) (lf 3162443) (lf 3162443))) (node (node (lf 6375858207) (lf 8855446060660679245876) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 1117009263874359380) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500755045) (lf 7969660047360073564168) (lf 66527500755045) (lf 66527500755045)) (node (lf 981890277923356683) (lf 8781650096957661364312) (lf 981890277923356683) (lf 981890277923356683)))) (node (node (node (lf 11074084997) (lf 9150404801462079504412) (lf 11074084997) (lf 11074084997)) (node (lf 12416589989) (lf 105565599039546) (lf 12416589989) (lf 12416589989)) (node (lf 14631403723) (lf 1130525561388253192) (lf 14631403723) (lf 14631403723)) (node (lf 2023543) (lf 7305586270103599759372) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 9150422824656682041388) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 126456722931776) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 138004682096666) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260685) (lf 101165807435802) (lf 3260685) (lf 3260685))) (node (node (lf 14563860617) (lf 9150422829054728552500) (lf 14563860617) (lf 14563860617)) (node (lf 136902151184567) (lf 8265096220299510841420) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272225) (lf 1130525565012131902) (lf 15101272225) (lf 15101272225)) (node (lf 1105931) (lf 8781623053369664536624) (lf 1105931) (lf 1105931))) (node (node (lf 10805829789) (lf 8412553067204515938358) (lf 10805829789) (lf 10805829789)) (node (lf 13356277955) (lf 136354743648356) (lf 13356277955) (lf 13356277955)) (node (lf 16175177933) (lf 7305631303900850290696) (lf 16175177933) (lf 16175177933)) (lf 112157300195339))) (node (node (node (lf 1630343) (lf 1116978477548503068) (lf 1630343) (lf 1630343)) (node (lf 12483657890) (lf 8412670162993851039802) (lf 12483657890) (lf 12483657890)) (node (lf 13758931085) (lf 1103489670241091596) (lf 13758931085) (lf 13758931085)) (node (lf 141303956054201) (lf 891813890684928012) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812111379) (lf 116559775957036) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 1035933474525855808) (lf 12550840499) (lf 12550840499)) (node (lf 52232909840411) (lf 138001058660388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 747685506053357600) (lf 3277079) (lf 3277079))) (node (node (lf 972878685320429704) (lf 98963160629300) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 34088820293658) (lf 8855446073854818779212) (lf 34088820293658) (lf 34088820293658)) (node (lf 57731139018789) (lf 138001997692998) (lf 57731139018789) (lf 57731139018789)) (node (lf 1080949679992307723) (lf 1071965575314260038) (lf 1080949679992307723) (lf 1080949679992307723))) (node (node (lf 3422871587) (lf 981884780365283382) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 1035947768177016922) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927759) (lf 7305703361494888349704) (lf 7449927759) (lf 7449927759)) (lf 15435874315)))) (node (node (node (node (lf 286731) (lf 1117015861950873696) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 119858981978166) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 1080990361923174502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153054011731837104) (lf 8191237149027105013768) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 112710479126669) (lf 8412724189696705167388) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 9150620990736868098106) (lf 4228243495) (lf 4228243495)) (node (lf 16107962512) (lf 137998775828502) (lf 16107962512) (lf 16107962512)) (node (lf 7919747166) (lf 792714905257377812) (lf 7919747166) (lf 7919747166))) (node (node (lf 117108525670547) (lf 1008900881645305900) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296204436) (lf 14630469704) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832803997) (lf 1103512761730449446) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873))) (node (node (lf 120956816359564) (lf 126455917625396) (lf 120956816359564) (lf 120956816359564)) (node (lf 864796144299327646) (lf 9150566961834990714964) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 127008828350631) (lf 7231754255613330292744) (lf 127008828350631) (lf 127008828350631)) (node (lf 100064618414134) (lf 972885278631592004) (lf 100064618414134) (lf 100064618414134)))) (node (node (node (lf 873787397950718084) (lf 8043591149838238384156) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12282290339) (lf 9150593966940080570422) (lf 12282290339) (lf 12282290339)) (node (lf 57729259970569) (lf 134702523547656) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 9150395803058917769260) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 8486421113790339317824) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547396) (lf 137999715434522) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260675) (lf 828753600967917590) (lf 3260675) (lf 3260675))) (node (node (lf 10671546515) (lf 100067638165556) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322663) (lf 1035953265466703944) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510329944) (lf 134703731900490) (lf 6510329944) (lf 6510329944)) (node (lf 3277145) (lf 891803992664358950) (lf 3277145) (lf 3277145))) (node (node (lf 12819095703) (lf 8855464075059188760628) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 126458467762266) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755017) (lf 6124994647185017716744) (lf 66527500755017) (lf 66527500755017)) (lf 116553870278663))) (node (node (node (lf 13221601413) (lf 864776895194464284) (lf 13221601413) (lf 13221601413)) (node (lf 828759099600830600) (lf 9150449853951027707962) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 1130534357481406472) (lf 42336231399437) (lf 42336231399437)) (node (lf 974951) (lf 891789696731136012) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 8855301941074556616748) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 8265123235300205346880) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 138001058627616) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 999887084514967578) (lf 3244303) (lf 3244303))) (node (node (lf 14563942549) (lf 8412580087702768582708) (lf 14563942549) (lf 14563942549)) (node (lf 12953526453) (lf 9150539935839179931724) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 1103490773510832196) (lf 6913040483) (lf 6913040483)) (node (lf 819740903148535836) (lf 972881985465417790) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 15100813471) (lf 9150422830154240180278) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 16107044970) (lf 13624729795) (lf 13624729795)) (node (lf 15906480301) (lf 7231862342004387381256) (lf 15906480301) (lf 15906480301)) (lf 14227767307))) (node (node (node (lf 9740205138888510980100) (lf 8486457122796149047324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3221594148) (lf 119859250413626) (lf 3221594148) (lf 3221594148)) (node (lf 130305886822541) (lf 1103503963892465676) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521802424) (lf 7305793435686459179020) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 954857686116761644) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1116998268758081600) (lf 12282388643) (lf 12282388643)) (node (lf 51683154018330) (lf 1103500666968145956) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195163) (lf 972878685319921696) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 8043699249423435006004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 137451705688242) (lf 9150611993433217990732) (lf 137451705688242) (lf 137451705688242)) (node (lf 57181383196708) (lf 134703731245130) (lf 57181383196708) (lf 57181383196708)) (node (lf 1116987274648551468) (lf 1071978769453793374) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 15235063971) (lf 100062672257078) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 1117012562409242714) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957436235950) (lf 855785093397463048) (lf 131957436235950) (lf 131957436235950)) (lf 16644104312)))) (node (node (node (node (lf 548899) (lf 1080989262411497483) (lf 548899) (lf 548899)) (node (lf 15369412773) (lf 12214681654) (lf 15369412773) (lf 15369412773)) (node (lf 13356253318) (lf 1103458883646619656) (lf 13356253318) (lf 13356253318)) (node (lf 811091) (lf 7969885227341442498568) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 8486529180390187106332) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 954868679756546112) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 1130507970141470742) (lf 5704933395) (lf 5704933395)) (node (lf 17249018097) (lf 8191237155624174780436) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295474325) (lf 1026915280154820652) (lf 14295474325) (lf 14295474325)) (node (lf 34638307581975) (lf 868424) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 1103489672657010736) (lf 6510338139) (lf 6510338139)) (node (lf 3260741) (lf 909828290939273254) (lf 3260741) (lf 3260741))) (node (node (lf 2214846487) (lf 8265123228703135580212) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 8190984947447971807240) (lf 135805189808295) (lf 135805189808295)) (node (lf 102263641669690) (lf 8191327255104513048646) (lf 102263641669690) (lf 102263641669690)))) (node (node (node (lf 2483101701) (lf 9150395794262824747036) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 9150611981338590085174) (lf 15503646887) (lf 15503646887)) (node (lf 50032947060803) (lf 1103489669972656136) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 8043600165833586163756) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491191824) (lf 8265096213702441074752) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530437) (lf 138001460477978) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 7305793441184017317910) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 8486322028001467220020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 126450951569480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321437) (lf 134706147819630) (lf 15101321437) (lf 15101321437)) (node (lf 3342687) (lf 882806693846089776) (lf 3342687) (lf 3342687))) (node (node (lf 1318945) (lf 1116991671688314932) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119024) (lf 125359358771296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66528037642313) (lf 675614717875765256) (lf 66528037642313) (lf 66528037642313)) (lf 125353386082376))) (node (node (node (lf 1105927) (lf 9150449837458353291292) (lf 1105927) (lf 1105927)) (node (lf 101166882275464) (lf 1008908577555415098) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167939596) (lf 134699569856524) (lf 5167939596) (lf 5167939596)) (node (lf 16712130743) (lf 828750301761896460) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 981879282807144492) (lf 1187981) (lf 1187981)) (node (lf 8855301943827497320592) (lf 9150566950839874437184) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1549304248486494280) (lf 1130512368859136032) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3178773) (lf 107764488110106) (lf 3178773) (lf 3178773))) (node (node (lf 12416458889) (lf 9150449850652492824628) (lf 12416458889) (lf 12416458889)) (node (lf 16711622837) (lf 126457528238156) (lf 16711622837) (lf 16711622837)) (node (lf 7181459491) (lf 1130525565414785092) (lf 7181459491) (lf 7181459491)) (node (lf 10470088732) (lf 909834889216999492) (lf 10470088732) (lf 10470088732))) (node (node (lf 106113677893777) (lf 8043645207327418089526) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 8486511200076538052698) (lf 15235375299) (lf 15235375299)) (node (lf 7584211051) (lf 6494001586253917896712) (lf 7584211051) (lf 7584211051)) (lf 1080980467862077524))) (node (node (node (lf 1187977) (lf 119857237147676) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 12483117114) (lf 11879686309) (lf 11879686309)) (node (lf 7449731147) (lf 137998641610772) (lf 7449731147) (lf 7449731147)) (node (lf 2105595) (lf 8781541968785162420236) (lf 2105595) (lf 2105595))) (node (node (lf 14161207443) (lf 123156845821996) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 1008918473160097864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126021967399051474) (lf 1130500274633703462) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211553) (lf 882793494874718240) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 9150503893848021368884) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592315) (lf 9150666036628746534988) (lf 4362592315) (lf 4362592315)) (node (lf 1099004218327990436) (lf 1103512765085892696) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 12080701492) (lf 8191246185913173721150) (lf 12080701492) (lf 12080701492))) (node (node (lf 1466531) (lf 112162400469046) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 9150612004428334268512) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040902830) (lf 999900281473581064) (lf 16040902830) (lf 16040902830)) (lf 1008926169741606923)))) (node (node (node (node (lf 1335429) (lf 131948912394251) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 8412697182392592056374) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 1130485978969063432) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 909801898499457032) (lf 2023669) (lf 2023669))) (node (node (lf 918828891648401540) (lf 1035913683316555804) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564847) (lf 1026926274868215872) (lf 1564847) (lf 1564847)) (node (lf 14698569923) (lf 1130514567211335702) (lf 14698569923) (lf 14698569923)) (node (lf 17248952513) (lf 891794097059708948) (lf 17248952513) (lf 17248952513))) (node (node (lf 99516339626117) (lf 9150620983040286703660) (lf 99516339626117) (lf 99516339626117)) (node (lf 531458844581576726) (lf 1026940568519524424) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 123710025195679) (lf 1103500667773452336) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975))) (node (node (lf 4228112411) (lf 9150566944242804670516) (lf 4228112411) (lf 4228112411)) (node (lf 4362584096) (lf 9150611997831264501844) (lf 4362584096) (lf 4362584096)) (node (lf 1108012517094375590) (lf 6124985639985762959368) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1116994970222805003) (lf 1071965570348154950) (lf 1116994970222805003) (lf 1116994970222805003)))) (node (node (node (lf 4630618117) (lf 8043600157037493141532) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 1116992771199942710) (lf 11208532105) (lf 11208532105)) (node (lf 99740291179273090748661770) (lf 1130514566271811592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040053) (lf 7969660049559096819724) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 8855256905078282829868) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 9150539929242110165056) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330671253) (lf 138001997414426) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 891795196571336726) (lf 3326217) (lf 3326217))) (node (node (lf 10805764233) (lf 837768491569725492) (lf 10805764233) (lf 10805764233)) (node (lf 12416639157) (lf 136347495776328) (lf 12416639157) (lf 12416639157)) (node (lf 141302345490593) (lf 1130512370872401982) (lf 141302345490593) (lf 141302345490593)) (node (lf 3187075) (lf 1071957878195994672) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293649) (lf 7527109351664846848054) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 7382851682) (lf 972852292208508936) (lf 7382851682) (lf 7382851682)) (lf 981896874993221643))) (node (node (node (lf 581639) (lf 1026906483658915868) (lf 581639) (lf 581639)) (node (lf 12550791331) (lf 1116994970222919738) (lf 12550791331) (lf 12550791331)) (node (lf 112713566560397) (lf 1130494775330652172) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528373178456) (lf 720652913172807692) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1319057) (lf 1116987273641525292) (lf 1319057) (lf 1319057)) (node (lf 3557187619) (lf 9150593972437638709312) (lf 3557187619) (lf 3557187619)) (node (lf 16711950553) (lf 134700912672800) (lf 16711950553) (lf 16711950553)) (node (lf 3326229) (lf 7305649331493499338784) (lf 3326229) (lf 3326229))) (node (node (lf 828750302433935496) (lf 981883680853655604) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 2039993) (lf 8265123241897275113548) (lf 2039993) (lf 2039993)) (node (lf 15504007363) (lf 1103500669249847366) (lf 15504007363) (lf 15504007363)) (node (lf 1026906486007955484) (lf 909835988728627270) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 15101075617) (lf 9150449851752004452406) (lf 15101075617) (lf 15101075617)) (node (lf 46734412128323) (lf 8486529214475047567450) (lf 46734412128323) (lf 46734412128323)) (node (lf 7449960551) (lf 7453232278088559411208) (lf 7449960551) (lf 7449960551)) (lf 14630469643))) (node (node (node (lf 1155085) (lf 10469851164) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 981886980462428218) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079629) (lf 134702523645972) (lf 16175079629) (lf 16175079629)) (node (lf 2105581) (lf 855765297221812244) (lf 2105581) (lf 2105581))) (node (node (lf 46732801187861) (lf 131952938975276) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557179412) (lf 14227767368) (lf 3557179412) (lf 3557179412)) (node (lf 15101305051) (lf 1103489671985922086) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 828753601907441700) (lf 3162407) (lf 3162407))) (node (node (lf 17594132414476) (lf 8412670159695316156468) (lf 17594132414476) (lf 17594132414476)) (node (lf 4228341815) (lf 126458065109076) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616135) (lf 134706147213416) (lf 61029942616135) (lf 61029942616135)) (node (lf 1026919677798285323) (lf 999903577860980798) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 55528357404707) (lf 918834386655871030) (lf 55528357404707) (lf 55528357404707)) (node (lf 954875284410613892) (lf 1080987063388291168) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129789796400) (lf 7305766411889671651336) (lf 62129789796400) (lf 62129789796400)) (lf 1080983764853276683))))) (node (node (node (node (node (lf 286725) (lf 123152416636939) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 8486457137089800208438) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1080989262411546724) (lf 1630279) (lf 1630279)) (node (lf 16175194289) (lf 7305793433487435923464) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000834017446539126980612) (lf 981870487788011548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 9150611983537613340730) (lf 3288719399) (lf 3288719399)) (node (lf 15034056848) (lf 1103500665894404116) (lf 15034056848) (lf 15034056848)) (node (lf 1153058959936815324) (lf 828753600833699860) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 12147925139) (lf 8855419034664868462636) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319124) (lf 116555346772040) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305037) (lf 1130525563401519142) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 7969885242734605287460) (lf 3211569) (lf 3211569))) (node (node (lf 87971467526284) (lf 119858847760436) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911309471) (lf 8412697198885266473044) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808136231) (lf 5903588682303826657288) (lf 61029808136231) (lf 61029808136231)) (node (lf 1116991671687872519) (lf 891820485338775620) (lf 1116991671687872519) (lf 1116991671687872519)))) (node (node (node (lf 1335443) (lf 774704904928591900) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 8412724203990356328502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 1130494775062216712) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056439) (lf 5534689831825006821388) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 6715425585324827770924) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 112163071557696) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 1130534358420930582) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195139) (lf 792716001010728982) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 819754093060210740) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 123152416637000) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967062686) (lf 138001461477438) (lf 14967062686) (lf 14967062686)) (node (lf 3195211) (lf 7305793449980110340134) (lf 3195211) (lf 3195211))) (node (node (lf 10805829783) (lf 9150593965840568942644) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744825) (lf 9150666041026793046100) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731273498697) (lf 8191020976244990836744) (lf 57731273498697) (lf 57731273498697)) (node (lf 105560230330379) (lf 1071975465952804952) (lf 105560230330379) (lf 105560230330379)))) (node (node (node (lf 13221568645) (lf 7084387479601361141788) (lf 13221568645) (lf 13221568645)) (node (lf 11879620745) (lf 8043645209526441345082) (lf 11879620745) (lf 11879620745)) (node (lf 119860459299010) (lf 134699302060040) (lf 119860459299010) (lf 119860459299010)) (node (lf 991351) (lf 675616916899020812) (lf 991351) (lf 991351))) (node (node (lf 3288473613) (lf 864785691287486508) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 12885770304) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834291348) (lf 1130494776672829472) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293453) (lf 855771894291628058) (lf 3293453) (lf 3293453))) (node (node (lf 14564139159) (lf 864790089333997620) (lf 14564139159) (lf 14564139159)) (node (lf 1515703) (lf 8486457149184428113996) (lf 1515703) (lf 1515703)) (node (lf 17248821409) (lf 134702925938750) (lf 17248821409) (lf 17248821409)) (node (lf 126452897726475) (lf 8781650074967428808752) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 106113677910173) (lf 8486340043499488362550) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 15435907174) (lf 13624713411) (lf 13624713411)) (node (lf 16175177901) (lf 7453205256490795139080) (lf 16175177901) (lf 16175177901)) (lf 1080976068271767563))) (node (node (node (lf 1122313) (lf 9150503880653881835548) (lf 1122313) (lf 1122313)) (node (lf 12483674274) (lf 8486457139288823463994) (lf 12483674274) (lf 12483674274)) (node (lf 14832738445) (lf 1103490769752735756) (lf 14832738445) (lf 14832738445)) (node (lf 1153058410315284696) (lf 101164465848332) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3422724115) (lf 8043735273822407524396) (lf 3422724115) (lf 3422724115)) (node (lf 12148170915) (lf 8855473088855513284672) (lf 12148170915) (lf 12148170915)) (node (lf 50033349713947) (lf 1130507971080994852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 7305703374689027883040) (lf 3293463) (lf 3293463))) (node (node (lf 972878685320413320) (lf 1080962874132201524) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4161232922) (lf 9150593979034708475980) (lf 4161232922) (lf 4161232922)) (node (lf 57181383442500) (lf 1103512763877933126) (lf 57181383442500) (lf 57181383442500)) (node (lf 1116978477548142603) (lf 118759604682840) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 11208532131) (lf 1008906378532159542) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 8855473103149164445786) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927727) (lf 7453277314084833198088) (lf 7449927727) (lf 7449927727)) (lf 1106026)))) (node (node (node (node (lf 548875) (lf 1117015860944044043) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 123157516910646) (lf 11611185285) (lf 11611185285)) (node (lf 12027736542807803314182) (lf 1117019159479009382) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 974947) (lf 882780300735184904) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 8486511165991677591580) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 1080966172667363386) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1130491477466808342) (lf 1728595) (lf 1728595)) (node (lf 7919747134) (lf 972878684514615316) (lf 7919747134) (lf 7919747134))) (node (node (lf 117110136283283) (lf 8855446056262632734764) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 15033172040) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 1130534359494672422) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489035404) (lf 12080463924) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 864796144299262110) (lf 8412724220483030745172) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941383) (lf 7305541231908302716936) (lf 135805726941383) (lf 135805726941383)) (node (lf 954863185621057590) (lf 999906876395864132) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 1089541) (lf 8412526031313100505116) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 8486529194683838267446) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745161) (lf 138001058430984) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056419) (lf 6124985642184786214924) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 7084369473998944649260) (lf 647215) (lf 647215)) (node (lf 62126769446929) (lf 9150503900445091135552) (lf 62126769446929) (lf 62126769446929)) (node (lf 48384216547348) (lf 137999849668634) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293443) (lf 7305658333195195957270) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 8043600170231632674868) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 125351439925320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332622901280) (lf 134704671424600) (lf 53332622901280) (lf 53332622901280)) (node (lf 3211615) (lf 972868785957175334) (lf 3211615) (lf 3211615))) (node (node (lf 14966579351) (lf 9150611980239078457396) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 14630600794) (lf 141300197695665) (lf 141300197695665)) (node (lf 66528037642341) (lf 7231799291609604079624) (lf 66528037642341) (lf 66528037642341)) (lf 116557292929096))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275492) (lf 954865381221662778) (lf 101166882275492) (lf 101166882275492)) (node (lf 5167988804) (lf 1103463281961631756) (lf 5167988804) (lf 5167988804)) (node (lf 974903) (lf 909804095509053452) (lf 974903) (lf 974903))) (node (node (lf 9731940489) (lf 9150449846254446313516) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 8486484164185122619456) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 1130507970812559392) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 87967909806106) (lf 3260687) (lf 3260687))) (node (node (lf 12416360585) (lf 8486367063997741006900) (lf 12416360585) (lf 12416360585)) (node (lf 12953526453) (lf 119860458373196) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 1103492972534120516) (lf 7181475939) (lf 7181475939)) (node (lf 819740897712504843) (lf 104465953521726) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 10805813393) (lf 864791188845625398) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 16643981418) (lf 14161600707) (lf 14161600707)) (node (lf 1080994217999302828) (lf 7305649318299359805448) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 981901273039798283))) (node (node (node (lf 1188989884648439812) (lf 954848890023739420) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3221594124) (lf 123157785346106) (lf 3221594124) (lf 3221594124)) (node (lf 8707854107422429315212) (lf 1130525561656688652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153058410180837560) (lf 7453376395475658784780) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12013707411) (lf 8855392013067104190508) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 9150666030031676768320) (lf 12282388627) (lf 12282388627)) (node (lf 50033282596890) (lf 1103503965503078436) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244315) (lf 999900283084193824) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 8265060178308352278580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 8855473095452583051340) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 1130534361910591562) (lf 125909316706469) (lf 125909316706469)) (node (lf 1116987273641295883) (lf 130854232637544) (lf 1116987273641295883) (lf 1116987273641295883))) (node (node (lf 1368227) (lf 1080963973643829302) (lf 1368227) (lf 1368227)) (node (lf 125907840311491) (lf 9150666044325327929434) (lf 125907840311491) (lf 125907840311491)) (node (lf 131957436235950) (lf 882806691161735176) (lf 131957436235950) (lf 131957436235950)) (lf 16643981323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018060974129252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 131953610063926) (lf 15369281669) (lf 15369281669)) (node (lf 126457193447558) (lf 1103463281693196296) (lf 126457193447558) (lf 126457193447558)) (node (lf 811059) (lf 8191246156226359771144) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 1026906484061798428) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 12885491776) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1103489670912180246) (lf 14698586323) (lf 14698586323)) (node (lf 17249018081) (lf 882786897804951572) (lf 17249018081) (lf 17249018081))) (node (node (lf 12147925125) (lf 9150611975841031946284) (lf 12147925125) (lf 12147925125)) (node (lf 65425170161687) (lf 16107044936) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510338127) (lf 1103490772168654896) (lf 6510338127) (lf 6510338127)) (node (lf 3342661) (lf 972878685722574886) (lf 3342661) (lf 3342661))) (node (node (lf 4228128799) (lf 8412697181293080428596) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 8486529211176512684116) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846534) (lf 630578721601978376) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 12482723851) (lf 972886378143219782) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 4630585349) (lf 819740898920677404) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1035927976967716918) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1103490769484300296) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 8264961094718503436332) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333678096) (lf 8412670166292385923136) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 117112149942421) (lf 134703328296986) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 882787997316579350) (lf 3227913) (lf 3227913))) (node (node (lf 10805764245) (lf 819754095341912116) (lf 10805764245) (lf 10805764245)) (node (lf 9076653868811560468630) (lf 1080990361923141704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321433) (lf 138004682702958) (lf 15101321433) (lf 15101321433)) (node (lf 3342697) (lf 891813893100847152) (lf 3342697) (lf 3342697))) (node (node (lf 35736342749213) (lf 9150666023434607001652) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231119008) (lf 126458870415456) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860028488) (lf 720650709317664776) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 126452897726536))) (node (node (node (lf 73735) (lf 954848888547246108) (lf 73735) (lf 73735)) (node (lf 101166882259080) (lf 1026922976333332538) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758980293) (lf 137998104739852) (lf 13758980293) (lf 13758980293)) (node (lf 16577781943) (lf 7010483400919983849484) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456905) (lf 1008900880974020652) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 8412724209487914467392) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 1130514567882424352) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195157) (lf 108863999754266) (lf 3195157) (lf 3195157))) (node (node (lf 14563942537) (lf 918833285130944564) (lf 14563942537) (lf 14563942537)) (node (lf 1581241) (lf 13691076684) (lf 1581241) (lf 1581241)) (node (lf 15504023779) (lf 134703328591940) (lf 15504023779) (lf 15504023779)) (node (lf 10469212171) (lf 972885284000301124) (lf 10469212171) (lf 10469212171))) (node (node (lf 123705863938193) (lf 8412580088802280210486) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 1008926170412744794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929871) (lf 828753600028393480) (lf 62129856929871) (lf 62129856929871)) (lf 1080980466318344203))) (node (node (node (lf 106507) (lf 123155772080156) (lf 106507) (lf 106507)) (node (lf 11879686285) (lf 136351925076026) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 1103472078591655956) (lf 6375989319) (lf 6375989319)) (node (lf 2056429) (lf 972854492306014220) (lf 2056429) (lf 2056429))) (node (node (lf 945853788350218387) (lf 125355869110316) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1482805) (lf 1026932871938015304) (lf 1482805) (lf 1482805)) (node (lf 1126021967399051466) (lf 134702523793446) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3244321) (lf 7969885240535582031904) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 116560312827956) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356211759) (lf 119860995244116) (lf 35738356211759) (lf 35738356211759)) (node (lf 9003074083391570215076) (lf 134705073422430) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 12080021515) (lf 891817186803892286) (lf 12080021515) (lf 12080021515))) (node (node (lf 1859747) (lf 8265060179407863906358) (lf 1859747) (lf 1859747)) (node (lf 125907840311429) (lf 1035951066711900256) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974385) (lf 101164197412872) (lf 1974385) (lf 1974385)) (lf 1026940570868416602)))) (node (node (node (node (lf 1597573) (lf 136347495776267) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 8486484158687564480566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 137997836304392) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056437) (lf 8191327221019652587528) (lf 2056437) (lf 2056437))) (node (node (lf 918828892453732493) (lf 8855473069064303984668) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1958063) (lf 1035933474257174592) (lf 1958063) (lf 1958063)) (node (lf 14698569875) (lf 1103500666028621846) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 909808495569223700) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670533) (lf 1080958476085968940) (lf 117108525670533) (lf 117108525670533)) (node (lf 531454995955236886) (lf 1035947767908483144) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15034212570) (lf 1103503966308384816) (lf 15034212570) (lf 15034212570)) (node (lf 3260743) (lf 7305766428382346068006) (lf 3260743) (lf 3260743))) (node (node (lf 6375596059) (lf 8412724202890844700724) (lf 6375596059) (lf 6375596059)) (node (lf 35738289045536) (lf 1035944469642133588) (lf 35738289045536) (lf 35738289045536)) (node (lf 1108016365720617126) (lf 7231790284410349322248) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 105562176553024) (lf 8191327257303536304202) (lf 105562176553024) (lf 105562176553024)))) (node (node (node (lf 2483200005) (lf 8412535038512355262492) (lf 2483200005) (lf 2483200005)) (node (lf 12416589991) (lf 9150666024534118629430) (lf 12416589991) (lf 12416589991)) (node (lf 120410282221763) (lf 1103500665089097736) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 8191020978444014092300) (lf 2007269) (lf 2007269))) (node (node (lf 95668115996806) (lf 9150404810258172526636) (lf 95668115996806) (lf 95668115996806)) (node (lf 12953460911) (lf 119859653066816) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406084) (lf 138002265882650) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 972859989864153110) (lf 3178765) (lf 3178765))) (node (node (lf 12416458903) (lf 102266661453876) (lf 12416458903) (lf 12416458903)) (node (lf 136901614297269) (lf 1117024657037197384) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305049) (lf 1130514569895690302) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 7969885249331675054128) (lf 3219847) (lf 3219847))) (node (node (lf 10625612834976808796176) (lf 7822257256844736544822) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 126459138850916) (lf 4765294659) (lf 4765294659)) (node (lf 7382851658) (lf 6125039683181291503624) (lf 7382851658) (lf 7382851658)) (lf 1008918473160097803))) (node (node (node (lf 1122439) (lf 1035913683047874588) (lf 1122439) (lf 1122439)) (node (lf 102266259734690) (lf 9150503897146556252218) (lf 102266259734690) (lf 102266259734690)) (node (lf 130305886871693) (lf 1130500272888872972) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121139304) (lf 828753600296828940) (lf 8121139304) (lf 8121139304))) (node (node (lf 1450129) (lf 112161729380396) (lf 1450129) (lf 1450129)) (node (lf 3959873587) (lf 8486529200181396406336) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 1130534359092019232) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162391) (lf 738678306798600224) (lf 3162391) (lf 3162391))) (node (node (lf 972865490509791368) (lf 1008905279020531764) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1531963) (lf 9150566957436944203852) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 1103503967784779846) (lf 15504007331) (lf 15504007331)) (node (lf 1026906483658555403) (lf 972886383511928902) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 8265006124671624773776) (lf 918834384642572342) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042021443) (lf 1026940568922259546) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076833871) (lf 7969741112153366380552) (lf 61030076833871) (lf 61030076833871)) (lf 15033491552))) (node (node (node (lf 42334217707533) (lf 131951865233436) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 8412724206189379584058) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101173905) (lf 138001058529300) (lf 15101173905) (lf 15101173905)) (node (lf 2105565) (lf 828750302298767380) (lf 2105565) (lf 2105565))) (node (node (lf 46732801122309) (lf 136350985551916) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140413874196) (lf 981901273039798344) (lf 29140413874196) (lf 29140413874196)) (node (lf 14832853205) (lf 1103490771497566246) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 972878685588357156) (lf 3227943) (lf 3227943))) (node (node (lf 15944663597068) (lf 8486457135990288580660) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691405495) (lf 14227947604) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616103) (lf 138004682096744) (lf 61029942616103) (lf 61029942616103)) (node (lf 98965107064884) (lf 8781650082664010203198) (lf 98965107064884) (lf 98965107064884))) (node (node (lf 55528894341157) (lf 9150503894947532996662) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 1117015860944126048) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584202800) (lf 7969849198544423469064) (lf 7584202800) (lf 7584202800)) (lf 1117012562409111559))))) (node (node (node (node (node (lf 548869) (lf 1080987063388209163) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 954863183674900534) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359235) (lf 1117018059967381604) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177905) (lf 7453367386077380771848) (lf 16175177905) (lf 16175177905))) (node (node (lf 95117487743109) (lf 8855419025868775440412) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 1035930175990972474) (lf 4228259887) (lf 4228259887)) (node (lf 16107798672) (lf 134700107366420) (lf 16107798672) (lf 16107798672)) (node (lf 7986864191) (lf 747678908983590932) (lf 7986864191) (lf 7986864191))) (node (node (lf 14295408787) (lf 9150566939844758159404) (lf 14295408787) (lf 14295408787)) (node (lf 9002839869819446395028) (lf 1080980466318344264) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101304989) (lf 134701315325990) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 891802893152731172) (lf 3244337) (lf 3244337))) (node (node (lf 120957017759892) (lf 123157382692916) (lf 120957017759892) (lf 120957017759892)) (node (lf 7084410014100092207262) (lf 981901274113589332) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407143526599) (lf 6124949611188743929864) (lf 131407143526599) (lf 131407143526599)) (node (lf 1116991672695062580) (lf 8781541999571487998020) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1597587) (lf 9150359765465805717532) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 1008906379203444790) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745221) (lf 1103478674856214536) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023651) (lf 666609712409772044) (lf 2023651) (lf 2023651))) (node (node (lf 385031) (lf 810742498040643628) (lf 385031) (lf 385031)) (node (lf 35737416622125) (lf 8043699256020504772672) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 134700912082970) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 7305631311597431685142) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856606773254) (lf 7527091336166825705524) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669463) (lf 1080987063388209224) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 134703329247300) (lf 1843297) (lf 1843297)) (node (lf 3293515) (lf 7969885243834116915238) (lf 3293515) (lf 3293515))) (node (node (lf 12819112095) (lf 8486529193584326639668) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 123159932829786) (lf 106115691323553) (lf 106115691323553)) (node (lf 66528037642343) (lf 666607518621007880) (lf 66528037642343) (lf 66528037642343)) (node (lf 1080969471201902603) (lf 1071978764487688286) (lf 1080969471201902603) (lf 1080969471201902603)))) (node (node (node (lf 10000375941) (lf 837755297430192156) (lf 10000375941) (lf 10000375941)) (node (lf 12416491657) (lf 8412580091001303466042) (lf 12416491657) (lf 12416491657)) (node (lf 14631395522) (lf 137997836943368) (lf 14631395522) (lf 14631395522)) (node (lf 8121147495) (lf 101164465209356) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 105564659515436) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 131954281152576) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 1130500274231050272) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 891800691847462938) (lf 3162383) (lf 3162383))) (node (node (lf 10805747849) (lf 7527136372163099492404) (lf 10805747849) (lf 10805747849)) (node (lf 16711622839) (lf 954875278302806092) (lf 16711622839) (lf 16711622839)) (node (lf 9445746397716005191840) (lf 138001460822078) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 774704900767711243) (lf 882809992917844030) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 123705863954589) (lf 837769593363054646) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 131956831289446) (lf 14161584323) (lf 14161584323)) (node (lf 15906676941) (lf 8191075019440519381000) (lf 15906676941) (lf 15906676941)) (lf 1117004865827602443))) (node (node (node (lf 1188959098322862084) (lf 116558702215196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 954865382698156090) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 1130512367516958732) (lf 15906480269) (lf 15906480269)) (node (lf 1153058410315284664) (lf 1071957875780075532) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 8265096202707324796972) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 9150620994035402981440) (lf 12148170899) (lf 12148170899)) (node (lf 51683154083914) (lf 1103489671851704356) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326231) (lf 792721502327144480) (lf 3326231) (lf 3326231))) (node (node (lf 50029725442067) (lf 1116991671688036404) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959832602) (lf 8486529206778466173004) (lf 3959832602) (lf 3959832602)) (node (lf 57181383442468) (lf 1130534361642156102) (lf 57181383442468) (lf 57181383442468)) (node (lf 1008900880973791243) (lf 1071975470918910040) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 1351843) (lf 1026920777310076982) (lf 1351843) (lf 1351843)) (node (lf 55531042021381) (lf 9150621008329054142554) (lf 55531042021381) (lf 55531042021381)) (node (lf 132507192058031) (lf 7969786148149640167432) (lf 132507192058031) (lf 132507192058031)) (lf 868363)))) (node (node (node (node (lf 286739) (lf 1035953267681312868) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 125356540198966) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106405347334) (lf 9150666050922397696102) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 974931) (lf 8781532959386884407304) (lf 974931) (lf 974931))) (node (node (lf 95118293049477) (lf 1008892085552283676) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 1116994970223198266) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1130494776001740822) (lf 6107603027) (lf 6107603027)) (node (lf 7919616062) (lf 7305793440084505690132) (lf 7919616062) (lf 7919616062))) (node (node (lf 10537312389) (lf 9150593961442522431532) (lf 10537312389) (lf 10537312389)) (node (lf 34638307680295) (lf 15301640264) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 134702523875376) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 882806693175001126) (lf 3195205) (lf 3195205))) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 8486511196778003169364) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726941351) (lf 7453115184498247565320) (lf 135805726941351) (lf 135805726941351)) (node (lf 12214919222) (lf 7969903275824812474438) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 872488965) (lf 8486313007608072929308) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 1026920777712959542) (lf 12282355879) (lf 12282355879)) (node (lf 468422744657674248) (lf 1103486371437723656) (lf 468422744657674248) (lf 468422744657674248)) (node (lf 2056403) (lf 6493920523659648335884) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 819749695013699628) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 116561118134336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734747664404) (lf 138000520839194) (lf 46734747664404) (lf 46734747664404)) (node (lf 3318163) (lf 747680008495218710) (lf 3318163) (lf 3318163))) (node (node (lf 12282224791) (lf 8264961099116549947444) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 1080989262411497544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510329888) (lf 138003608961118) (lf 6510329888) (lf 6510329888)) (node (lf 3277151) (lf 999890383721447462) (lf 3277151) (lf 3277151))) (node (node (lf 14966841503) (lf 8855473082258443518004) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695649) (lf 131956025983066) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454227529) (lf 7305586267904576503816) (lf 62129454227529) (lf 62129454227529)) (lf 1105992))) (node (node (node (lf 13221666949) (lf 8043645193033766928412) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 12482838586) (lf 96768164659336) (lf 96768164659336)) (node (lf 5167988748) (lf 1130484879725854732) (lf 5167988748) (lf 5167988748)) (node (lf 7986798647) (lf 1071933684510310412) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 954857684640268332) (lf 10805715085) (lf 10805715085)) (node (lf 16174817457) (lf 981890278997311552) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769417) (lf 1103489671583268896) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 101166210138138) (lf 3293455) (lf 3293455))) (node (node (lf 14563844233) (lf 864790091615698996) (lf 14563844233) (lf 14563844233)) (node (lf 1515701) (lf 123158993305676) (lf 1515701) (lf 1515701)) (node (lf 7181492323) (lf 1103500669115629636) (lf 7181492323) (lf 7181492323)) (node (lf 864776894657298443) (lf 1071961177267748926) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 12953329821) (lf 7822284278442500816950) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 136355548954736) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 7453223270889304653832) (lf 1957999) (lf 1957999)) (lf 1026937272333533268))) (node (node (node (lf 1188989885118226438) (lf 8855392004271011168284) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3020193804) (lf 125356808634426) (lf 3020193804) (lf 3020193804)) (node (lf 5302214727) (lf 134699570495500) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 7969885229540465754124) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 9150539918246993887276) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 954875276826345544) (lf 12550824099) (lf 12550824099)) (node (lf 121510733439179) (lf 134701181108260) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277083) (lf 101165808025632) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 918833287144243252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 9150621000632472748108) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 1103503968992739416) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 819754097288069172) (lf 7305793463174249873470) (lf 819754097288069172) (lf 819754097288069172))) (node (node (lf 12013854883) (lf 1116992771199664182) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 8486529217773582450784) (lf 125908377182403) (lf 125908377182403)) (node (lf 16108085422) (lf 891813890416492552) (lf 16108085422) (lf 16108085422)) (lf 1008926169741606919)))) (node (node (node (node (lf 1106053) (lf 1117018059967332363) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 136351656640566) (lf 125906229502117) (lf 125906229502117)) (node (lf 15436669062) (lf 1130484879457419272) (lf 15436669062) (lf 15436669062)) (node (lf 679987) (lf 891787499989942280) (lf 679987) (lf 679987))) (node (node (lf 774704907479523460) (lf 8855464061865049227292) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040468655) (lf 981890277923422272) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 1103490770423824406) (lf 14295916739) (lf 14295916739)) (node (lf 17249018049) (lf 7969885233938512265236) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408773) (lf 1035922479409578028) (lf 14295408773) (lf 14295408773)) (node (lf 65424633159703) (lf 16643981384) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 1130512369932877872) (lf 6510338079) (lf 6510338079)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439))) (node (node (lf 6375612447) (lf 981883681927544884) (lf 6375612447) (lf 6375612447)) (node (lf 35738289045536) (lf 1026937270387376212) (lf 35738289045536) (lf 35738289045536)) (node (lf 1108016365720846502) (lf 666607513386516488) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 102261695397899) (lf 999907975907491910) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 1409392645) (lf 7822239228152575868956) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 8855473083357955145782) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 1130512367248523272) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 8486322023603420708908) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 8486457142587358347328) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 138001863180314) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 7969885235038023893014) (lf 3260681) (lf 3260681))) (node (node (lf 10134659209) (lf 8855256909476329340980) (lf 10134659209) (lf 10134659209)) (node (lf 106115288719541) (lf 1117019159478976584) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821471) (lf 1103489673596534846) (lf 17248821471) (lf 17248821471)) (node (lf 3285391) (lf 972878686393663536) (lf 3285391) (lf 3285391))) (node (node (lf 35736342732817) (lf 7084387493895012302902) (lf 35736342732817) (lf 35736342732817)) (node (lf 1153027620231053472) (lf 15033253984) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 61030076801099) (lf 891787497707880456) (lf 61030076801099) (lf 61030076801099)) (lf 9060565064))) (node (node (node (lf 188423) (lf 10469572636) (lf 188423) (lf 188423)) (node (lf 12550791341) (lf 1035930175722291258) (lf 12550791341) (lf 12550791341)) (node (lf 14832738507) (lf 1103469879031496716) (lf 14832738507) (lf 14832738507)) (node (lf 2039929) (lf 7305631306099873546252) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 1035922479140896812) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 1008911876761583680) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 1103500666699710496) (lf 15101272277) (lf 15101272277)) (node (lf 3227925) (lf 891820483057057818) (lf 3227925) (lf 3227925))) (node (node (lf 14564139169) (lf 954862082686779444) (lf 14564139169) (lf 14564139169)) (node (lf 16711688377) (lf 131955086458956) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 1130534361507938372) (lf 15369789635) (lf 15369789635)) (node (lf 981870486713761803) (lf 999906881764573252) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 123708011454621) (lf 8486367065097252634678) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 8855446081551400173658) (lf 1613893) (lf 1613893)) (node (lf 62129856929839) (lf 7231871349203642138632) (lf 62129856929839) (lf 62129856929839)) (lf 1117009263874179083))) (node (node (node (lf 221195) (lf 125354795368476) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 8412697184591615311930) (lf 11611185293) (lf 11611185293)) (node (lf 7449731143) (lf 1130494775867523092) (lf 7449731143) (lf 7449731143)) (node (lf 2056413) (lf 675621314945531924) (lf 2056413) (lf 2056413))) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 1035940071326974024) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126020867820241098) (lf 138001058676774) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277089) (lf 891800694129475616) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 8043735278220454035508) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592311) (lf 123159530176596) (lf 4362592311) (lf 4362592311)) (node (lf 1099008066820014244) (lf 138003608305758) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1008905281637974068) (lf 8781541996272953114686) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 1351717) (lf 8412634131997808754742) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 8855473106447699329120) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856913457) (lf 1071957875511640072) (lf 62129856913457) (lf 62129856913457)) (lf 1026940568519524363)))) (node (node (node (node (lf 1204359) (lf 1117024657037197323) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 981884781439172662) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1103469878763061256) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 972852293282758664) (lf 2007267) (lf 2007267))) (node (node (lf 918828892453707908) (lf 9150620974244193681436) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226791) (lf 105560230395968) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 1130525562327777302) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1157561459784024256) (lf 972858890352525332) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 117110136348821) (lf 1116987273641803820) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 1117012562409111624) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160269373598) (lf 1130525564072607792) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293511) (lf 8191210143922015158310) (lf 3293511) (lf 3293511))) (node (node (lf 4228112407) (lf 8486511179185817124916) (lf 4228112407) (lf 4228112407)) (node (lf 4362469408) (lf 8855473099850629562452) (lf 4362469408) (lf 4362469408)) (node (lf 9076870067985174806694) (lf 7305577260705321746440) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 12886007872) (lf 972888577166475338) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 4630683653) (lf 8486322014807327686684) (lf 4630683653) (lf 4630683653)) (node (lf 11879637129) (lf 864793387868880954) (lf 11879637129) (lf 11879637129)) (node (lf 119860459299010) (lf 1130522262853320712) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007253) (lf 666609717644263436) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 837764093523214380) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 123158187999296) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406036) (lf 138003608223770) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 999881587628425238) (lf 3195149) (lf 3195149))) (node (node (lf 14563942551) (lf 8412553066105004310580) (lf 14563942551) (lf 14563942551)) (node (lf 12953526455) (lf 116561923440716) (lf 12953526455) (lf 12953526455)) (node (lf 15101304993) (lf 1103500668712976446) (lf 15101304993) (lf 15101304993)) (node (lf 112159246352395) (lf 891809490222497840) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 10625756950164884652048) (lf 102266795671606) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 15301689444) (lf 5033730115) (lf 5033730115)) (node (lf 7181451338) (lf 6493974564656153624584) (lf 7181451338) (lf 7181451338)) (lf 1026932874287022156))) (node (node (node (lf 1237127) (lf 85769021095964) (lf 1237127) (lf 1237127)) (node (lf 11678351522) (lf 116560715481146) (lf 11678351522) (lf 11678351522)) (node (lf 14832738501) (lf 134702523580428) (lf 14832738501) (lf 14832738501)) (node (lf 8121139288) (lf 7305658327697637818380) (lf 8121139288) (lf 8121139288))) (node (node (lf 1204243) (lf 918828889097732140) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 1026926275271098432) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 1130494776941264932) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 828753601639006240) (lf 3211543) (lf 3211543))) (node (node (lf 972878685320429716) (lf 1026919677798449204) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576115739) (lf 8486511192379956658252) (lf 34638576115739) (lf 34638576115739)) (node (lf 1035953273856082082) (lf 1130525565549002822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 1035913685262712860) (lf 999907981276201030) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 1335331) (lf 954863182198407222) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 8855464095949909688410) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960527) (lf 747672311913824264) (lf 7449960527) (lf 7449960527)) (lf 15033171979))) (node (node (node (lf 42334217805837) (lf 136349911810076) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 1008908578226700346) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174915729) (lf 1130507970007253012) (lf 16174915729) (lf 16174915729)) (node (lf 2007277) (lf 7010483405318030360596) (lf 2007277) (lf 2007277))) (node (node (lf 10182981046450943836164) (lf 8265123224305089069100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557064724) (lf 1008922871206674504) (lf 3557064724) (lf 3557064724)) (node (lf 14832853197) (lf 1130512369261789222) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 101166076461092) (lf 3260711) (lf 3260711))) (node (node (lf 17594132365324) (lf 954862084163272756) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691405487) (lf 131955623329876) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 5460866824533992112136) (lf 57731273252903) (lf 57731273252903)) (node (lf 98963160465419) (lf 1071961172301643838) (lf 98963160465419) (lf 98963160465419))) (node (node (lf 10773348923200854310916) (lf 116560447045686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276495052932) (lf 1035953265735155812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584153648) (lf 8191210127429340741640) (lf 7584153648) (lf 7584153648)) (lf 1117012563415990362))))))
set_option maxRecDepth 524288 in
private def p32192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c454785ad15010b7e393852105be1874318862d0cea19c46598cb1048632ac2b88a8103fa25047f48339149243761bb89c6a1b70ddc1cc4521995e0b7c3938cb30ce2099c337867321b602d405d90dd195609a462a8263053a006c661809b012e1a2465f852108f62a341558a4903ae0eda86ec67104ce435286dc67121b3099c13050d79a7a11cc6a450d583ce098a393d0a5196110ee1aa83b285bf0d9c16f82dd04ce19bc338826304c2006c01481e703da02d41418291053a111c6558cad195e330c65e826900b2088c03c847318aa1c0404d873108921c9c21d83bf08c632da869c42b006a01aa868c3451961433e14a909086c70b741bd83628dab1b5439e86b2a19b0b641b150cb891e18627e7cfcf183943263168625218f166c2f950c5854a4242859c47508e242ca84cc0cd2131430e059902ca15f19c485750c185b20be2633cc67217f00bc03350bd805e020a85dc7390df942e637a90b78e721ad285ac1730379429e02c90a6a16734047f58cfea163015c83850a981d232b2848d09120d6429485450af871a0cfc1c850ad84ca00a42234c678cde3fac221845918cd42ae57185d915c9429633883552149302e2fb857d181542a6845829b20a9429e0188066a14b0d141c450558ce218c431281a720aa0cc41c85091a0d642426accd010b0a356235fc73d0d7d40ce81982b0a14733fc2bd8d089ac716142be8d62a14319bc6568cbd0b0a3fac65d509f8092025a848c1ab0ce20a6c1308265072208048485073a0e61bf284ec1d70771426e363873b0d7942660208096a12f208c41781fd11251abe33885d3150d1a8e23984771ab1001e37d87010d461abc358871f000d1c6e36580ae8d5302bc36386cb0d461aa4358871b000f001c0355095815e102c36590938e721c6a848c3230499423e38087310e3d423602c805b19fd41063379040a0df088c074906f0dfd422e33986710c62189419883b9071142261e08410a10f077c132507ba0f641ac338829b04c209dc1c68391067e0932842c5251a3d345e337847308ee34647f58d16a1073f2466350818cde149283fc0db017941f67f58d5ea0f74184821507999763fac65e507780ce000c09342b3856602ba382c6bf0e7a1c12838d071015d41d639c86e095cb2ba42ed8ae4a0e71ce436550718d9a41be7f1812685671b3c159870b8d5e1c2a003c007081541b639d86dca0d70a7c822506780ae00cc063905f80ce40be057902f0d611bbe39b86eea08b19c482250378ce240dc14f904583da099281bd06b19e234340f080592086099c3389045014202a40c7903719ba0e9c691829b07220e34186839320cd411682f8d23208609d4822505fa0d633c468681e12086099c14d8cc300ee417c83680cb19ba415469a505f8ce20a6c132802120be40ac05e81af1af141b614280590ce202bc81a86cb07261aa41c486fd061a088a835d04504ee410a834c199024d419e1578fe70445419639d86faa0c71cf4375504598e2410c83083a719ba030c81b829500ea099c338866f04e6099467880290072330c0ba80810d7a1a8c3749045071a06bc0d584471af232946b680e909c605b2822d043208a418633a867105020a6c82d505fa08619d433880b3016a0e3416380d320bb0a0482dc1e704c91c5e39d8716874f069c3388295074e0e3282cc6f1037d415e1c88295077140a6318862500be01841989028a0ab19c40d383a30719414e05786cb20a31aa43708128a09f1b8c39b86fea09b049c033904b8dba1cec35850498e7a1b52823c345066141161d08d34a08719c481c504188b2110a81fc6af0e0140f62a685b8a0771c0405786af0d9d40e614d8260a06f06446615035855e40ce05790318e0640be39d86c6a05b011c04b502b8cde11d42388d671fd635b2814c671016e02e41c850278c961a32812c2131fd1408e322865c871718b4312859687130e2c05d8388a0430db4326868c83e30a8c2f941ef83de07c431c4ffd8a1a3ff280fc0f702b94076322868ea033190480c501b81b6077280cc2e10609405e31d86930ccd199631d86930cc9405631d83490cd5404e0f4802aa023044431d82e306a60c12807c1cd0226061a806c1b90735402e1a79006a013193434750078c7e0b8c08c8304a00b18ec1ab8668a00718ec33250018ce20dac177825e9fff143404581d503113ff60e9808b03113fee316861f1f853fe614c825e9fef189c30f84d50d2a19927fac64d06ee0c627f9c019004e0fea7f8c36b03ce3fbe14d825e9fdb0f2c21f4feb8796111a7f4c64106960c0a336c6950cd93f9e37d873b0e053f9638e8fe38e6e1b8a0f5c2e3060507a60f481eb0c713f8603184129fbf06a428f4fdd8d2e19b27edc6510cd53f6605880b703b93f5e31d866c9fab14e42454fd38a8a14fc3424fd18a6e14cc3424fcf9876138c6214fcd8c82084c2bb4fc7878a3f1a7e5c063078610527e4c1a90a7214827e3c455087d3f1610d8209005518be2e5862f0c423f0e28686849f8310d42734fbf853a09827dec4350b793eee28286849f7310d42764fb78b223eba7dac6290c421a541a484db0cd13ece324865e9f63125c24c802a8baf197c30882f88bab17542eb80ae9efb0b747b9c36f06c13c7e7be8f730b0a3c7a7d7c1ed053208d27d6ca95099e2afa7d5c9e1099e28327d4c2ab04d5) (ReplayFast.packedGroup 6 0xe4c36e86711a8241441cb8285051a338c82d4397a17a015483782250e021cc438f90771a7a11c41cb50778cde3fac2238d3b077611d4208506f817615e42f98d4920d715f46a3439780ee063c02a86cf015e03241cb5051a17a063c02a906f017619c4142828d1a22338e6a48ce304c1350636e8227024a02ec338905507120c343718285051a331c66e904319c70b142f74c7f9a86415466c49bf8dba0494318862506da0cd44df46e3831e015486886e30e6e1bfc2904c77997e06a465449bf86260dcc33889be8dbb089c09280bb0cde18c43128671195a331482a81a9066a33e468286dd0e12138c8568d00948b0ddc4df470986ee43c236ec227198a06a468290b30176049482a8cf90c62189419a8cad00ee063c02a866f0ce21b7468685ef0bea0994130802904ce111c68084e30dc20b2467980c9050e0aca370c66f0ce2274c1bd8a448dbb089c66281a91a0a02ec092905506f31a2467c422786f2089c36e86e1061a2a3467b46e18dba1b841bc8227215232b405d906b02ea43a462d46dd86f206cc09290a52115089e3398671044e0c341c481b30dba42941dc46dd844e0c34063818f00aa2a3465880e921ca338c35a86b10e761b7409446b580aa42fa1bcc6e1018e063c02a83790d6a44043848cb31a2203a4868906b0dba05c40ba873b1a8231843588069208a00cc6724709831e0de435a80c721e91ad61bc86e1018e02ec6568cf901d231fc835870918b50de60d9812503621b8406380bb0d6a32b467c8c7f18b60de4384c17102e631dc861826700aa43a413b8cf319be0a1c01982af00ce1bae85b870686f331fc62d8cad0dc2031c0c780bb0ce206f437586f706f21cdc384826121d2099c1578cf298ff32b403b86e1018e063c05d867102ea06f437b87370d860984133802f01011bae07480770dd605aa35ac0c7031e01541898cb301d21ad40b8905103791ad618986b48dc319c41c986e1061a0e2483b831321fa1ad685e8d41196603a403b81b3024a06c406380550cde31fc03486b10e761a8400a83bb088e147469e85270d6931fe059802d005e00d463090ff1a711ad66598077018e063c02a80690d621ad439d87390d421bd400a81bf077e31fc69c50bd817619c48434d41836604940d8866f217a34e42148d410a6a147285eccb301d201dc063818f0166015409486dd0e761af43788c7f037e149c242844908c642f46304c7f816605cc0ba8c7f18c2011c87fc463013143f6338830d07120c4c65980e9018e063c02a817121fa06fc828d0510de943f60d98671061a0e2409281b10cde43f2037c05500dd1bae33786eb0e7a1bcc0df90fd8a4e147283bc3930ce21b84186838906ee33e2370c0c7031e01543708227195a434436e873b0d6241dc66f90bf8066019a83bc0c701660154033802d005e316c13b809699c300bc87e4227831e44046708caf044e43946554227818e063c05d805503c2413483b828d0e62330c380822699c3063c8808ce1018e015486886dd0e761ac487f90bf18b944060638285209943fe02a818f21a21b8c39b86ff0dba1cec35880c701764134033828d000a00cc87d8227844e15e42f950fd82ea020287dd0e519e11b86370867703660624670c055031e43ec86886dd0e761ac4063818f017601548268067050a00cc8748ce0a1f7031c0c780bb209a0a148748cae8dc319dc0d9818902e2031c092818f00aa32b403b80e921a21b8c37087370e721b34376816b02da43ec8208d00a1f701dc0c786310c4a138c68281af066a33e43938371086e02ba87cc05520bd434e02a90d2a16719bc85950f7872a0ad287ac28b2099148605d8520a09b015483b87310e02088c0078005209941de02a86b90dca41da879c479205541ce8398228a1e319bc33883731381334e66a8feb19a543be5718ca4a1db43a462850eb8cde11c423a8c9b1fd6326282dcd1106263242670c67120b63382872c1e721c91c4639c87108e431c3439050e98ce209d4130509ba13602ba873c6c9015d4396338827304c5438e85c81bca1c30dec51b50df8c5a189486f50dda16e1b02868c0e9024d427e3388ae8a0d701540638193037a049c83a86f4a0c3131c2a3504581a209ec84f4ae983da0a6413246ad8e621ab2571c6050bdd2a3633883a10711292636780ae93b30e9c830491785b20bea393c3930ce2276216fc7270ce232cc48b82df072627664ec90dc85bf19cc16f87271966245c21d89c78ce2271a48bc9170e4e18c4312822f1181245e82289171959271e4ec8a48922f0b7c3938673043e10ec3938cb30ce2245c524837721a2271a48bc727196618c431289d911830d14197461d80b21486338908704450b7e16f85210ce218741c483a11961187616f85210c3a0b04821461d85be148486786310c4a19c41c681ab20d6429419845218a4232cc1b985211966187416089d9056e0b143188625122e08cc19788c11981245e2f590ab1985187665985210c3a18c431686250cea0dcc1bd88c911720b3c19f891d065e08dc1198cc10ae2245c2d0891293b30dec1b989d8918318b430e82430cea15c4460823d0c4a232456f82c5056e2ba42d090df15c523061608357059e247448985ad123d148633888c1058a0b045468a490e4e148286fc5ef0b2d148630e862d0cea19c46598377138e32c412183471982)) (q (ReplayFast.packedGroup 6 0x1c0437d87310e761b3c38180af055e064468f83a719b1059e84f84151a0a334c6bc847300ee066c02a828f015e13940b38d1f061e17dc6bb44338b6e1862187c28f015e1b2c39c86fd0ce240cc133826303be177411185830b020c3a0b3c6c90e7a1a94363873b0d7a105403b80550ce20a44874826104ca31b413381df005e31a4040843302ce005220ad09f19a61114351841521e6067403b866f18ba0a0c14d8291088e26fc67c8d11078a16140648fe71a71317620a866f0ce242b2351d0371a91111620a844505060a44351904118b91a8e669866f082a3fac22383c521e6067403b8055015e1b1c39d86b10d1201546b386a31aad111682a909f088941560ff8671017e0994828c02101791116669836d06f21054879819d00ee015405786c70e761af4344844498d300bc042444580ee19bc338826104ca099c01481e7088a33c4224845900660214638441589c6105482884e319a61aa220accd309c635b4879819d00ee105406480c11a3243a46345051a19e34f220ac0550ce2427c1328d01004200a40ef828d0bba15e420a8d58a0770324237861ca0630e846974c5d8192030462e502b819211d42bf861c9fcf107c18a4cc78ce2099401086750ce2098413280bd03ce331a669c67119a6350601080b904c9338623f80bc99a707fc33a8671053a098413281e70bde02f43028cc781a60a02651c671053a09940148c9f8cde111a649cc911ad91b4636880ae99231a246b44c7f993e138c64d4c678e721a9a4dfc66f1a76350c7f584e31a791b8e02a81288d531a246b646a3806a107c03441ffa13e07fa30ec425062b01543544311862a0c4430c45d59fd635a2290c6a31ace11bc6b642278d8e02ba0ffc18f017601542908227035606940ff85ef0bea175430e8cad198a33e468290b300ee031c05786c70e761c0c37190f719e51b8e05d8ae303fd187605d81ff044e069429080550ce218743718cd9018e31fc68f8395210e3f9a371c5d5017607fc2f98579044e06940c780550cde19c43718ca9018e1be4132802903be111c2ee807919791be6337847108ea41e2371c5d5017607fc2f985790bde089c0d2818f00aa19bc03b86e3217a1be42ee847108ea334a37cc0c90c0a331a371c0770c3a175405d81ff0be615e42f7818f00aa19bc31686250ce2031c2cd8feb210e17d42ee822508e21bec39d86050e0643dc68c46dd815e0e5481882b48c3b175405d81ff0be615e411381a5035614840c780551966333485e8d4300ee031c2ee866f08e211d469e8feb1a75175605d81ff0bde089c0d586710baa0a2c14290771a21175605d81ff0bde089c0d5867119f20a1c83b8cf283ff089c0d581ff06f30de4146828f19f10de6686828b1a9107fe2ea8521031e02ec02a867106f234346618d79205601dc05786c70e761ac437c826504c2077c0f3826719e200cc2ee806b03fe16946be43798baa14841bc861d1a091b1683e8d688c3b32fc03b818f017602dc02a866f0ce2099401481df088e35a423985dd0af2161420a8d5e86f3175411381ab0c3a0de485e8479031e015403b81ab0bba16143448579017602dc3388d3b04ca00a420c461d844e06ac3448cb2861f0c3c30c45d5844e069405d80c70192030466390e918b1089e2908227031e02ec02a86711916323c64f8077217a43ac13280290baa3294146861d0bba032406090ed1921187605b85790b0a106464c45d5844e322c2908c9f0ce202ec647826121d642f403b818f00aa17cc2f785790baa177414282c51921177681d82248bab03243028c908a43089c0d68c8f035e324c0d48c8d0c62189419a80bb0a420e543938709192243bc85e8c8b00ee0a2c063818f00aa175438087310d9e1ae4057843708ee319c64d45d5851608942be8ca28a43089c0d68c8f217a322c03b81af19260a2c0d48c8d018e18c43128335031e02ec02a866f0a4208942bc85d50be63244652858519323fac64d8473015e1b1c39d86bd0c39175685e8c8b00ee32340638c93031e015433982a5076e271c7f38ca50bba41ba290c055044e06b40d78c931916323c0d48c8d018e148403b828b0c62189419a818f017619cc38086fb0e621cec36787030d8a416c1db82b5138e17d42ea85ef19491b1611387010e621b1430ec1ad191601dc0d48c8d018e02ec338826121d2099c6708c508a4301dc145818f017619bc33885210e021bec398873b0d9e1c0c057826504c200a41338447055e326c648847321dd0e5e18990f4844f089c36e8397137e0a2c18986e30c39338e05d85f30bde15e42fa8d410451187614580bb18ee187437d873b0e061a2466185ef0bea31fc65780c9056931fe05d8ae2937f26fc6598227199a1b7485e81250176338c63f839700aa4144692905520d63524845905b01923f9a845c0bb0bde19c483bc2c504c141ae6598077217a04940c780bb00aa0a3423c906f20b641ac11287010e621b3c05780c121d23182837c28d00aa032405786c70d961cec39c87030dfa0ad411285f50ba215e48555055996601dc85e818f0176015433883ab20b603241428fe71a9211e486c90349fcf0a1405d85f30bde15e42fa82251a833f9c15a49bf8176049411390551952350466583a121210e5e1138125017626fc6718397196641546544ce3835206bc66643978176049411389bf18fe) (ReplayFast.packedGroup 6 0x9942f984138052008431686250826166a366c6cd015d17ae31886251a3e1486271838b0d8a050419a444589c6054c1c5c6310c4a19cc19783b30d890de63388c8b017602cc0c78379196632f4656807900b20a2c5718cc321ca1114130847319563154133803907163164061868918ed0e2e22482c5090d0de65718379191602dc1c5437986f201ac2f543798c4a322c4df862d0b3e02ec318867106f234046b68d5913ae26fc6b681ad19210de664589bf06f21894316859f0a42423403b818f017619dc318867118ba0cd436c81a918e64394222826104ca062413381df1936314467f8c8f198a316c66f83c101d205d401c80c3002a319c0404c51862632646468c510b0a030c2ee4c9b938a428c6b189c58cde19c44e28a1d02d220fa639c6250c5a167c33b866f0ce234346528d67062635f42bf89c5143a05a42228189107d1b66318862518ba0cd464589bf017619c436c826098bb189464589bf0c6219cc0d281ad18fe092419783b5056a1b124ebc33519360c4c4e28a3506e6174c4eb8d5f146d1b6662e86d918e53176312862d0b3e19bc62e8d0d19fe341468484e30af6287262ec66f141619c427184e51af2358c51a89c50b6e0d7e1af8c5c991719c414882650042410263fc06b18961a246214c7385821b12633cc670d81316684d80848e1335b434485251ad11b662718c7f062634122f5c5eb186110ce1af84e50d0e10ca2f5c2491a49105615f80bc856b138c69741ffa1be17aa0b3c7370db101ae0b3909100d5059e814806b82ce32cc84f866f02ce07fc0358525056901ae33784151fd6059c65d8709082a160c651843102ce01546618caf195a428423b80c9193e0f1465b841f00d6001c0058224882b427c62c84150e120de40b381ff198632bc65e8cbb195a01e42398c7321020ad2639c0c902ce0b7c02a8671015e1b1c365873b0e721ac437e8c7319160c4c36782230ba2077c8194c738192059c66580eb214e31ca665c06302ce015435a8067195600b401a81e700560f0c65b4c59a13e3162630c39503793166384841506f2101429081670cde330c65e8cad18b2161403c8167195e032430e8cc0882b1c2420a4c59832a0ad47e48ca88e13059c65981ff0cde149457187088ff30c4c838470982ce330c3448cbe8dc31c5c35842b5834632fa0b3c1672122059c15a80c71995059e15a80c919a6031c0b38d4920d5059e15a80c118c2427c15a80c118b6031c62c8cd31a7207fc0b386e11aae018c7f346e18cde18b431284050b0a167c3fc8fe68bab418c38c42b58baa424415a46c58e121b8215ac2b50baa059c0ff908321e6345c6a1847708e642043624d53872a1b82362c66f0d89350e33786310c4a19cc3518d79213e3f241db8cdd072a23043704d179a2e348a15ac1ff056a175483d42b5a13e0ad269dc003061f015403342b5856a420c1878d3b00c60e2e1c58416861f420c18782b51a8601dc02a908306f202bc363873b0e06421c0b38d5320e602e42bc90770cde19c42ed85d920fa29ea83bc4171acd41ce05786c70e761c0c33886cf0bba0c340ef870904c6099c1574d53a10e19c46a942b58c4a420c31684050b3e0de46a1908702ce01dc02a866f0ce20ad467c86a30b0a2f8c2ee81df0ba640ce131826720650ad684182b5061f34341879078856b059c8418d4300ee01541bc80af0d961ce437e86c70e761c0c843867120e617d481982b504ce1c24131830d03be088a839c6250c5a10142cf81670cde41dc2c29073208541de03b9087061e35e48158d7c9aa7099483b82609a87066c0c88d531a8541de0ef826720ed421e2ea90910baa420c187906aa107175420a507d86e60ad283cc6891a0941de03b8055015e1b2c39c86fd02ce40d4111830d0e1110560ff8414a0e7174c5f1506f8d6201ba835cd1120ab348c3448d1ea08719bc5f485db17c9175684f85d49a87066c0ce8d428bab1754814c671052a07fc1d0c38d074240a4820c0dd0179332e0ff82950ce20e341d083a719951b3e83980ae8bab175406e816703fe2b8c3678d3b00c640c2367c6a319f219bc3168625080a16142cf87f9206117560ff866f0d9e14943378ae321e635e423b84730baa355a367c30f0d9d357e16482608d9f2b8c6af819b00ee01545718379015e1b3c03181ff1fcf037481846cf82ce07fc337862d0c4a167c6ab86cf0b0a1fe45f185d31fce2f92571c29715c51c9639e8724a0630a4405e4fe785223f9a035c055015e1b1c39d86b100d600142ee4fe78ce20984165c2cb0179357e68286891a19355e6af86891acd316e2228c5a98c311146304d538cde3f2466646af8ce21abc544458180c216026a4c66f210531663378fc9088a316269cc44518e126fe3168625137d31763438618937f0a5c8634167861e059a398c1df0bb91b3e363873b0d621ad487d46c9862641322c1c287051633ca20ac29d198d0c3e33781ff0a49059e66984151af219bc0b38feb1abe11dc03b909f1a0a0a342c28583061e350c0cd86c88b0710542c146c98d9219bc7f583151abd1b263378feb1abe107c7e38d5282cf10540b385838192030468f844518d9160614980bc888b0a448744167882a35a40b38d43082a42440ff8671052a40c41c6430f80ee07fc02a8671213e0a6c8218d0504ca0e441c68267051a077c18683930446))) (q (q (ReplayFast.packedGroup 6 0xf0c1fd4c5580520ff2628c12920da1b4a625c22720b1311e25480fe9887119c04d4387a0da27120dec0e903221b0435e86c320ea104c37b812702d606f4186835d07260e1a61fc0810d8230ee85b830e986f034c231809a98630f0c1ff4c2da0960c3a614c50503b911ae1e483c70c7109fe024827f08d6026a612c2a3071d307616b82f898371a4c7eb4c1781b61212199c48f07be12aa196c32d0c560cca605d08f08152f8e03a8c588bbb01642ee46cf80b21b3a572c07920752a36142902a800f016c00349d78326419a4e4c28721ed271e23890888e7b19c47f8473b9f5a2b22188c19306211ce603190408dc7064c37147378326440239ac07518d11cce0358fce80db0154036406980aa01a20b5c07702d5088e02c8222810b01d4042416d80ee05b20b7c07702dd103602d840c8817016c205408180ea0202204c05b0811104602d8410881f016c207422980b208a2094c0570251049e02b8126887301e421c408380ea020a353c7390d4d1b5e39c86d6844f1cec11346a18e761a82391c73b0e451c3638687348e5f1c3439947158e1a1c52395c7370e5d1c3e39b872a8def1cdc37b46a58e7a1a92355c73d0e1d005635580148d4f1a9c00a46a58d4a0052350c6a10029019e063805500cd2716074805720d126ee285900e8b0706442c1466d8c7619b24dbc63b1fb5211631d8fdc8e63035c245472781b63f522b8c63d0ae10c1e320830686131904184470980c23eda11ac06104690dae338836a897f18fc25f44f38cde13ca27ac66f09e913de33784f689e319bc278413380be04ca2b7c63d0add15de31e85768ae718f42b945758c7a15d2262c63f0989130631f84c0897b18fc25e44c38c7e130a182c64106090c2e320830a8607190418146678c76199a335c63b0cd519a631d866889f319bc27c441780c6105a0ffc43103fd1c0e328866483d719040f5470187963f8237ec0611f5d1bee0358c4a8df301ac62146e980d630fa36ec06b18751b660358c368d9701ac61446c780d63092362c06b18351abe0358c168d5b01ac61846a980d6311a351c2a3017919d62e386848bd7155c1ea4067a1c6019a2c1c07701c605cc0b545218d3e1a12272c0c9214d111614380cb072a0aba21bc19b00b20c4c868441980c610621d0c1a90a450b7e06d8486856b19f41d941ff815e0a5433883a1071219bc316862503fe0ad416785ef17d2165c2229036856b07fc16f80af052a19c41d082b483ff02bc1d08a8d196202bc1d082950ce20e24316862503fe02bc14a8671056b0e440d78a8d05690e8605782950c6218943388437066206ac1d044458bb22f8a0ffc2cf03fe165c81b85d3208510de85280ae88271cec3744379802a1ab4380431181c2049a159c06b1859078e09680f4815f427c05781e300d630740a98cb0815f078c6568059197a01e41bc8cb30b0632bc16f86730ce20edc6548195072a032c1598311198611cc05786c70e761c0c81a90f704ce174439882628623032c6598395195a016416f8311086e354c1868ce321010c4603c84130196065402c86dc85670de40f18cb3195a160c6578ca9019632f403c819500b232fc37c80af0d8e1cec38190f70bea089466185f71981089614e85ee83c70acc0f18d2500d6054c61841e385660de469e8ccd044a435c3518d110196064467c828500b201dc31686250ce619d430585971a8e0c442be8c0b09ca177436785b703c60e2e326861886231a8c688862d0c4a19cc33a860b0b2e351c2fb9042844b34946888ccd019633e4142805900d630c43388311048e33940f0838b0bea420405d85f30af2089437d873b0e0643641584433853a17ca1c5c66f0715104e33785f5071717bc05d8524862301ac618829d198e05040d842b38cde0acc7e4831086bf139430c43118db2324c18882b30db20de41af90550d12341431686250ce619d430585971aee17dc2be8ae506e61aba1afc06b189611146bc43118ce60de41d982b30db20c4483c831120aa18b431286730cea0cfc30585970d1235dc2fb857d21c21aba188c06b02a6312a159c6d906f2160c0cd80770c6218943398671076e10cc05d83111a0234646b68cd500b20e5406586a91ad206b419a89c70bbe174c86c82b2862310cc05d867306f20edc36c86310c4a19d4338838b0a1e06b419a826104ca21141888cc519ba3234189835f0e4e0dcc30585d313910c4613386310c4a0cd436284e50b06066c03b8413072a032c4e384370bd616dc2908c8f06220d7a2f5cd0d0a43016481a44138c62189419a86c509ca19c46798d2320b60d7c3938fc106e626ec04a85db082627121afc6c509ca19c41af89c6871719cc1bc83b700d60e2c2f58c2888671b64337870906f219bc4eb852507150d7e2db835f136d0e2e3398379076e1b642198c7f18a20e2c2908d048717033433983b70716066c03b80cb00b2160c23980af0d8e1cec38186f1072a070487b85270bea122a1c5c0cb00b2160c0cd80771af243cc27180af0716354c365830d0e721bf4123822303c233c2219c673076e19dc0c48c7f0866314666e868919b110ce3378671072a3144290843318d931463378d7918e2138c0ba884e93af19cc1db806b0cde30a42909084937f016411248458cea19c482e82608a4318c43128520886705d442788450866214236cc29d0ce2) (ReplayFast.packedGroup 6 0x10947b251aba35610ac20f8f60a3573d442128f589d8f32c41294c7782f231da725ce4b1d8e05dc72b4e4b82f205cc72551a98c8a1a2a8d3c4cf0fd546960f0918e9b6b3e6426e48158046005c2e185c107f91e1e24784aa8ed71dac3c381fd1029360e6c18d8502ee36d26c1c17902e6360a8d1c1fd0ad531de0418c7701fd337e009800519bd46862e0856ea33f194c1a19130a33b17243424ce3877a338a8cdc7dd09921eba7ccc35b23363cc47cc4fa78c9617643454f9980c601847af8f170cd619443f0857f1ed13cc605b85229e5f02c424585c309093ca67cc8f2f1e5215ec7984f999f4e3e5c2be8f989f4f15fc2c28fa6a337131c29587dca3330ddc80451978a021a1281dc5c9042e40ec181519580c601848c9c5550b354646142800aa31f0a142ee4007800e26fa8c6c26523170ba41b55189877a106c204518783c2461614689bea307007401180291f6213028c0c0b50be545fe22d83c5087d45f604b8fc3013545ee271816ea2f30f4c31c5177852609d48bac1ed04bd45ce0798132a2e30f4c220516f80be01740ed815ca2db01fc0bf516b8ce21a128b4c6470cb5459e2d69022a2cb1a7434251638ca60d1c334516187c6457e2a68564a2bb0cec80c515b892a14e42795159834e433a8abc4e70c2616e28aac6450cb5129e30984a70ad1454e34191518312061c023809aa29f15542b7514d8a96159282ac5710ade014482a514b85ce043418444e78a26139a8a4c3770735451e6ea8f0f083e3c428a2c1f70acd450e3289130a283082c185513f8d2e1364334513d899e197a89dc4db2145193e327854f0c3144e607b84aca26f140427a51358ca2199a899c35522631a5c333512f89b619a2896c1db02bd44ae0ed83b885bb0b74894c37b06c1449e0ed83b4a24b0f9425551238b821a12890c1cf0311447e287901c9cf339f473c81751c614476324865ca2370b5c17d511981ee062a88bc1fd218144562a68566a227075c0c451118996359a887c4350b713b1627e8ec4a21b03dc17d5101886a16fa762c49509ed39ee0178cff88de33fa72ace551cf539fe24785131f810c6e324831a9cab440473f81771ca939ee73d8ec4a217190434244e98a2613a2884c1cf0769441e283910583a20622881c36f073539ee73d81791c9144060b981751c6543fe025809aa1fb176c81350fb83e643de0fa8638a1eb148c0598488a1e701640f086a0a1e311cc1e08585082143be03c8471044d43b614581a30e3543ae06280cb1b0943a608a830aa1cb034413a809aa1c70364870c1a70179437e2d885ad166943662d385ab0b462cba7d2c5ab1f4a3cb42c28f948f7f15342b447b380a231fa3d4c7b30f520f8c3df47b387ca0f7c3d950d785560e6266eccdd08114346271843899670664074816a995703040178cab0a7212140b88cb2988f00fc62350cf853602f236ac42909521b5403450c781c203a471346d58daa03fa829c05720a5430e028802aa17f156c85ec6550c711c1638282b0a17301fc22950b381a2026a854c50d012a063264dcc9b077141a60ed850320d1429e2a58566a14b0b041dc50a386ae2112850c1110609426e1058302a12304641a68304a11f1a5c342508d8a061a12845c503097942262e9868ca10f18ac842c3530609420e319856ea0fb0db41da507b80ee01e4275507985360e3a83bc3570766199c1b686430d1941ce24a84bca0d70f2c20c50698a8e0ee464d83b4a0cf19bc34250618d261a1282ec07520b707f413744038c2a15a21fcc3f9003a100a82cc0d3013541561e283faa087400c3138570a07718d42ba503789fa125425f5035892a130a819c0751a7940ae27f9029812a062a807c69b059e182a7f8c4cb0cbd3f76109830a9fb71a643424fd585ae0ddc18d43c78c6615c42b78051078e0fea7e7c20500553f262e985bc9f6f1a740eb83b49f5f14042794d7d8ab200aa275c51309d535e6322865e9aef1a6c16783b89adb0a6c1c64d698d361a126b3c4ad0c1e197a6b1c11d0985357e2ac8557005535660d985309aaf125427842cb86aa0ec215dc2bb0595354e0d9906083ab07540e380bc9a93131c32f4d47898e350e08984be9a7b0aac1364d3981f605f2697c2130605349616c83669a47079c12f4d1f80f201d42274d1980f2343268bc34b06153446321865e82f701dc03a81b902f534362a685be89db123c276400b80b21c7c849903f0e36002c4df4d0980f211cc1134d0589fe13da680c04b013132ae06d8caa99ff0f042128cde99f306a483f4cf382f20202678c035019210ac0344ce58a0e0632671c035083e337e2058cdd8dc201a266cc041013133562e5846c99a702d42f74c8b8102322c0df4ccd908a19b40ee4ccb8c7207a401585570439331e1a281328b1b067c18981268b0f161c2c68638998b142c34243cf879e0f3431c4437862610dc8278222988711ac1fd427d84fa310a660c2e1060532fe86e8082996f41b482c4cb38892020a658c6090c0e1a12636c0c118d932be26f816e995714e40ee4ca9861a0e3a652c3810179326e14a81af208132660d786a299270ef42044c9181d604ca647c1ab00be1a8a646c1bf0106322e35f86f298ff11ac1ff4c778dae1b02639d0b9037d31c628484be98db00bc1874c6982523f8c00a4c6785b20d8262ec6b109c9316e1e18fe098b3)) (q (ReplayFast.packedGroup 6 0xeb420f842502a23a521d6c317075a12ee011801707f602c426b8484875b0eb418b81511c420c5c02e86af097614143fa44bb89761d0c6cb84251b2e112423a80b100c2017c0298e871cee1154231848b03423a7471f80791b4243c475186051a763a2a6d0c0c10172008438c86bf0e6a366e133825e9b2f0174224847500c2014c6cd84551b420f046d3857f138e1c64392843909c6365a6f8c1570319368e0a883168fff17641bb90268e870c5c3a1853d00c6017436c8e210feb205425b47438fba0c5c25d850f075a02c424284550e86117c25984f109b20fc426385130fea1ffc2d886608e870d6c26e43ad9c420c5c058806100ba0acc1d688150e861f3e763848a8e87017415984b78a821a121d6c3170046005c25b845f07f50c5e0588023002e0c5c1d687430f9e117c1fd850309091f3e031805d0f9e37bc2148f508f9f108c20d8dec8e870eb418b806300ba3a346f88f5d0f9e107c7aa43ad862e008c00f8017075a1414283850307f61d0c8d98da28e87007c00b874302460d4c3e484cd0fd51d0e031805d0e86367c2148e8e8e87108c20d8d9c875b0c5c058848508be14243a183ad1b47018c02e8da31d2e107c7484743862e02c4242850d0a12007c00b8123069a0eb43ee87530f3e14de0dc8530875b466c3e4431780be14dc18b842508463af425d83ad0a6e0c5c21284231c121d0c7a04e0980c23cb218bc53700c6018418b8f27085a3caa18bc53700c6017c18b87e19d6e10b475d4317875a14dc03183170a8b3cf42168f3e862f0a1429b80c9097606841d685450fc24134364830d062e3824216835b0cba1faa704c06b00c6356c7b88e090d0a385e40a8df29c1302e405b869d071d1d0e23a805303421d0c69dc0c9050a089c82986b11a751f863f080b1090a018402f80531c2e10943dc8f411e5a3af422a846301920a140d08f9f1c1239d270bc7e101621214031806100be014c79e8eb71e4e37cc06481a1050a11542318f8f1cde3826877802f1bcf1ac418747e180c610b421187dd0a523a6c0a48ef68a8b46bc29bc06300ba14dc74f83ad09761f846f381490a8a018c02e8e229bcf02c4242806300c2017c02e80531bce384c6d88ddd08ea068470f841d0afe382422a84631c3236444e380c523211f86031805d1c2e384c0308ddd187a1ba470f841d0afe38243f088150b321a1430186951f05385e02e91b91c42205470b84210d521a1434a8f069c2f46e4710806300ba1b6470b86850d2a1a647824ea18842109c7024e9f80c6017475043ad80c601741d68e9f1d43367c6d184211b4d3a7e1d68ea1084a108c74f4ea180c63a5c2168e9a9c47370c29487dc8a8b017421087dd0a52372229bcdef1be210846fa43ad83fe02c4031805f00ba0eb48d78def1be230ac20d8cb11bda122c40a8fd302c50eb625d8537075a19e40ff80b9016232c4245848704860b4c34a85450892099c7508f830f72109421184631df23c247118e749f0701747838f051c3d3c1e21090230fd53a86058848700c601747508e171e0b1fa42d987ea9d4311240318df308c63a842168f051dea388c7374ea180c63bdc7838e711c47031c01986b521ba02126f9cdf31f0610b47c24df388523a8229bc0630a6e38848dd8d998f72356c2148d4a8f73107c21284231f1514de0ff850f0d0a05242a38f2e8977366471187b91be63e5420f84230a6e12ec2998f888a6f388c3dc8df30a6e3e528e2c1fd05fd14de20f8423239214dc8e251c99c42353a8e2c423084a107c0358685102a3e2a7cace230f7237cc8e2853700d6018c29991cb1ab63e5421591c91f05472e6f9842d0852388c3dc91c50a6614dc03580631f0a35848e4c685102b02c42308815090d471603191c88a6f018c8e2853723933e4c2168f96a38b109421185371f4142060cf86c88977008c00b84bb1f1b14141fd4df39c461ee46f98f8d0162018c02e9081090e47148e48421084e30d48e58e04a39347148e48f8d1c4202c424391cb902a3f428e4c06300ba471e70b841b1c19471605884871f1a14cc29b805d187a018c70986851c3e205420e8e08a387005c82c91bd8b8a1a12840c7b900c6017484091bd2383384c8dfce09083a387a8ded0812373018c02e91b91c0a109c70b51b980ba46e28ddc06300ba30f461a841b186546e620d84211c19420671187b91be63e342308e211fa13e3605b90809c43008c00b863f0c7a0ffa6f9c06300ba387470a84211c411f3e011801708be12ec1fd47b99c46366402e8f8d0a6a05446f941ff80c201740118c9f03fe1b723d4c7a90f720f843e74f8d9c463e3420f842b00c614d47cb4f8d9c46366429a8f8ca34f008c00b83ff0b8e0fea7c6c0631f1a05447af4f8d884a14f42a091a709723e328d3cf8d00d6008c00b83ff07f618f433a4f319bea10746f64ea188563e5274cc61105f5388e71187dc9b4b02c42424d999b3201740318d9f1d3202dc74d842d1d2e14d42914d999b3210942118e9f1d4214d47984d9980ba369471191a71b3214e43ee51a780ba369402f81b302ba14d402e8f311b4920662bf880f1031388e2938f99234e14aa707ce23083a383a8dbc5550ae1203e2d585b1101d06ee0dd85dca36b342435851b3869e048a2cec69b22d516662ce86270b3146c6017905ea35f018c8d6d1ad085a108c7b051ad9eba) (q (ReplayFast.packedGroup 6 0xac6158831701ee017c02e85448eb70c5c07b80b100be017424282b10a8b150c0b043ab902a02c42318485090e1a647118684810b06f40588063084a021406080c7235646b47328eef08c6150c2424085862e00c418781bd084a0c5c01880b90162018c01086b30d7e46ac8d682b10a86121422484631cca366c042427f834204a20dec06304fe0eac8d5854504fe0c5c03183ab037a00c40588543090a11242318e6301820c3c35986bf010605dc76a454584fe018c8d683ab837a09fc18b8063075631dc2a28c7718a238840de831704fe1d6c031805d0db202c461d8c291fa612123adc7e101c2032407b80b70162018c0308053197236b43ad842d1e563e4414284e50d621acc83686bf0b1a3dd41d18cab192e3e5a3adc0c9016e02c4031806100a63c9c3ad8f8f050a13941d186b10d661afc6558c971f2536b601180171b4311547e38d8da06e0fea65cce71085a39ba64bc1a121dd1f86031805f0fc131de0ab81bc98a306f413f806302ae37ca3adc0c900c6018402f8eb71e4e3dc41429080875731443ad83aa98a33684614c0631c2d0eae03180f70162008c00b83ab02ae37cc24283fb07fa14fc25f8633048615c21d5c3ab1852018c02e86d901623f4c658848a985302dc058850d185130ee2318df28eb7018c7108d6107b310ac6a541bd84fe0c5c03181bd1dd21d6c77283d918763bdc0318cd100ba1b64058842d1dea202c2424c3b80c6314477b43d980c6017c75380e100c23b8401880530046005c72b8075018231dc61d86c1010611241218edb0d6a078435986a520920f6407f8ef109420fea61dc0631cae030461d4c7780c6392a62ec19f072d1d6e18b8063037a09fc3ad8e4b062e09fc0de80630eb605c402f8ea701c2018477084e50d6241b42c686b90e160a1406480b1002e025c133839b055d314621584631de11d6e031805f1d4e03840308ee109ca1acc82486bf019200c407f84a10eb63bc42158ef68eb7018c011801707f6112423180831cad0ac618b80f700be01740ad41bd837a064c02f8063032e3ae413f831700ba03dc15883af8a6a0572158c05f00c6031c01880b1090a112475d842b1d660c3c23186b31c861afc28f41bd84fe0c5c06380310162018c15884851e5e122c2248c51075e1d6c62e845f1c9606f42158c770d82147c7384c77818e30ee0188c3a837b02e405b806300be39ac7598ed70a3e03840de86c11ede41d42c64c5d8892031c018806300ba1b6402986851962180c62e842b061e1ac435986bf0a3e39847398e6b050a11546848e6c98bb00c47388f3f0a3e4374272475b81ee018c02f863d0d02388464b8d4b18ca0634070817918ee0f8c3ad43af8162122c797848500c6118c22c8465075e18fc31d8d4b085213746ad43af818e00c4031805d0db2014c3428cb10c060ebc1468c5d08563e048da830e98bb0a34063806300a63e4479f8d0918b93146058848504fe018c18b806118a2397c2318f2508563caa628c05f00c6018475680e10162121422480310a3e1b0483a86e2875f3e1c2158f9a856309fc18b80c700620ebc158480b8a7a36b21d7cc3b0de90ac6293827f018e06fc031831704fe392c0b981710162005c04c850508c6018c02e86d919723b5c6d684291db109fe031805d0db20c5c02f8c351bde36bc070827f1c260ebc6e18193025241d437a82b10a7a3144061880a98a314f4293805d00c6017c6d78193186a1b640df8179101736b46c642b180ba018c02f8daf062e37bc1d78dc30326038409486e50e161b7c02e80631b8602c4242848b0bea202c1588037007e36342318e048563112435f805d00c6147c6c680b1002e025c133806100c601746ec82751bc60a1406582b08a3f05e428f480b81ee02e401090a904bd1f6601b851f8186020a1d7c06300ba09fc0ab8e1284ff017403180b70162008c00b827f0942132425484cd1c0a0fec3ec851f075e14140ee835910150ebe8d3805d00c630d436c8685075e3f6434a87ea8fb309fc2508023002e018c02e84a91c0a0fec28687d918a203dc0c64c5183a2466a3ecc023002e118c1fd427f80ba018c6db805d00c6017c6d780f71d0e31446c684c701c230d436c80b1002e066409486df20c609fc04c80970b96147c3a984650f921f64262816922fe38448bd86851c2a14ec7ef451f80ba017c263901e84ff0174031805f1b5e03840cc81290dbe41248318c511b1a131c07b817101fe05b401f803d1c0a37348bf8e1109c638540ae80b104fe01740318c350db202dc0c186850a76147a628c05d00c6017c6d780e11b6e06646288e769d0f131c81b87c89cef00dc0bb80fe9ceb1b5c3764e238046005c2818f8c991b05e46464e1f80ba017c0ae4e09806e367e0618c7698e714241f886afa106130a1d6c57f050a032c0058411001a004c8c743178d5e0eb4031805d062e3cc46f743178d5e0c5c031805d18e605446cf4dad8a821a1433d80b108ce470c2434da78162121c2e087a898e70eb43578c73062d368e287805d004619bc64f87330fb1367602f805d1b2f36b420e8db298e731cc02e841d02a23672639c05d02a2369a39bc3130e6d1d0e639830e8d5f365c21586af0e86368c0318e9a8e870eb43a14da18a863cba6cbc063075a1abc7a8831702a23a3a3fac5c1229d1d0e03191aa8d5f0eb403191ab062e) (ReplayFast.packedGroup 6 0x2cda272cb3121b22caa1a9c02f06a512ee0668cd8875b125427943ab8c7211ac1bcc55d005507b60f68ff886a7030461f4317a1f60992110c69306a6199a0ffc5070d3246f20dec1ab071d02a60f28234810b0b5c30c406b8b0a461200bc05f037a005c03580850846109475e408580be01746d884211b6501ae02f805d002e02140de806b0152055c6d440a9884a017c0ab8ea880d701ac00b81bd062e03dc0d980a9083e10940ff8da506f208841d5805f00ba1b14058806300c23cbc24586850c0639147578ec10b3205e42c2875e8757017c22f8eb486f3107c212805f00ba1b141d58eb4815301ac0588485062e005c02f805d015236040bc81b300d606f407b80b104423cbc245837908be365a1bcc05d00be01846d58c190d8a018c34286031b6616642bf875e844314340c640a9802e06f402e805f0d8a0eac6cb406b802e06f418b80a900d507fe02f8e21192902a621285350a86017c05481ff032e3afa0ffc05f1d5102a6212854300be3aa4212841f00be02a475a805f00ba1b141d58e448153031c018852702f21d0a035c05f00ba005c36281bd183212dc40a8d9c80a700dc6464017837a0c5c042854500d6014c05486dd02ae07fc011801707fe135c26c8221002e008c1fe844907fe1284070806100ba00dc1bc8d9f1b790de603d801700460ff422480b7016201741d6848b06f236fc87584e50342148c6e3437980c6018402e86051b92166440c41ff86f21b7471081570976112422f83f103fe01ec02e83ad1b7e43ac27281a11b8e14d46da44e5806e01ec070805d09ca1afc6c18082875b00dc07081930c0e147a1bcc6dd02ae0886070806100ba0eac6c78d851b0e01e423782211b120a142a042218976117c71081ff996207fa054c54500a6115425d405380d615140428157062e03840de80b100ba0de41d680a90326014c242844908b208846c581790fb2181e35f84e4844302c424284590892064c070805d007e107427286bf0a3e3652029c1570c0e02a407085270a6a1cfc1de803f0dd2064c02e844908b2014c0528475191a364a029c06100ba014c3a28dd3044236223a2c19301c2018402e80cb191a361c3a28d928e7f064c030805d1bae37847058285019611d482946e98046110225bc53d096d0eb60de854500d6181c1bc808502ae0c5c070806100ba014c1d686e908de1cfc6eb8dc11bc237e4142819301961fe239fc05d083a372420e805d1bd21074030805d1bbe032c0c980e100ba014c142907106263802374c05d0e7d0eb60de854500d6181c1bc808502ae0c5c07080b900c201740298021075a37146ed8e071bca064c1de803f0196139483186bf0d4a07846e786e904ba36e41ae817319651ba6133827719e6363a2a0c1930196414a1d6c1bd010a1b742a2806b0c0e0de40ab83170162017437483ad090a3cbc236850d1b061d4a1d6c6dd02ae017429e85350a82135c1d681930342371a1d6c74b0d0a11bc05c8021075a335412f43ad80c201746d38dd71b8237841d68e0c8e97017433f863d186611b43d446e988de0384030805d0dd214d44058c41183e308c61387458342032c14290528dd311bc058805d090a3cbc23286e90e96064c3ad8745019637a23adc06100ba37a41428dde8e9701746e4474588de414a374c0b9016e018402e841d0dd2375c6e08de10d0a15fc0c980cb050a0e9465486ce8e8318fc397c63b09b91b7605c80b7215e02ba303c05d004601e43038c9f0db9181e303807900ba1cbc22c873f9c0e107470d472f81620174242873f09ae202c3a083df1865181e03a805d1b1610746ca44e58dbe04a21bcc06b0a8a02140de831700ba1ba40ff86051c1e018403185990c0e0d6c02e80e100c2014c1628243069e15dc2728ddf1c1a37442c283bd007e07843a28379230d139602e841d101e1dac6e541ff8162121c24584e50a7a15042e581fe8dd3311420e8c3289cb02e4058835505a507fe0ff8684815301746e0841d1b9101ae2a2808502ae06f4035841f084a1ba405483ab1de502a637481bd084a1514042815700c23b8c37481bd062e00c42a2808501c2139421281571cb602a41218edc89cb1ba42a2808502ae06f418b872f09ca03040648e5089cb12ec224815709ca109477344e5884a396c27286b30d7e1094018808302ee3b32397c6e9037a109420f8545010a055c77946e9862e101e0638031185a038437143ab9c420eaa054c1e100ea030435a86b120da41948798129080e02a44df4545810a1cbc0de8545084610943304545862e151404280f700c2017c37481b30e9614fc8b7879f06b61fac26687c9097e18a431b839b06da0cd41bb878e8e971f74267872f86b61faa374c0f71c3d151618b80f700be01740ae805d187a01846ee86e9010a06f418b80b10a8a1214797848b0e5e1a6c1d18dfd0d0a0c4c1a0834d039e14243c6874b01f61dba397c05d037a02dc05883170a8a0774242872f1b2205c422481b30eb6148c70e475b862e00dc070827f0f3e1b7c35f8083018a0e7a397c05d187a1ba41d591be8a8b0384058805d002e149c29c8e1d034211d413f86e703a21cbc3a985191b7605dc2718d911c320ac622c8098810b017404281bd1e620174042806118560acc058875b08be0ac43e74221806e01d407081930a3e030c36086bd20ea1a9c1138221024d))))) (q (q (q (ReplayFast.packedGroup 6 0x111c00e867114de009c09183c507a6008c16182571fd610c423f80bd08ae376466c8cdf1a1a0c6c5c68bd111162fcc590848f01f61334256431b886234342238027003a048c18d8869170a06e42898e591d9605dc741431b8862343412b8447004602f46ca831b06da0e148068c768637096412b836b231a06c416a81250635337e6d68a9f1b2a337c1c28db499bf096412b918d1b6933664288cd91722223c5f88bfd164a03ec1f184cd0961336666c836d201a228444a885f0b62408a66cc25904ae19c41b5918d0362188c31586850c06165411a8cd9140e2e1c66f8b9c99b3364c66c88851082226c66fc51306ee3c7a66cccdf028a33626ecc4311b91372e22c82809b93376c4c64dc58a26466255ac513037214b218dcab5028a336418d4dbf891e139a6dacd0d13aa3ecc5704db1940e0ddc6e54d4181f605fa63bcdc911312b7e0dc85131dd92ad666f831b913220f41bb831a953f2ae46868ab494df115c3cf485190a22b5c56f8ab9159e2a7c07d851307c63a4a3cfc63b20c113a624784e88587095c223802308ae19c46b4862308fe32941b540d981b20b0a1cec4cb0961036621e84ff012a0e740c5818909e6127406c828103ce01346e240d99a8203640e190308e871d0c0b1462f9a820a6c3178773838a0622317c265017a079c1638280875318ec847439d812a13fc21e82592056062427980f701de06cc31b862f06d60db41d48a6f0ee636c414082a5073a1e7a537c02b18ee013414047e99a1a298a161c4ff086213cc31086290c66127416187e914de36d46ec8dbf044a2ba421e84311fc2167c7e487c9173d37662188de11b362df26dac97f1f922602537c43d086229bc6ec8db51bbf34345bc4dd98cde13fc6b48dbf94ce375c55c4a6f8862377c4bd47e985862ba427f84f3093a18cc3148621087a10c43f48dbf14de08946ef8dd89bcb174c8d44dd99a1a165c7e487c9180129be21e8a6f1b6b370c6da8dc494df19bc27f8d69086234345608a6f06e637626f1c1e70ae936fe21e84311bb6370c6df8db583ce36d26edcd0d131137666338a6e8fd313fc27986210c661274161898d1bb21fa46ed4ddf9b861f946e24ddb89fe19bc6ed91651589376e6ed8ac50d2e377c6f0c43d1b8637140f3857508b60b041404ddf97962edc5e68bbf1bbb132c6cf4ddb8d361fa45624dd98c4213fc8334dd786e6319a6e9c37314fd371613280b900551fa653983730fd11fae07d91108fd3319c53947e583ce15c2161c4ff09e6127431b86330c421234337825906d61a146e282c30d321a5421e84310fd21f940158dc3179a1f4e5df916717950b0e12c82570fd610f421882c316fa366c6e1802b1f921f4a161c7eb087a10c416187e99ba2370c0158fc90fd137466868fc917810b0e3f2802b0126374444782c301f602f41c2911b144d374643d80fb095a373e2648b129b9b446c5094dcb972221b48068ab89b933ecc41e4d9181f6446a3f5c693087a10c43d6802b1b8636446868b7917662f0c3f588769b232df45db8bcd10f61fae26580fb09591eb600b87ad002e1ec46c88d790fd5371e68685bd0ba626aa6e2c4ff09e6096424e8633131a10f42188d0d1b7e26246e1c3f51b8308642ba4dbf8ee200aa6dec4b101f621ea6ddc0fb0b7e36e630a82fa9b6f184c2554db588aa15d26d9c5d9204d0b0e5c8888f01f60b0c6d8c1f705fd36be8b38bfa9b5b34342df8b8d111618546d5c0fb05f536a62a485be9b4f03ec17f4da586e60e6a6d1cd8f0959367e2d691548ee3005c3b84d9d841e15da6cdcd0d1f922e626cbc4c909962cc26cac4c9099634345984d938992132c59d4d9189961faa6c7c6130b7d362e10782809b13131c0af4d87802e1eb26c2c5af22c1360e26489589b030a743054cf38c361a1266fc0fb037239f266cc0fb03723a02661c4c909962c5a65ec0fb09610b0e161828092f725ec686897e997712b465cc61705f50d9e2df86150a9a0d9c49f477d8992132c4b347798ef234343be4cb38ce245f2645c0c31915014e0618052995b01648764cab818e06fa21bc28b086d32a60718e768f731ee46f94ca38ba6455a64bc19d22f53246281915a991b168c86f4c77852a438a4e4c0cb1391271e02d89c698a313f41d6451f806e147a61fc359227d30ee2d090a6984b06bc6124c2d86963f7213ec0d304f90c4602b83108e6b030439a47c580ee19bc03c8cbd1fd632ec84f8cad1946330c31686250f8930a605b805d0cde368c29286f8966f04448ae495f8fc2202c04d48198886110424a83c509852056221881188820f44279480f8b0a001a405c01d08811fe603b8d248fc302d412f802908811f6614e80bc8f9f097c148824e8f93153c2df47c58b0a167c3f1476f8226130a3b4c7690edd1f0e0ed85468f830f9422847699a3e1da23d4c0f705fd1da603c87690b82171c3c7c7c31f921f123b4c7690f82170c40988110ef701e47e44769a0ba1da42e5877a8f1b0ba4197478386b63f5a3b4cd190ed11dfe0d982a507711dee68c87c28edf1dbc3c185c10efe34643bd476f80f23f243bf476b8ca21d7e1ad86668eb7194489947538c6a166a3a5c2e306d51d161de840c8e8732440b2400799be001a39fc04d02451ba61f287be8dbb140c25f46c58b5e16a42d98c028c0f257c58080fb10b515162d085af0b5a) (ReplayFast.packedGroup 6 0xbc401583c50986052c09c815103620ec416380bc95bf136456bc259075a2a1e0118b991f62142425e8a87097d2ad6329901494ff09641d6802317323ec4284863f0ce21a1434c8ab494f72fec53f8bf0858714241d682c30ce22e643cf8ab514f6008c56b8027088d2b5e2188d0d098e096412b86710a1218fc01583d3078a130c0a5813902a233840d883690c72190c32f8bf311322f8456f8ae0956b0eb45cc86710a121e7c161825900462b5c2638ab51742052c09f84c3078a00ac17880f49743008c22384c704ae19c4284863f07a60f14261813919c206c41b48d110c712e6600e8446956b22845758beb156a2ff256bc0230a1212f425f83f3150f0f14083802a9507367c5f44a7f93b2455253dc50908aa12f2539ce01005527662d685af16750c6e1e2831a875b14241d649958a120fcc6b147b7892a142422a831a8f3b136425f46fb89ae12f237cc4d70a8d1ab62678bb68c5f005c3ce4367802e1eda18dc4d90979036606c843106360d9c31786ad16fa36046cd46ad94e62e6404a86ad0df2441c21886fb1b7e29ea37dcd81150d1be604a850d22411ab66f9899514fe1ab45478dd715d51ab604a850d14ee062c0c4814713b21be437d86890d5929fe5418db494f729fc56b8dd318cd265604a850d222637cc5748feb0862362c04a8a7b132a2e846f08bfc97431a5c3288ffb0b3d26562478ba1132a37825d0ca7f17e22fd416c854b0c9618624cac50d075218944ca8697098e401253dc50d14f6062c54fc0f7122d2a1e5f48bd51bba2f72539c98d1b0210c46e349959ab22e823f4c995136518be06c836706360254218862f14e62a1c6c08e050fd2375c54f4e059c0a2e1a543c4311b0225ea539c0d906360d9c23d8a73150e360421886451c163852543cd81086211ec5398a871a1a384c6df8bf2950f36042188e13150d29f62ed8bda94e729cc2188e1714fa386e5ea8e198c8a3fc270bc62f1b6a10c47098dbf17f936d653d8dd7159d36561b9836094e710c423d8d948c5f025428682c90d3618bc0e783b686cf0c6c06c8a7306cd36be2658bb290db34342df8db517a10d9e43683671733025428684310b7e18545cc4ba1891e44e4854499785ae0bf2436c9971b5e2e844368b969743459c5d04daf90da265c04a850d0862385c6df91051b5e2fc270bc99717ba459c5f44d8b812a362a700c3d30add008e0118446932f096412b86710a1a10c45d6899717460ea453b8ab91722144c8cc84e7140e183c8c68ddf86da1a3a4cbc25704b219c404a850d0862265c6df8bb714ee2bac0c48e01170b06cc1cd4a778c761a543424997891e19c404a850d08620ea44cb8a7694e7036418d843110da29cc5c28ddf0862382e6df8d0d08f62eca5c2c86d0862382c70b8d0d1709385e322847b1c2b10c46868ff117a1382e28686710f3e10c4543cd0d17c129ce06c831b012a0d9c2188a73150e38162868e0508f62e42702c4e70c2e2e66886818a950f11ec541c43114fb36fc5db4a7789ce2ff2539c50d0ce21e7c5c38beb0c8a3fc423d8bd494cf0b141404a638c9a0ddc34649978a1a444a4cacd0d135926060e180bc913708cc2cc4897839a06221b3c36710db21b41f6844690db15bc1e984468ef3040c0c54367886225ec1b387791a1a371c23d8dbf13391de621883670ef2095c04a850d1b7e26840ea818886cf265c68689948637036418d843106ce21b444d8a631b0234347e48b99112e26045414a63886236046868fc917bd226e18d8367113621ec5408a729137036418d8e0b06cd21b62188d8110da343444d8a6714c62a044344a679b0221b42188d0d113637cc5748feb14ce1f242cc889294cf10c46868981086236fc23d8a7c91372e144418e0514ed21b6705889b14ce21b4540c1691a49226e6c08e0b1be62ba47f58e131502225445090230b46166444d4a81886226047f58a8f1502408c2d18599150d384e3498df30c160a448564e0b94f622145c38e0581f6245a6f9c29d21590d9e06c831b06ce36062238cd987a637ca4a0c2911b0124fe0fa87e486cf10c44bd89411a1a0d9c49f899502d220b24a0c941132e20c44c0c16909d925de4bb898112fd0c6e18d8cd9086238145bf8e0b1f92191458285b30cb9382e7e48ba29c0b0c6c66c84311c0a382c7e486450cbe38462668b129c1f132c5db4e0d8b4e45a2705cd79099a2c52703c4cb099a2c9a702c431179e3f245e64e0186da0ddc8c68a3a9bfb0ddc49a4df981b6122a6f9c3c50add37a61b6868c9b3f367c5ee4de19b7e2faa6edcca31335372e68685bf113236d63068ff09b6306e40bf4d8b8582362a6cac9a112fe36fc4cb49819302328c4bc4d93891e02125cecb9d1741336606c831b1b261a5434b844707a60f44112825904ae3fac66f848b0166035c66c82e9046a0d6c1394d938c7619c422b868484e7094c139825099bf19442ca4cd98c7619c431c836b0ca60e3a5cec5d917392cd62e985db166931de2e985db173d2e362678afa90a3360c4c3431b858a036422383c507a615bc33880d914de372c18d845708620b0c23d81b31b92111c013801d02460f141e9802304b2095c3388feb08fe456426e836b231a188c31586850c06165411a88511a1a31dc5c68bf316422fbc2668fa498ef377c6ca853090a321446d88bb7198614c218dc27708f6)) (q (ReplayFast.packedGroup 6 0x2c325d0c17f09fe374c277843d1c321ddc4ae84cd22aa16ac4cf91b7042a3f3a4fbc6350add199632a8e1289df13bc0bf84ff0ce219943cf8bcc8ccb13bc0bf84ff08623434332482383fa30743df83e310c6395c41a476b904e1a4c81e85db0ed6208a4a0c8330d2640f42ed876b105d1996338879f178513be332817f1a2213bc23d84ff1c0a13cc31b836b0536097c010808b22b2061c07b8e1c89df19940bf8d1108f610c468684ee912f35e4265887489df13fc27784f30c6e36bc1b5829b04be0084045915913ee061a045c08b112d19960bf8d110cca25045d08e6b01f63734736911b117139b60fe8da69cd72f346e3c6931cad354e0f6878c97431fac23d8bb6928334440bf89410cc9236e46d83e30962132423d890e8ccb26345d08dc71ba21992498c6710f3e24c2499cfb312651996218866509fe252c6a9859c8ccb199481e847b1c8b173c30582a5073e0e640dc8e449263176c4d84665872624c41bb847b0cc939862668fb2882b0b4420a4e4586ee24ba5d0c4ff0862371c5d08d0d1c89397e2d891609c8b252c1be859d03da186c1a0878c974310c45d08e45207a396432a847b1bba396e4b389a5037213242984e598bb626c472bc6531bb939162de847b130d2e8621887c9134e19545d089ad1bbb0d1c3334ba18cae11ec5d04dc78d261a642188d0d174326b470c899c972f07f417c4b698f9225f25b0c049013d2d1e16b838a93f7173c53149a983fa30724bdc1fd238a35e425487be922718ac89948a78862229a46fc3d122f1229e07d88f9114e01fc22883e5177d229e8e28b68912b1f2448d486983ee46da412c48d09e51fa681182ff05f6158c6ee4665929640344ce45bd899614da1cec6210d0905fe711817f073a2df42188d0d174221a21cec17f1a22388c33285bd03da366c218839c8ccb10c4711817f12f516f64758b471c8a2e5a1cecd0d0f9216f45ca85cf0b3105fe6888e231b3610c40bf869b073a19944d487e91062209444a81fd1ca2307442047e98d3619943f48d0d0b7e16f43e485490b9e337c44947e99a1a2262332c5011b4513be70c888a873b05fc6888e23073a1fa44a080fb086213bc4898e51114e0f9433284b0914f237c45389fa928310c46dd48a783fa265a3f4c431114e366c21885bd0b7e34342e785491b8e337c4d6439d8d3607b46cd84310fd2250407d84311226368c27d8b6107ca446c728839d144d3946174837d06d52d8632b8b611acd392e32a878c9b4745ac6a9c62109e5244e4898b6900fe113a4a0c0fb128133ce0fe86e892831a6c68685bf0c2612b426384cb176613ec3e147e9914e16f468685cf0b32371a0bfcd111c46257c0f68d9b086225040bf89a90fd222845b88c070a02062c1f284f301ee123425747e99a1a16fc2de88990a92153c2e785010fd2300a4d4ce23135127de07b8d66935333cc6bc47e98b3e18a4279417f9a2225047118431135205fc5758d0d15c105fe68889a91282388c6cd84310fd205fc27749418d26110401488119282097a277c91f16e23914603417f82e210c40bf84ef09f636b2277c0fb0ce210c43cf8d0d17e6392c34c8d531b4505fe2188d0d01f606e4408868109de392c4fb87c91b46131c381817f00fe24424fbcd0d0ce2446c4fb85bf05d2194c2a486389c9724548b68b6a8fd31fa44538d0d0b7a16fc6e385cf0a92337a722c1fd1b9301fc13749a99a22388c4d480fb1ace33ce26684311c22343458749a98862366c6e481ed0ce2229c686899d09f634342de85bf133a371c2e785490d3233cc2cf48a7914e26a44b783e51c8701fc2284e2399b211026e4c7eb1b91388616b8e009c3f06e48a44e1d9c1e359a70bc6470cbd385688d8a2a9c2708cc2cd494d8bb625326f9c0fb1971377630b84ae8abf0f4c2af4d1181b234446f98ddd1b970b146e54e0b86da0e626f9c0d91be5381670c888e9c0307dc17c4df38cfa20426f0c25509760a026eec5550ade37661e284409ba712742794dd1886234326e6d11b145d372e219860a9b8f26a43e489a6997332e42574b6196e2132c5b04d11886234446b1cb791a1a2df2688cdd901b22e842188d111ac6131c3818dc71a1a21ec332c4c701f619943298dcc9b8f2ef43e48bbe9ac7358c686887b1a1a03ec6e38b549ac72efc43b80fb1b4534466ec80d9174210c46888d0d1ac638445e64d639a1a358c07d8d6716e2371e1f284b09ac735e44504d119bb203645d084311a2213ec6b14d11977e371c6888bc29b8f371c6da8bc29b8f372c4454db581f6359a6cfc67105d242fa6cdc3cb0881362e31b836a9ac703644084d1189962edc6868bb2974314044084b9986ee280256fc3770d1d2b5e7d9892c8f63005c3d84a8780ee01d469c4a838a12115425e8497092a111a539c35504990eb61a2824c8587125c2234023875a0b0c28480231732096404a8a8314e63ec43b74a839f6212f425f83c514f7042c0154a738972062a161c3ad04b2008c5cc8fb10a120b0c1f884c3020e29ca161c5090c7e19c4342843114f60b0c34c8dd0858729ec12c83ad00462e647d882c30862374253fc5ad0b62259253dc259075a29ec26b8a8694f729fc284863f0ce21a1456f869f15be2b5c53f8259075a008c5cc82571742131c5418a7b17f92a0e1b684c7179a2a0c670c51320392e867d8850906d6) (q (ReplayFast.packedGroup 6 0x2c962d59022928319c42e0879f1d662c945158c1d10d22502592c5c1164a0f5c6d791b703ee35e417c82d71f553ace33885c10f3e3acc75789409d672c941eb8eaf1b5f1f246d74eaf85d2170439e91b69d5b3f842cd4daf889a2d7a592c5c11b5d1ab6338850b0b821e7c5fe8d790d5a2c924fbc5c107e227dc7564dafa10636ba756c5c107e21cf42bb4ea9817606bc8004ea794c628026c7c63d0b8e360a273cd8f09cd29be32981ed14dd3a8e2e383f1229d39de26c8e769d3f174c2dc860d0d1909c615582709d3b366c04580bc84df0bf4137807b22313a6e07b81b3030d13be15584ee9d3307dc2b94e97855617f274ac5550ae53a4e28088150b8e359a6a9c37d1aa53a461f884829d1f09a417f4e8d87e2171c4364e8b8a263e9a602cc050b5a16cc5964c05980a16c459c4e87898e39da741c2051f613a061f88e1d8b8e15ba161ce1b0586110a513c5130d1d0c6e4d48a268587008c4c6802301b2386c18d8bcd0586142470e4e7782261312739c4d9214539c62e2916a9cdf197c2678b129cb7247c6ddc9a914751ede15f824a8047008c06c87b70636110a66fc51317510c6e284844707a20c6a3dbc0d9092a13f401187b7063611023dbc0d90f6e008a537c3490f19008e70d88a71c36008c221489583fa29ba011ccdf1322008c06c8e1b1cb51dae51189a9120d008e06c85c319be386c3b580230586225422a8509097a130c07b8dbb1c2a131c289852a9b77446c5114895886240f42e78feb1b760f5c3df81fd113622526ddc2e91c96142433884bd098e18fc2188447217e36ec4a0853710fd39ae2898bba8ed7337c70d876b17851dbe285876e9cbf3fbc1b54e5b8a123f1c22383d10edd39667d989249c9718fc2e185090b393916315836a99bf386c66f84428d5f044c3574e059f62381232dc4c70cb5337e06c8cdf1af1387622a8daf897a130c26380f71b5d386e62880d894df0bf453785689c270f5c8af4e059a9212f26f1c4fd092a12f481b83c5009e0ff26dfc5b10cb936ee3e48ae69b5f3a6432f4dad8b82388a6c3c559040e15c26c0c3451261337e2638a8294df0f5c07b84c292831f245fc48dba2363ecc07b84c7097d16f602684c281b316f406c86710b8629ba447c6930ebd220e31d867105d2194c31c417f90da097a06cc17f0ed603644418b812046222e2d88afa910703645bc4823891e2ec23b5c5c11b0103660bf80d90b86110a1e9c1cf03190d0e2a68085116903660bf88a702fe1dac06c86930c760d0c21888231b06110a06cccdf0ed605fc06c8d8107a521b62ac8de287a710c41e9888311b636fc5fe890b0c8a21b40fe865f110b12a4201c40305f1220e70d8bea9047223c6df88848fd31324688476b8fd20d0c0bf80d91b02229c349863b0cae10c42218d8311062504411876a9107222c6df88829b0719c47e14d1187c612aa3f4c7e919bf05fc4534bf180a20ffa3f4c17f1b021fa24cfc7c9133d2f6e2ed864b0d152f461ef84c90f0d24c61198e4a8fd303640bf843117b62f443f48d0d12611fa6247864519be15343f48bf11af1337e6d78d7897a33fac2188bd1120e24c40fe903d0b9e176c5f38c1d0b3208cc5114bd18c8a2f442a687e91af212945f8c61909520bdc3df4bd19c322f425edcbdb1b7e34344ce4bdb932638644cd434382fe36041a149018052097a46dcdbf1341229e23d844286870d0c0bf80d9131a03ec21888a708f60f4c436d1c5120636fc48540d982fe036422143d397ba36fc5f8434382fe360443685bd01b20d0c0bf847b01f610c45ed903d0b9e176c8e28feb0862236c22383d319be24246df890097b73fac2188931088e0f4c3e48bdb0b9e36e42dc4bdb99be2f6c6df8bee92632fcc6df8be0912f07f488a486d82fe0d0c2de8d81086211ec0b88dad1b7e21b22dec17f08850d0e0bf8feb0686110c44b85bd086240f42e784570b3a24c44a6c61b0c3e16522dec17f0686110c2de88979fd610c46c08989207a173c44b847b088e0f4c4a68cdf1cb625224a6ce591c8a253244bc6990d2626946df899a868710c4686817f0686110c2dec9890c7a115c2ce434382fe0d0c2218e5f128a16f423d895c906318ac31a8594868705fc6c0898883d30ba41be8653068607b4197417f82fe170c341881482ff07a40bf84ff106234446e986710c7a10f46c38d7d08aa15bc31986350c4e08546654271873e225c1384d7d8aee15c41fa8d7c9ac7191489e489782f20bfa43dc4c70a6120c60f484311ac5209616783b289df06e41cf41e982fe11ec41284ef03d220c40bf8d111ace10c46e3887b0f9220e443c8869183920c6688817f09de359c0f4889710fd20be2658858904b13bc0f48d1102fe359c41884310f9220944174d6789fe13cc31986370e7a0dac2ba829b08b6097c0c4808b004245625d0c6350e7907a60bf847b03d11dde32a833083d307a407d817f174213bc3bb8d672236371c5064d6788622ff43e48bf9104b155422a856e8eef03ec0bf84ff0862446c3bb8693104a131c26490030ca636ec4f5482589fe20923bbccc30eed209607d8777904a12b20f4c17f09fe13bc31e859d129219c40bf84ff1742374c277863d087a10c46b389a513421ddc3e4899f236e1c0c328914f098e0f5c1fa84ab005612340f44d679b0614da5d0cba101f61fac6b38dcd899a) (ReplayFast.packedGroup 6 0x1e0615587809227144c4894ab984122bca554cb87157237145034a2393ea02cc0d3915293eb41e41b545fb855617ea489c9130c9a4664855868a922728e47d38a34901b287c51c8e8b146916de0bf85b71012288c0f489130ba620345d089f50d4e143c30649f5943219341ac868d22620db4722480d841205fc2db86971b1e2024511891303d22d0c4fa8ebb0a1e1a9c5ad880d09c63f22489c17f0b6e1a5c6c7880914461d6c4894a2397f644cc315865106d62fd41b68db29227288c5fb8ef50d4d20262e089131d051e0616b8c1d073e0bec0fb81b301ee15c434181868b6f1e040bf8bb713ee2024353850f17b616dc2e9860d8d1618342dd45b78a1e14041048ad917ee16dc8cc86510cf63774514480984122b5c2e98af315522e844044af385d2194c72f80291ced2b5e4fb8bb88b6f2acc2db4a2397ae2d8c7598bf693ef2acc2e088699d0615c416a8e008f0305fc43480b78b8e3b1c4fb8e830f020fb417480b701720e3c70648699ace143c7cc87818b8e1e044fb480d891e3ee45a7480997a62b2a0bfcb25041200540bf90f50d4d20061c790008ffb0aac2e985fc82ff14042e0817f0c6e36b427b417f86d60a6c0bf46a78a023a4c27a45b7a0aa0f1c27b45539f6624da2a8ce8712d11146116859a86bf17048db43338b9e143c8d4416b8b8215da07ec35502c90056592801504123b7407e897312ce260c199899a81fb005459282091e563b7407e8ad702d60ccc72c416b9f66249a07ec01504123cac76e8fb3125100567958b25002901f61ef8f06802b082457e80151c3205ac58f8a2317d61ff4400890716ba13241ef82d7095612c4229852b089a184c248849301fa01f4238851705f207e435385bb0bc21c6a0b5c4e902d62f4473f8b3a82d72dc44fe84e70c9a144c16b835f0b6e1a2a00ac20915fa05c41ae886914562d94594880d10123b945ec8bfd1e5a0b5c1ef864d1f82186421a84511dc606742a98551006e03e40b586ef002921a65c184cd1c1e386c5798b19086a2e8416b87c9164e0be459185c110d12e0e7d989f513ca0ccc50c4afd97063c1457e8d6317153c167828f2497072d0c5c98a0315fe2e0c5c884350c92197c811842708993cbe2478787095a0f5c07b8ab30e7a397c2ba801b0d06033a795cb251e553cb65b28ee517b23ee45fe4f2b84120ba4793cab30e7a397c00d802907f615ca067c1870316033c04d4f2597463a1c5a5417f82fe097c78fc01b00520fea784c045049d2a9e54b83df154d3c1e32f860f09553be631e8ef89e0b35e42678aef15fa3a1c5824ef98aaa42f277bcb8d1af13bd62878bda9de708542bb4ed78ade15642ab8ed68fcb0fb43f24ef187da15d23f2d1950fca15c2776c4cf171d3b1e28685c7003a02441fa8ec69dcf28ac26489ee956718d42ac8e5e95272a4c5594e0d86d60bbc7064ee597b2123c5c94ee3895e2e4a76ecedd12ce269426489829dbb3b743be84cf12ad3b764ae84cd12f12a4e2678a929c37280c26689e49acf171c6b391369b9b386c75485231c35330e1f685c71db92e366e68cc3171a2e0273bc025093e39da770c02104b602f26e6cb771b9a2eea76ec93f1c193abe7f08598964b2c943d787808fcb081476b478187ea0fb476b85590b8e1f92356c0b1091508263c083f10ce2142c10487f1090508263c083f707de1ab4171811f06120824706ced70f5f005c3d746ad8f021ab428584951d5e13da356c6ad1c1a261a75fc50b022626ec87f818a9d0724fc72f4e0d9bb61ec42954ddb92b2133c4c84daf8a9e17442dd47819d7e377c3c047b18a2626123c0c1130a1636bc59284c30c66126424b84c5098e1ab42b987b11dba1e044da89b3133625cc21a8dda8f03125c319862922aa1e048ca8ead03ca08547d847819c1a08543c04e0d9c1a16cc4b047818f023a0a3d8c7b1130d3b7610d90071f8a055c058809b03191ec63d88fc49db70b8c39e4ed99d9a0daa76bcecd1cbd3b5633d85709d9b0bbc178802a9d97044c285818b1cbe26ec00d809a9d8f111c2364ec181a6122a356c6ad1d7f314475ecea90a453aee2e9864d0d153abe1f88dd89d0f10d42734e778c7a19c417785590c7139be21a8ca29bbf142c73b4b558472199a356cddf07e21ab47378b550906142c31e86710b821fc42ce8bb10a26139c5ed843516de2ab4757919913f92d566ef86ad175a0f5c285851316aa114c297807b036606225aac3f116a939be6ef83f10d5a39bc7438eb99af2133c5854e8789ce10d46bc84cf15e139be3228e6e9bbf377c7438eb9175e2eb42e98bb111e217f415282ab157a1a5c83b4eb98a1619c43fa87f117ce2fac75bc54f0bb616ea6efc6ad0a26142c297852b0366131c0c384bd01ee18dc17d836b0c22377a743c50b1d0e35e275ac655046615542cb4eb3886a1f226d7c5c113ed1fc62e0879e8d5b1ab46d78e910fe1381631484b320051fc628587f11cee2f625e9ca6314311fc63568bd70a1619143f890230b4e2f4c2aa8573042a08147024daf9d660fc45db86ad1b5d3ace5db86ad164a36be5dc8b4f1743174c7de4aa99552298c4fa4b258b8e27de2b78ba10aed250621a844c8d5b142c33885c10f3e1ab45ec8b19164a2f4c8db8eaf03ee307450c46ad93ee142c35686710b821e7c4a0843516ca2bcc5928b5f236e3abc0fb8c1d13e9)))) (q (q (ReplayFast.packedGroup 6 0x8e011808b8c6e244a011c1e9179a397c00d836b06da07a44dd850100462054067850f01ee2d641f2868f0c1e12ba011c51706d6397c280808b00460e1477040238a0207a44fa88511d5213d46d180230d3d09be28082d704dd280e34d88a4937707a45c049a39b7626ca4cfc76b133525c64b9896b935227f24aac7230d79253e1088308926b3ecc49a490d83fa1efc25482fe914b170c6c147a9867a253a0f4c7a9002a2ecc3d481e9176d1cae366872b0a3107a645287a903d22e9c4a88b4e83d31ea4452890d03d24044286867112da2e9c2a68a0d130e2ee432682d70ba63aec30c84e1207924363d49011121a23cc4c38b4f03fa1efc1f08b0c921b1ea4808850d121a29bc1b6850d0ce225b455f8bb921ae23ca486c67112da2afc4aa890d0d5a22d24aac9550ba6298c5064955945226a44d149279352280a46ec501087a249c76648cb9ffa0dac72f838106fe4142452c501122625ac31b8e5f01163b842808ea9128d1ea600a87a903d2232c50988a519be2aaa465c7a9133e284c4dd88dd03d21a5c4aa8513119625c24aaca1f1352240a46ec1e90ce22ac44aa8ab31d0e23744d489f2956723c45ba8cf316992ac62a681e9156223245bf8a15091e2d1a558c8f1175e07f43ad8aa998762eaa4ddc50b1375267e3d4901115521ec40f4899f15571a5c34788cb86da232a554c7a903d240444cf8015122618dc1b58e5f06da00845548dcd154d2aa61c0863b0d2e14048b585cd1ffa433a553d137145f143c3474a138f52244c314913293ef0bc472f49bb987e18a43ce4971a012284a4aac50d12d9232e1ac91088f53255400a87a911962ea45a88e87177d232e3d488cb12e226ec4fb85131d0e46645098dc7179527de4dd8513233227cc3298b570d2637724ddcaa51d0e2b124b8d01111961ea44aa88f1169a2ebc3498bad12e22dd42858ddf1c0a1e724b8c6e903fa26124a8c4351a19253e08f83049197253c4658513119246647d3852b098e284c5e28349136d232e4aa894f119623c24a7c8c915891836289860c926f174c2dd492387ae15a2465c7fd175922b62898bae8f531ea400a88f5002a2554338850d12da1ea466f8ac111962294456868f06ee28ba465c6710a1a25b4560863b05d2194c24f8113031601ec69e8bc0915b337c452868f06ee1a2c2e98a30914b193450747a992aa19c4286896d0c7625c44aa851d114a1434338896d0f520db41b582d5115a0ddc4bb88b9117623262e987f0915b25bc4bb88ad11963aec46447a992aa147400a87a912aa248c347864d1161248e28988f08f5322942868927202207f43d482ef043a248c1b48f029247144c60e8a0a8f5307f428689f503861ea40c348a58c76229417486530692127c26c866a914b40443d886710a1a25b44dd836d06d60bbc12f8291053a248c6fe88a506ee24da491c94f12463aec4a849bba022267c3d8868e933f193449548a5a33222924bbc1fd04dd1e76089879c92e30ba4329834914de1cf424f838303da044c4dd82d30662061c09d824a92df144c55e4937926e174c1558f4492db170c3cf495592aa25ae75e881492d319c487b8e5e92ab3af448984950a02404404584f501b2122a4a3cdd109e906ee72f836b0036008414d81bb102b140440a84f4924f043c048818a90a314044fa81c31d522142489cebd1f5d214627a880d88ba0622404c4c90fc11fc62a685ba8fcb018c05e47e187c61e1a24fc6711cbe009424f46a7879e106224fc029093e43ea2a8c3e50f0d0e961eb91a08377416467c8188802b06ec00a43a38a020e041d283a322d6454c3f08523226d145e171817f869e428205bc2130ae5005605b801502fe171c1718e828413412438c41f98e7a0c0a0bfc209016e00541718f26816f02dc763850d0ce21fc46618516816f07e45a7820903f202dc0bf901112d105fe0fc8b4d03f205fc05b8551099240444a3851323323cbc17489268aa302dc808895483f302dc104901103f1086e08d821b061107e60fc895d134225e44c983df086a1e1c4cf84c717421c0c4d141f9930a11240fc855112fd07e65e88e8712c505fe05b82090d2e363c808817f12ba25b44bc899307be21443c3417fa33e05fc493896b12de144c4048ebb12e105fe4c2817f17a225fc21a897703f22da20bfc963086a328c3e4896503f2258205bc20905ea05fc05b86971b1e1a9a3c0c3571aed07e62e086510fea46dc0fc91308d4f2acc79382d505f60be407b81f70ae215cc34185e1819e16de025818a816f02dc0ddcebd0d4d02de2db817f04121e044fb80b70af2155432889130fca06ea273c67b0ebd06ee27385e10376174c4068a97154e13244f8c4ab0c2616ea406ca631d2e22ca0ddca21120a1fec56882d7037630722f0cb890a5b2ac42e98ea689cf139c28984350a5a2d2475d89f0816f27dc3c085b702fe02dc55c85e11d6e2032434c54f0b7520365f28a1d159a1ab62e98a628bc3139c289843517b62aac8cc89f88a2f3b1c2e386ad1dad07e6028855507f60f0c11c859a8377298c8cc8ff5229207e42f085df0a2e06ea3c0c5b702fe08244fb880d122619442aa8aa90a5a2fa456789030f02287a296c48f0a2621a433d86832006131c2568e9b0a591f960bf86510aaa171c76387e50add244e55c817e901b27dc55c880d12262fa456789031566) (ReplayFast.packedGroup 6 0x1df40c440b9802a141c33881bb0c4614b405c8699114a1a141f3838a83d30f940f443e783ae12048a9438b8ce2005428386230d321a1445282e905c615441f388011cb61534270848f07162d1c45e44e1920e33cc5ae438b8f0e0f944b540b9837614b417482e30c460b5400a85070ce202e42e686850fc21384400876b091e1e1c1f28b7113fa15341c5480192e626cc4a8899a8fc3005434e82e90c6e141c7d784f70a3614ec22081891002007405a809a89c32e8c5048ba5171615341c585d3207a138475d477d8a0e119c34243e791de1df44c140b985d20b8c31182d50c6e005428386710172075c34e868513221f844068bcd0a9a0e8c1f3817f0c31203640684f68fc30b545cb88ee81730ba417182d50fc202e4412854d179920963b5817f0746186205cc2e90c6e00542838faf09ee146c40080b911b91f864a989b3136a1ab449c477d93522822306c1d10029174631590028aa30ba431b80151f5e146c40080b503a2454a296c0150c561a5426d900284df26a44ef41f5924207f44da41bb84de07d40dd449f802a075c2838e5f0312006c82c41bb970206ec5d8855116b106ee00a8507037507d600a85070ce229dc2e681f503ae1e020fac0150a0e19c453b836b1cbe288c0fa8fb5110509be00a826f08f62f345e78b811b0a2c5a1f3cbed1b0a2c7a1d1c64d142d0d0e233818884df09bc1a18b7d0fc22c4a1a1c671002a141c4b6826f06860e8c3f08b1487470d0c6c283a30ca2008c58843a389be18ec24f43438ce20054283896d063723245bf426f91960c6c00a85070ce229dc428896d068609bc4818a1f17d20ddc86b426f802a19c4283896d14ee21441a1826f07460f9c4d48a630ba624121f3c8b3144207f47d443a394160054338850712da0d0c1d1860f175e0ddc84443a3802a19c4283896d095a03dc84286ad13310d0e56888c9159d09be00a85070ce229dc4b6826f063729bc1c18385002a397c7ff905084df21445c4852d170d07a61f18af882ff123c5c040238ba21fc2010c47d0179005601080151766008c01080151af2133c587408b81ee12fa011c26f004307a401082e30046268448582e90635008e01086370046142c6a38d7902fd008e1d1860d004607a401082e901160f9c47388b511fe1924247834287cf243449343a3804615340f4802105d20b8c16a892f12f2192404590cb132507a60108637104a142c6a3802107461df40f482e905aa0be40fe83e683d31df41d181e9123e209428580210c6e248a3bec3a300420b8c0f4877d136520961d1802105d20b8c011860d099620564bf8a07135223aa3bec2e91269167e2d8894488bb073c13543a38b3e1174285817f0a9a008417482d50c6e225440a83a28b3f0084171817f03d2376c6bc445d88ba05fc01082e905aa2e5c2cf83a288bb05fc01082e303d21df46bc408b811600820bfc1e911fa05fc011850b0a9a008416a8637112905fe01082e312e100860108bb7004223cc489817f104a142c22e8d78928f18cc24b8eac86f3156c1bc491383d200845dd4825804220945db48b983fa159a412c02102fe209401144518aba1142412cb7712f623ca306cd79004505fe010817f130d177e1f584c28043177c01085130c19205626788d08c1b1914347852186da0daa22ec4c703fa0bfc3df80f70c190f9e7d988b887473ecc458402188ba177c0bf80210a160f9c4c28d79098e23c408989a9097e282c314833f1aa50e0619f80d8804311742ef802112ee35e206cc69b104900862ef817f1ca21cf41b58e5f0042148406c84cb0b3e26a44ff40d99226188406c8e511f6645542d683a3117503660f6838106fe0db448986330c5203623bec77d12e9117622e83e71d72177a22ec5df0c8a205422e89470cbe25de2658b74928f177c0bf891306d6397c314863306da0e0c1c2802103da03646bc859f8996238a06cc1fd0a0219144bb868f0c2a143c2b3868d09ea168c2d685cf01b23a742cf8bc6902b05fc4c285df02fe0dac290c36d0a02407428789471319117629089bb0a4205fc22e899e8a4305fc29083e7130914860bf898508bb07a4338850112260dac4fa86211d52069c27a88150312036422e852093770f9c4cfc8f11352282a491c1fd0dd30bfc17c80f70c2a248c26145df8bbe008c28581e902fe2644289836b06da1a3c47e861112ed18361eb84c48bbf008c0f48bb107cf125448943dd8406084401543a383da280c16783a30499008e011826f83d200545e1402383d2008c4878517134a07f45fe89bb0f7e0f8c5944023804607a447e40239376145c01182e905aa18dc5cb81e9136624e42a6864d1226432c4cd426b86aa35da011c0231376145c0f4826f04d62fac2898e5106d6183451d426b83d205c41ae89710dd207f43df83e707ba153468685bb20b609ac2ef80c501061af420987230872144c274852f0b060bfa4b8c1e9132118361b6900884df394430689b3147607f4137460d86d60db4280899112ee34343088431154d008e0f488fd004607a44dd85170c1a0b5417489a3133e123c2a689710c3214343268977127118360f48bcd03d226ec28b80231d6e1ba4509897116ba2dbc30686550b9e07b42cb81f51cbd284e0f485170046284a374ce870dd207f44cd4971933e25444b84a1386d60db42868bb10a261a3c30889771321)) (q (ReplayFast.packedGroup 6 0x15bc2319120802f170431e8017041e0b142b882810c5a022444184848c5f19541198eac88fb155c1f7856e86cf15dc2b8855707f5005e2e08017236e07dc42887f507de15543c9893f06ce22a4030806313261dc2067c50b019d0d9e00b87f510a212e42858793019d005e00b88510f2625fc52040178b8224fc4bb863d0b822144285847d0c5e005c4d986730f263ec445d85770ade130c31a86270216332a00bc01706cd22ee75f88508f2717041fb8ef28c5f1a6c8078a9903ae07c41db447d8b8211f48db824504860acc428850b14dd11f616885c112ee0b3c15f847d0c5e43fc5498850874f0e9c057462f8aee15bc11b824311750d9e31783670f26244c3da447d85a2214423e821501362a4e5208a9288fb0afc16888510b8215dc2b890ff0c66156411a847c90db055c436447d8a16044c25f847d031a21b60aa825090a31704428897710da098a566c67d019d2ae683186b291d719144754ab38b1e18e2428c851120e441a558c50f0a8d2aae0a8814f04a521464288907182e0622553c22f0be52a8e2e091b70aaa08cc4c9821518b12a6624281d301a60622428c5c1078e19f433b8851152612144d980b1236e155477c8233132608541e182ea932719542cd48518b8225dc280867d152626cc8db81f7153235e44c9885095333b7460e877c95270b4424249778b8218f44b5ca2300291e2e76689768ee31dc400b8c1d0f151df64b5877c823f0fdc08f4a7f9ada069c0c449778a163ec44bb802a917718d431388ba94df18f46584a61816a1212522c443015d290608981d1030927d60d389f494770b8485f4a39955e133454a46cba18a1b2a511c6711105284e2e08570940f06bc1b54a03852209824e7c52309e926ee0598484936712144d2d1810c15268e028856e93430b8c182499f878a00aa493c92714a6133453049278996249a4cdc0e10251184630883609333327c057499385f2430416b89ca930339ac5d8496b9c36133c4b5433581661492197c32f028a0cd24bfc47b20b125ee76883951d9125e63268fd491bb140424e88dc82ff05fc5d849779152042c4b8c0f5027e061a4b5c9df13ca132c4f749638caa0bac31c48e7893e239a4a2c2930b2d24d61b989b8925f276c16e8a4a924f133c526491d866203cc31c491386e643f2486c5710c6a0c0a485c5710c6a155c2ac830902130424015490385ca0b9c015411f87de047a175c2eb1205241e0258c36920b06b40b1490385da00aa476c68b0d22192c545837315cd22d602c8d3a823f047c45a48e794960dec4ed48bb865e22ec19848d986e61a3a45dc1ab071922d68a5830905ca00aa0e1c10303860612454c50b1f6200ac08584be9107141c7ed485192e626944c1899b17a2259a18dc31b15b52056088830a8fa70dcc522477d9dce2822306c60d15462aec2648ada8c1b2a4c26684cb1531145e7a58f37072a3baa251ca4106f6273a24fc37706e6272a077c50714ed03b607680ef0c710e8e32283a288fb142c6f884be839b07344c0437f8a1a33521a1c50109e10c6e5568ad315762f44551426f811206220ddc37f194902460dd80150a0e1a740eb847d093e0624311809108ce32ca0ddc01508f60c6c3e980b9098e06ec18d826f002a141c59b8903182227644d98113098a0f5c8d1891e863702e40dd826f002a0d0c2639023191a19541198113128e1b72137c0b9063609bc1f3c60d17990c6e05c81bb166e0d0c44188e706350d0e05c81bb068623f42638902868706ec1378b3707ce22d2137c0b9098e240c0ddc01508f602e400a81bb04de128c47c8851098e141c1a144a3817206ec137877d0fa600542519023135216c42d689ec8947131c2838a7f0687044c70984c484df06ec05c851704de20541a1916712390d0e2a688d90c8a22a445d85ad099a15348af84a3068522ee4828d93117522a68b388a891b3459c4764815802a074446c426f8a2e06ec05c826f102a13344b189a922ce28e2137c26f11cf2324266890d12c909be322826f14fe408a137cdbf04dd236600a85070ce20624233845909ee44dc3108fd09107238c26688d08c1b38445be45d196ea133458541bb8a2e06ec44185d1119a248435688bc8ba3220c45a89a9119228f21f3c897179e16bc58b4343968e22ba0ddc0b9002a1a5426385d1002a1a5431d81ba8173183433880150a0e02e431f869d0d0a0d0c1f385cc868719c400a85070c7e1a7434281d7068518366bc860c914b168c2d689ae90a316c42d688d8904b3bbc79c83951e99183605c80150a0e209442880b90c7e00543068699114a239c41281d1002a1a6428385471d52149247fc6290979239e00a84951cbe00a447347e183ee1efa306c0150a0e02e43f0882511fe183431b82d5097e44344c8460d81722094765860d002a141c08984c508c6063247fc82501720054283867114ee173447f863708c212f247fc0150d2a20948b188fe9207005434a916291ff005405c86950a0e19c453b85cd0c7e06ea475c64b1791239e28388dd888213da465c0b501660e3a45ac8c91369220e4d1891e83770054283867113ea071c0dd48518c6e350a412c01509ae02e2406c481219d20062d28c0e8fc302e43bec2e3023e1cf4184476b891e2eba24fc8cb093d15461a58d768a5b0a541c740b99af202e2270c3dd06050e2e06380688377) (q (ReplayFast.packedGroup 6 0x45d27aec23d1c613d5662d8e34851b0154146857d0bbb17746f3c227000a379a67fc063219d337621280ad01460a0c1e08cff0af202a4715803319b93cfe0d5813299ff028c67f80331e7d3d361208e309e8b035c6bf4f41884a38fa749ce930a493cfe71882391c551bfe37f8fe30e3f431c09440139d1238aa008c011002604a482789be827b1c7438f8fe3207e04a400789be825b3cdc096813d1c613cde0a28e30948f0a147f38e2e825b04b40978a4701ae3b0a523c12f00be313c6268a4702ca0c9c18f8f371c6e3cf61e78fe09e6f11dc3ec8e409e6338c41928e2c88d711ac8614f2f8afe38fa111c00f04453cb60a98e309e5738bc793c2491c613c961928e309e0b0c847184f038e0238da000c2290d9e41940008de69df3161423b90932176102c009806a9deb33e471a4ef380ee389a744c2471c6139f629c85228d931b247124e79847238c271dce31028205146bf84231c75354e23b8e41193245c423f8cd2948f050471849d59aa639e24e1c9c313aa0dec52349c386ee0dcc4e14abb9576214c07d89529cab39547448d531cf93a261ca8d531d1135966bd8d610b0a341a200c0510801342e027812299fb33f42be857f1ac933f6685857b19f93bbe09580f49dd7012c7064ee58a7e305a771c1cb0a8d3b86069846509093b5e1f090b89dab158c580493586ee24d23c1c6930f053b461ee83069d9700a41ff4ec98a9e443a763c2cf04a93b0e0b28cc702b93afe11982529d7b14340c44d2f86760b846974d4180fe350275dc21306bd3ae6162860a8e1b172c7e145b5805e16d46c9870d0d7529ce2e08a729d4f0ec409d832c9d3b38842b84e9b8aaa19442cd8b55236d1d4e31587529d27148c747c4fb09ed271e0ba81be8bab271c2ea8c969afb171c6be43ad84660b141d64e8b841620523cfc5c50f3d3a1e24d8d049b8317241fb8dc09d07034404c49ab84ea426239ad0dd0e69229645289a70b4e26aa73fc61505f11ca638b87288dc301b43708b8a9cef116406984869cb7075c2a34e538852355257fcaff01f62162722c46307f1122629384889c37034c2318d009c3318f431d8641135a03ec44c4e1183b609aa445c88b1c22408c445863d0c7618fc5c08bc30952457a709c6790cfe182a708c63b0c7e0f9a5c9c89101f62e4a707c63b0c7e2e32706c63d0c7e30c2702c63d0c7618fc5cd8ba50b5e2c2207ec1cf01f9222e07b863b0c7e19044458991170203ec43f863b0c7e2e340e88dbe911703dc340863d0c7618fc320888b095213345c68b0f12b216b407d8b1510ae07440c6807b08f6114c578488b8c7a18fc4458b789c03179c83f4dfd8b9e1fc26f8c0890501331631f8cc498ab006c62a4ddf842e46da6eec20f1bb717242b846b58a120fc425e42af855e1ad26e9c63f0cde13f43424dbb8a2646a26b3c999078a02ba549c5c91525354e6dd8d531acd37462e385769b9b142c2614dc5867233026e1c29d20fd36fe34081869b7705e46b34da3851608a2407c477101d364e06080689b1f0a741324d87867e35b6119824c994f14242624c578d2a13548014c5398ae329c0bc8c5298af05dc0b98c569acf394c0b98e469aa705dc7614d47854617ba6a1c0e9025134ee074816c99f311546ec46eb8726019a157c6eb055d33ce06e848699ab0f04237840a999719244f04cc38166121a659c1ad22e5329600c8ca49957418c3794ca5804e0ff2651c029004e0bcc235400d8b9215ba005c00b0816003464fc0130bb931662e0900e987f04641854c3780a20872605c35104260c0c31586351daa199a5f6c34f17d92fee481802b020a0c125fac23107212fb62e08213127e3f342b883070792013c082802a863b0c6418e819f025128ee33785010f3d1cb63208a3a8a3314640b690630e591ea617087a894e70b3c34d835f0c1617cc1508a7288770b3c34d843a97d71d6c1ab919f0dfa093219bc33720310b26164869b076d2f4e2e2859c97a3017c76c4bc58b0a15f47b04bbf83061a125d6c66d1fae1a4c2454ba18062038c0b980c702da2ae403441a18342266a5cbc47523112e4606b805d035e02f25c5c46f078210225c4c0e3032205b25c1c529032e32aa36ac0310da92da606b853509092d8e0fb824e96bb0d141964ad188ee07845684b5b8a16350a5a6c4fd11b52d261aa8162968f18d431383309687171434d82c90c152ca604c828086ff02541bf479d8a161e72593c5cb1b852c962e48d9c960b14046e94afd8b92361a579c4fd20e52b663298695069244ba56bc69d20d12b462c28c0b00d52b3e0c9899a953311ec22040438086404a1cfce8f073d2a4e10791b694df013c1fd49b382660b9c182492f89ae1b723e1c4d70f8522ee7078b05099e2e4215cc281057209923d6c5132011127e05d85ee802f170400b8213069e243200bc5c1002e127c04a820f14cd127e00b847b093d1dc61b9868c8d5f1ee48e0449f802e14342e0849f07e21aba24fc7ad002e0fd42e0893f117615bc31986350aae127c497802a893f170445d856f0aae18d43198015127e005c3b883f50056040c5c6849e925f14340818dd301ea04ac2914913825a0cc224fc0f5025a147426e83891af22604497849f1ef122ee00b83f50b8224fc1f6802b02061434231818a90a318a431580f487eb17041fa8ef28ee314342e0869b1ff6) (ReplayFast.packedGroup 6 0xa2a052c05d01ae00143ec406b9c4a067c3644057890e141424540119c4a1c2c717800500ae1ce471b8425014a0284051904100c238b42bf8011027a102a02bc70b0349007e0cb90ee802700142918125075d002e71383151c6e002c7128057045201dc0cc80f51c5a004c717829d0e1615e400f8e3d08ea1b443908410803f04a4719801f053a03d40058851062a38dc035846f1c72354c2cd406b825238cc0098e2f00d6007c002870b017a002c712819900ee015c11480df21ce418c2c0830d07220d740b784df0669160603b80f51c5a002c7128199002638bc385829d0af208a43674129802604a471740138026390400f8005055f0a5c820429d800a004c720806b003e460405e412980d603d4716800b1c4a007c00280bd01ae036c6bf87371c5101ae14e801381ea38b40058e25002601ac717870b02520c4c145c29b1c6501ae14880138d720c5471b847701ea38b40058e25033201dc02b8229149240fc1458e2f002601ac6f38d7e8517002c71280f51c5a38c418a8e3708ee0664114807700ae292481f85850486461c7154129862a38dc23b800b1c4a0664114807701ea38b42c286ce81eb001407a80bf0e16160471740f5825203d40058e25033201dc18a8e3704520a2c7208e31048238fc6bf857b0c390a2e03b800b1c4a06641148057025203d43668fe301be00941508235061a049a07ac3151c6e002c00f8025000a11dc23a8e411c7a0a8411a80bd05da03d424e833482530abc14f86b9001638940cc83151c6e037c00f80051c7e02f4094828a855f0c54005801f000a161c15080bd01b6037406b82af1c51161e42888310b2a18cc07a44379e9a38b2094c6b120da04a218ac0271fc101667ae8e2c8017002c02c829d853a390202cc00b00b206961488e2e80b3002c02c82991c59004e3858585234a004a02cc0270b161c2c0d280591c4e01dc114871b004e3f8471b8e3b1df1069600580b51c4e08a400f80a1033a06440cd8e3d1c5238cc64c8f2d053e39046bf8e2d034a38dc7a0880e834b001467f400b803e001405e83970b0e39042c98e270322002c71b84371c72069418a8e2d00b2389c03b8229003e001405e80bf0d9a1bbc21b8e390baa38cc06f80270d9e0c3465783908017161c720801f000a02f405f83151c5a389c114858508ee002a21bc4371c6e161c72084730862007c00280bd017e175471983151c5a389c079822901be009c20c85790dc63a4c71e44378b0e390418a8e2d0b0a10da2c3c01f000a02f42ea8e3301e603c40138c4f189a07c42f785790b0e38dc21b8e3908fe110221bc01f000a02f405f83151c5a389c114846f001710dc71d800a8dc7016403b819d0d9e1b3418686ef07220d7464b46b9803e001405f80bc8823327c20845d586da03c401285888b27009c2c5c4771fc238da2c4c36b04c90c5679280f301e200946278c4d046a0c5471b84478b16164c31c4315803e001405e8f45003e001405e80bf189a313c07980f1004a08d41468e4108ee15e471380770452111c7a08314888f007c00280bd086f06441cbc0db1c510a2e06b8d7f084a01ba114c229051639041448f7085170a0c01282650506007c11480270032313c6268ecd051617cc146c58915650a2e013835d04520a0c06f8005093a111c7138e390be615e42c88e370baa149471e42299c5a007c007ca47000b003c71780051e4e35fa007c0051afe38fc114800f0bee390414586b91c5a0a1471886b91c5a02ec1238e2b03c226fc2bc85f08517063c71881410dfe3892114c5f5001f1ae471680051afe38fc7448e2b03c20a941268f2d1c52032c1428059031e0504712800f0e0e272471981af1c4e38f403b871b0dfe08a423889bf1c6e38e40d2c57920d5003e35c8e2d050a42ec4df85790afe105c71b40059c7e1ae4716800f018e38a40d281a71c4a389c7198313138a10dc3728fe3000a40fc35b8f850af2368a0e0c6050915003e00786b91c5a063c0e08e370afe1094005828b1c661c7c825806e83831c0471c80790d7238b41cb8e3d001e063c1468e410382434c7aa41c180f21ae47168059031e02cc35886b7216e41b420990ef0dee32b41428e331c5e069c0d58f830c0a38a47128e270916431c271852702de3df40e0400f816602941cb8e3d08ea11c471b8e390796003c2158e3508aa26ec54c8486801f02941cb8e3d08ea38dc007906e872f1ae4716818f035a06bc71283971c6508a605686b91c5a15fc23a82291c7a06b40d78e25062638ca007d065082641b405686b91c5a33c42bc89bf0452077c0078e791c4a0c4c71981a70dc638a273cc18f017606b47138e3d08e238e41e58265195f111c1ae8cae99e3029435c8e2d031e39e47198cf11c7a06b41cb8e249cf306bc71e8cf188e241ac71c46b98d723dc2385c0cb019238a47968d7e8d7302ec71882411afe33c435c870b1f0e38cc73c8e25034a38a47b784449cf338c41208e791c7a3de483690c704fd3e1e7bc906d0e3f063c0d5871f1c493de63588f7919e338fc7b880c919e201bc71a842518b638da7c2c06d0856109471a8fcb1c6d27160d289c49f0706ac4e2c9c51c4939e60d781a91cf13e063808e389ef33d346bf4e799cf238a27b8cf5d1c5d39e67ae8e78938b27147134e7981760abe7178d7f1c660e5414380c71cf238ac1578f6f84ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33a64dc2e5212131ce2e38c72992f142c2624c8d94c208d2602ca910b5e296a4eccc05180e276460847b18f62261a627c63f171a35c2626c4dd171a3d92614c07500f23932607cfb109851cb602d8477212911a64e484c0867711a419d47078cde18e424ec49d093600aa234c3d10e5911161a683b0862711a468042238626111414382230e0d2ae648e8ab917f92d9e57b8b4507c62d9a604c0b30915300616188ec91c713344714bc59eda2f1478c4bfd8062031c1874bf981ba122a5eec62b0c6a165a5edc4d7153e1b725d0c2ed03c52e260b4836296ab083c162816b15cb386c1404ad7804e00740914ab3840208340154aa39fe6342a54cc3df099212c4298817908a526765fc8bdb17f920b64ce882d0372252a546c1b9220529f60b98da494f7083c0b54a6786e64332524c0f11e7d291e31a862b0c6218dc87d8ae91b1e165a4e4c107022e00aa382c1910e091a8e27e86a2938f06445d049c5887a3a1a037c0c900dd02462b080908173158405c41c181ba07022eac69d0ba91b2634e86c885331a6c14c49bf8a663b82003c0dd000d177e28485de932b0d3c7454931805e364a48ec173171123b627e8d5680bb189431685e90b3619bc7f58d47015d004606d8c290021010e02e8042916b46a4476485185da2472407c4d715ad20061e183cd09851f9602690128e0b030c4e3458d8332350a111d0752176088c2c64081818a1c1404047e187860ff23e1c5a316651ed615285fe8e6f1714662470b8e16005238fc5c707e211f48d086330ab237344ca8a7a8e17172c6c145818b022d0a37fc63d22451bbe32891b70472464a372c34912611b8e34a86668da31a7464d8fb68d9f03dc0c346cd8ca215548db8b551d591b262838e5a8bf317642fc46c58ca2400a35cc4db06b619b2351caf319f2355a334c63d2339187626d87828bbb2a8c3fa45d58a061f0a0d2c63f0349164e1f887f48b1f0144765821c8b17162c60785db1821162e2e985d91819161e03a8055018246c219dc33b17f6045480c458181b235dc2b3c0db0021139634e910a8933142425e44738a86305a21bc29f04690cf619e8cc088230c0c3158668870f08dc30541d983b20e1a207c52907350ebe45888fd1b8e23ea1cbce7f0acd0a361f184b083df08cc2c7828d03de0bca1c3c2cd07710cd60c981be864f1a4c75c4325804a00a478f8d7d07fd0c8e0278c7e863f038c36a431588e24342188c189008e061a14ec34f0a06046425f8637092e126476842998b8a374a145c047013108a619e901883cb1f4c4e84005800a1b140f285b10b5630020f2c6c518121584362880083c30d3c40a41a58d3242320cfca7d17b905be2e2820d14cd04f624b862e825b240c18441298ae618d4184412585c20cec08a830681eb082c6e240df8cf60eca05fc5c50b96121a058c5c90ae902b62638b5a81570f5c218837e814b0a041eb87e080d73ebc031ca070a4501860d7852280b319f433d846d005b034c04b40138ce23312008c2a321c1003e06580de80170c4c188904f1b45001e14b860505a500162728c8d0a8a2cf2001c45b21fd00060038e2d1eba000418680071c5a02946bf8003015a004405f8e2f000a38dc71f86fd19ba15e471c8ce31de900060008e25014a35fc00880bf00b238bc0028e371c7e109403786b1070e389a003c003002202c4007400580060a1c71982891c820a147168f050e11000e00880db0006001471c80071e0500160008e25014a11c400240078002389400880a508ea036c002c0131c79000e03080071c5a3bcc02c8e2f0002389400880bf014a35fc02a905f005a000c01a8033216238d4715830d0009001e0008e2500223bcc005800680c300440008e250017064c1cb400780b238bc0008e25014a22d46bf400583ca004405a80b1014a35fc00582350af200ac4cf83c31c7238dc5728e3e8003002c00281331e62000471b8f2f00b238bc14280a51afe000471b800b000a04cc0968011017e38ec003405981ba0042000cf3700160014099812d061a004405f80a51afe313c62680db01ba38a40b28e2f064a0c8c193831f1c5a38cc3538285032a15e4000401180c238dc00280630022433c07a4011815638e403c801100c238dc2bc8416802301ac00880591c5a0a140528d7f0e1601542ee40f59c6600140d181951c7a39f471440ab80c23c0a035c0611c6e01ac72084731f0101ae07a8e3d0022016471682850e1602946bf80ab00d638cc0308e3700c6326207ac01100b238b4142870b014a35fc055806b1c66018471b8063000a11e43518e408157002c002812480c3002c00280f501560184092c12d026503d60528d7f00221c2c02c8e2d050a3cbc07a8e3e80c3004402c8e2d050a02946bf870b000a389403085791c7e03d423a8e3d1cfa004a030c01100b238b414280a51afe1c2c02a80611c82161423b87e30bb90186712801100b238b40528d7f000a38fc2bf84250fc62a3471e80130f6a370a02cc29900c2001405e40119c5e38fc02c8011000a15f42bf8e411c6e0a5c3f24011814a35fc092805f00c2018c0088e2d1c6e109471882431c56078401980690d621c5c83289bf015a103a092c005206103d6212800681bf0a2438d40a59e563a240528e4100ba035c00280bd1c5610dc71f85f705063cb4714857d03c226fc85d87071392) (ReplayFast.packedGroup 6 0x177423d86990b8215dc1b3804519c2182c553824e99c301cc2e082bf05a215dc0f18657002e11ec1b38045060e2a8c05e834512c304bc4b043638d320cfc1678c5906c632be2b383b88bbb19543fa8555046617741f68eac92c3072c0ad4307927e0ce417082131f9a15c41838557021a29ba0f1c0730b8224fc4b0847d0f2634044e482eb03c600aa4b0c6571ded1fae591885d16061fac4b04c91899a3bb259ec9bb20352c66530825e88d311f42b786330ab211a254bc5770ae20fdc6af46b587e2420c35a4a5b8aee0fb46ab4a5588fa0fc4639856f0ab2272223fc47f0179191e2a782d90117191c70b861905f6131c246808a80e701cc2d58a55161d01ce52a80731779295603985a30b622c42529c4fb0d090e061be8380838b0714280915084bb00a412e4a518d36037c3054a3f809606324b3c4f10d0218e209fc157027e0cc2090c383070a02f2086c1210219256e28484971a0227241f984c492971574319855b139212fa3f2c6830cfa182a261c7e5098522c60288f088b3f167c4a540739af222c432c82330caa01cc1b6868d0b9e165c2cc855b1fc124ee8068856926b133c2d88bb280e70d14119865511820cb45ee812f0bce02f420a80731d7d244e0d780bc821b043401542ed85da244a469d00d153522fe115820304a1049610881248d930d54364485986aa2cba407c355101d212e28690288b5b296c88e85ad161d211e2d69022905336444b347ad86f61eb2410c169162d197680785c3182d05a632e816913c2211c41088291096216459e8b890086256c4d483550b02234a42cc37b1642338459e8b1a909729545298043127626a445f829914a2370c3248a26905305a44f088471096293a410c65d195e05a44f0884710b6010c41483550b0226a4410484b86f6192451785d4908f278432e8169195e211c42b82dd149a249c0ed8d910aa224ea423cfb313c10d8e16782cb83b60b2a0b4ccaf0cba24d47138e29109635e44238fad0c922164517839b03720d8c0b48c51163121663248859220614a43474847947e211c8068a52909738a432489351f66131c7168e01109628bc28186990a8e32445c48a969c03140c34c84c70c9238048814e2d8a061a6451f8e2b9c020e6a714c935137220d44e68e29201a2792714cd79098e191434c85031b4a38060d98e009c4f19746bc89e11c4e2e32417c82f10a9389e49a8a39098e38961cd81b30d320e6480e82a50a1e298c2a385cf0d06182a657ccaf08ba1972657c93513c2389465786491f66131c08990370d1e2c2e5858513161938964f08caf171a3eca657c65d126a32bc4f04e01945e151a657c5070d323ecc26381d1223e151a64dc0951d792cf61bd90090a1e314252dca5b13cd2cbe34e912a94b7326c811465d8cba2cf44f78a5b06f619348448b3a8cbb197465786450b5a38041bd8b2f21122762368c4c70efa1b260eb86d10d91380664d89e6926b24d44e6893506f628fa6f3cdfd201d378e4b089a911ad37361aa85809b870db421d429d89ae0a72021c11900851976665865c9b471efc4ec45ad8b5a2c52476cde311d9365e680822d1d5932be6578a5a827b18cc09e4c0f8a16044c0e881868c0f2c843039110813b034404e47af8f5e303a3ecc7af0fb11c1e3d78706893b1ebc24e433b8f5e0cea234c7af08d11f963d787e495671ebc55949c98f5e27222b3c7af0acd1b463d786d08e3f1ebc38f45818f5e160220ac7af08290a763d7829c825b1ebc09643258f5e0c921bcc7af06f111ae3d7846a855f1ebc15749638f5e258a6afc7af1abd364e3d78e009aff1ebc83f4bed8f5e2fb25fdc7af17f507363d781cc92171ebc485478b8f5e1e2a4cfc7af133d06ee3d781ba91531ebc45449038f5e240a08fc7af023d00863d78020901b1ebc40642eb8f5e0baa6bec7af1d9935663d78ed89aaf1ebc6be43ab8f5e0eaa6a9c7af22b1350e3d790309a2f1ebc867480f8f5e203a15dc7af057507563d781d499331ebc64c40bd8f5e02f2015c7af005534063d78fb099ff0b8c1a7909a99e3371c4f04ce38c820b8479e4927924e296a66ecd97164133160fe8396995f29542d68a58993727b42d689ee864f17141934b31886a40f20f4cb0903d22cc2646c9e112b2215c6c88afa89c31ebc270449987d61262084c7af023604225fac3bd07d127ce10b85c9121926861a688398d3a449a272c5c70a0a13923eec69d2139196e2ed87f08bbf13f481a45b79efe3c8c2bf8f7687bb02542e5828081df1724077426f814201a20e9c1111341033e0e9826e80bf013c2db404386aa18fc8488d17195e18dc318862b05ce131c26b80cf07ba010c02f87dd1ab2056a067ccaf09b2135c848863706aa406464d85df019e323441c865b116322c42d685b3161d22c65e085b11629196e06783551936406465784d909ae424431b85df191a20e432d88b10b5e2f3a458ccaf09b22c5a41cccaf06aa406480382cf1aee03640e4815517ea094a32dccaf09b22f0a067ccaf09b2196c5e190910c6e177c68b821106aa45040678caf09b221fc47e8b171dae2d6232dcd1704220d548a090910c6e177c06790190cb6192450789e113e622c476b88388cb7196c65741d986aa0762646c005191a0b3c135815504a532be08c90910c6e12fc284892f090632b660b826a993f06cc13540cf8232)) (q (ReplayFast.packedGroup 6 0x407208fc11f1d29043605b859d016e09ac03986570aa616b408686d18da2216c13586a383ee1a8a42dc26b016e01cc32b85530b5a155474a91b707ee0fbc341895910aa236a368c0b704d601cc32b85530b5a3a8c2cfc9eb115e20d44ee807f089e10c421a8ec513c5154e2a9835f042609ac05b85531d460d7c0fb87f507ae195c00b86a300e6167a351cc1d12b1167e4578835217227722a9c6a3016e0a74368826b0d4635e426386590d3202dc281807313c2167c2a98a9a8b3f01cc05b826b0d461a643688d79098e19644f085030aa6167a368ce110d4709ac039865702d202dc00a8d790d461b4442b900b10b5215e54d837710ad216e135859f10b6103e8cc8377081d216e46a89a912b9167e46289a90b3d215e42d88d316411b460398faa8d4702dc1358d79098e10ec1b6901d0a1e1a8c585426b8b6216cc13586d115262f02368c6d1016e210413580b70b6216cc6bc8bc11d46109c5ab88fb217221f242ac6291b2d210626b81131082325a368c26b0b661b446bc41e184260782086c129185a40941f782e502191b462678bb88bc3084c61f459d8a16044c183c1cf030d09ae1358a93016e18fc135859d0a061a6473885e10c8a1b44100820d1a0201cc2d889c30712135c183908b07862154123865f085a10846fd485593860e247a4842116b91b4605b85c5058a120423d850309ae303c368801d16511b467f086d108a2315447f46d18502272470d84c48bc302dc28185c50c7e0a645a191650902229c0578c990ba916761358a9307a509ae05b859d04d61fd41fb85c10ba311f449f83628b3b09ac05b85551d0235e426786570fea0f5c00b88f310ea42e45a7455386ee38aa1e9c93500e616c47d98d63144909ae05b81ef04d6303c49a426b8b6207bc213893511ea11ec2d88b51217221da0f7cfb30b6201cc50740b794622a4c51883d3042607841e9826b03de28c42aa80b7042646dc2e38aef07ae154c46743d384d607bc03989df12ae388413581ef119e255c03989df05ae19245188e95236e0f5c34185c707a617442ce82fb01ee21022e8caef119e277c324865f21721b4441743d387ae255c46783d30b3a197c26386c88b3b2bbc2a9d0b910a90f4e577865f05f642e4229882f01ee01ec1e941ef83de09ac2d98b7e84d709ac518821304d60d3c5188e95236e171c7f98f1f0d060f5c181830b0c6e03dc02784b1095e267c24784f70ba109ae2a9895904d628c42ce85530bc201cc36889e105ae307417d81f701ee3a54420c1d1120e3392368c6570efa183400a8f7d124d09ae2a9807304d639622f0c0731919154e2f0807303de16cc26685528bc31334135ca310bae07dc135459d9af2131c51886570b3a1b442f086c91db9178671085e08da301cc36845e19d2a46dc34185c707ae32e407b85e08da3195c1aa86d08b3b35e4266865903de28c403986570b3a263476e89650d3a076c1aa907d21111676266859d03ee20de6d38c1d1069167626684cb098e3a548db83d70cf61a0c65c8df315fe218442f81db15623792135c26b1d2907be5188a9314620d7c1098d790cae28c40f7835f03ee1fd41eb801700e62e3423d859d11c6219c85c8b3e83df28c475d81ef14620d7c0fb8657002e01cc41b84cd1472133432b882f1b4e3b7241bca310fea09ae1eb8f0683df28c41af81f700e607bc13582130b3b277c60e895684d728c432b801706be084c0f7807310ae25646c889e083df28c43fa85c10c7a09ac4208a310fea195c00b807319f216740f789ff10ce297c5c485d08b3b28c43fa807306be210467c82130cae005c0f78fb30b3907be62c835f0426170449f87f500a218f4039866f093a331c7f98e8f03de27c22ceca01137a24a4540883684d7167422f8ee504d521065188c590b9e21024f8c35f0fea014466389f109ed331e2e0893f198d21065188657002e1fd41eb84cd06be084c0398fb31081331e24e8d0493e31a6c1fd83c30b32179c3028ee513760e441db484193e2263465e8840946301cc32b8cd30b5a16c42d98a31198e3eca669c0731af22a24663c5b1099a2de2544c657171a384451cca39098e2a244f04b5d8712270c7a54aa78c82082c67f834f148e0c0a54bc3890aa238440e483910bce1972544c3771c49296e1bc859694b32a242d58a5891d3233c2d588e8935f0fb470e4961809201340c646dd8aaa464c1e18eac86430954190824e8bbb171c52d409f813e25942d589ae8253084c09441f18a16171c6398dd1021607c204fc5a7131501ce04f80730b4e16cc58845738a0e459204fc073013e15cc2d58b148ae7027c5e3449f893a13c2039c09f00e63ad4669849f017a0a5c32a8233232615541a282ed049a130c1e18e1d090d130e10a8205005510568db893f042a00aa1b1cd01060d04a62b981290aae1564086433199a6122a183c9c9125d078e00c83f703e22a5a04fc07303c6027c2e0847d0f2624fc68086451392352436e41f188fa18f42b786330c5a189c261409f8cae01cc00b85c116aa01cc0f18657002e177423d8aa7042a1a642e0809f0662182c18383630be607c405d822f082a3fcc5518b5d198e094c09d8d791472395442b85ab099a21aa20ac56f0c6a189c460433180e608542e08307046e09141218415066246845518960866318d43138d5f02620cc2553c07303c6) (ReplayFast.packedGroup 6 0x282a084c2cf04aa094c05482a1053e294205bd0ff031902b62e0863d1ad1027e05682110406027a056c3030616046c481409f8212240c182408b8fca32bc15a407d8116169c03e809f1629022e03e80ad162101f6056809f0cae0014045807d069e27ca03ec0ad013e022c32b800503c216cc04f85ab015a246432b8005011622740868bf700fa0a745cf407d8b66027c2d580ad0116195c00280b716da133403e410d8b6616ac05b8b6d153242e45cf83d7025102de2d980730b5628dc1098dd107e239845cf409f8116027c05b80ad03e2041e75b8b10816f022c05b809f8426284c31a8bec8117041c056826b0116041c4ac408b820e027c31f80ad00e6195c08f850b021a152400b816903e22f4c0f182d703de153c04541e380e6279c2d189e8821b041c039811f013e0434285863f0b8225ac056820113d627a432389b8821b027c08f850b020e02b403981f1021a168c4f382d70c9e123446d411f83c616740f18107013e02b40398549023e0bdc2d18dcd10ad0bde6e681ee83e302b43e18b2c83df2c8c54e840f1af1078e0f1809f03de140c0f8820191b618cc60e81f7142507be0f781f103c630740fb8a130ab22c620f8c073020e27820f7c1ef03c7078c2d18107013e01cc32b8169165a279c16b81f115ea193c759848d169a2c6a0f8c47b1c96215a0f1c107013e02b403989e91666235c42e82d7021a17040f18af703e2131c17d80f7206e2c74234843507ae390a0f8c107015a01cc7d989e883c701cc056810703de0432083c5ab0b6602b40838bc682170fc40f84107813e041c607809f020e142c05683d30b8211f40f1871f0216131c49f88a88217142c0f1847d0b5601cc49f802b021623743d783d71f6628d44fc89411439041e083859d016d041e04f80b7020e170428181e30ba1041e05b85ab015a07bc0838427099e223448490b916bd041e04f80b7015a3ecc08341ef8b82295404f41078b8211f42d58073107e28d445b8793127e00ac0838a5513f201fc85c844f07ae10d42ef8a1c816f02b42d885ab1779027e05680730cae02dc0f782010b5a027c26585d7041e167c25282f7054a0b0430385a716722a8459a8a628c0f02b426590db15390bde2e482f68b3f02b46c884ca840307bc05b80ad0cae08042a4859f1606168c00b8b008b3f195c00b80ad00e6195c322859f0b46279c66e8fb28b3f3fc45914201816e07bc05682011606168c2ce8b00840302dc2a482008b3b17145aa45498d3217140568dca840302dc2e281ef015a1fac2d182c50402181a0f7c0ad0b6616ac5e380b7015a195c2ce81ef0a9116762e285ab0b62167c2ce8b551729167e2e285ab0b622d544d3459d8b8a2d5426685ab0b6236d444945498b8a16ac2d88b95058a083c17bc3dd0502023c1b341ef802e13340f742019b3a083c57240b7816e02b4100826b9622169c58a4201816e35e40398a88821b27a46f18b2a816f09ac05685b10b6616ac05b84cd084e133c5ca88e9173e2e3c31e85c108f625ac5a290b910d502de2d580ad00e624cc05680b70b6601cc2d58fb3146d02de2d585b104d619c40568073016e1a6408685070dfe0802164c3df16cd02de2d5826b015a01cc05b8fb3140902de7d98015016d09ae164826b0b3e256426380ad05ee132c2ce82d70bae36ac25286c90a92169c32f8aa08a93197c54e44a590ba169c43042f78cb201cc32b8169002e0bdc52682dd13bd0bde41b81f702d6284c1eb85491972129417b86188b3f09ac2cf459d94b2169c52b44cb80e627a42d389ec84d70b2405680730b6616ac13584cd084e25f44748a65140a2e7c23d8b45217221ac32f845d156d04360568fb30b5601cc08642c9815a01cc32b82c902d2192476e877d124e22ec2ce865f0c1a11742eb8e070996169c591465f85ae3dca2cec6571dba01cc3be82d7105e1fac1b08dab0b4e153c1b78b070b76167430646498592167e7d9859e8baf2c0c2d38b068b3f02b40398e1713d116762e78c58859302b42d58c9104d716ac056807304d624cc2d585b3015a01cc7d98a05146e175c78381f707ae05aa135c5ab0b6201cc100cfb31459043650280b79b6a20fa056c0ad154e0432056c26b016e0434164859d0b3e142c05681f70402083468080730c92236c4ac464993ce1ba449240ad84d602dc08682c90b3a167c03986570b5a0b142e2828104b2023c6808ccb015a197a2cfc50b0b922bf40f1847d0f151676135865700e602dc164850b021a05a42aa85c915fa078c6ed847d03ee22a42638fb30b390b260868a930591167649290c113710b2603980b704d6043408f86490cae16b42e281690ce20694164859f0cbe131c39d859d2332143c476459f80e602dc135810d023e195c0b48fb3098e167c12c895a8b3f142425e84bf07d6154e12c89c885931924135810d00e6195c2d685c5016e05a433881a51686392c2e78c171bd20b2208fc6570b5a17140b48671034a20d44f2811f139a06e4297850f0a2630044f1411f85322d0c4f185cf1b75043613580b700e6195c2a985ad021a167c109811e8b3f167c05b88410219167e135865700e602dc086850b0aa616b42aa8ccb12b2197c2638fab11b6044c24b8c9707ee2152086c0b70da20a74368810d04d6154c32b80b700e616b4751859f0c92197c263873b023240dc2cec3771616))) (q (q (ReplayFast.packedGroup 6 0xa545c0432d88f6074a011c4af0086008c2be4213a0720cb2011c1f70426162c011834d11d61dc21a6ca8b150a30ec54842e7876601620e9c2e7069e2cdc0e9434b8ca61b8a173c34f03a60b9c3298c0b06960b84320857d040608441a6867d1cad0d3624e84a30e0d0b9e257834f03a603d41738d2f0afa07dc0f4834d0aa10cb609b832c85cf0d2c08c82e686970d3c0e9834b1b8e2b64241434b869e074c07a84af0afa084c2af847d06962c5c2d2889f16de42e448d457d869e37140e9456b8232156a2afc47d162e0f845ac455b869e40640e941e985ee07a22a8cb6b1132372448a42e7892a0b9a1b7c36f1185008e5768ae100462b9a130c7b704c1139623d84dc895f1114253c0732045128e2af84f6891b17642fd447d980e2dac6018eb317c1115e05d825e888b0d3c0e9443796762be421a8b1e8047008c575441195d21232207c22d049d0ffe25f83e78c52251a1eac30711cd0b2626c8c1a83f30bdc0fc85ab05910ece46f802a84cb24143a141d98266056a0e9c1d903a609921bdcf7f1eee1094701434ba29a457c606431798ee2e72189c57d0af63c72185c66f232d0c1625884a709550b9605a85f084cb076485089950695098e2ad83d484170a5c16941e583ca0dec3e98a4283f316ac2d88b9483b307e4131909b0c6a3774131909b0c56076433582630416450484d859f06090766131820b187e0994185840f138a0c1c0ec914101ee0b9441043018ba62e92172cb8107c60c4a132c26321360b9431586310c6e082c32082651bc20c5c05a80be85ef0bdc1808b9a84c70c2c207802904c50d363df8bcc86970b9413143379b4615aa195c4a306e60ddc4de4313904612ba185c21121d10c160a782e5052709541498250860727145fd430187be0f8c5b542f787c20f8c5a542e789fa206427b412d89e604b427c42c78cde294a059c0bb01660b4a14ac8230959085e4e2802a83d707ac10b42218b163e8a0f5c1eb023e168466f41eb823e16845d9408b8d36022a0ecc89917c22a145c48a3282c303746588486822312dc24140fd8d5e1ee475082c680af009c1ff404381fa19141a580fd00ae010c3ee82451029010e02b804302220d2c07e8057066e0c2c182824505ce073c1d88f3f02bd03f602b80fd0d2e058207ec0fd00ae010c34e81608087010c26e40fd80ae044407e4161839e044414a40578086015a06cc50908d9035606a857d0afe3d8a06acf110af63c6a02bc057069a03540f5834d0d36091459783b90766159c32e40d5869a015c763805702c20d3434d8301204a384421d8551059e076410181c90296094c3658ccd171a036417b832b01aa338c23e807d0d5e2c5a06cc34d059e0c0484d8ebf0e7a03620b0c34d0d360c143158221052a07240ed84dd02c10a561a68313076907ae18581471aed058680c8160825b115c220405789ca04b41a68645052a0f9c597824506060c2c17380f7029e3d9402b89d90bba2cec32781ea852b1394322834d025a192426e84371fd20c2c0a38445121a19ec1da83b9052a08fc02b84111eca304459d85a9181911161a6812d09ca192432284dd088910de09684e50c8a10dc5e6464f97460f7c5b84645869a2114898814f210d139609684e50c330c1c5e644e5869604b434b91312286467c605862b0606080c17b82a5162618645e5444593b23d920b0c9b302c107ae2588ba281ab0d2c7b24057869a10dc1858cc103d6051c06a814f00fa195c15e8f65171a1a744d08057072110de1a6807d0cae09145978c4c825b0c1c0964057835e015c77144118bde2f72194c6551181035605a80b301aa0e442224313860a0ca40ad42f784a610dc1d942c78f72471a10bc8ad177104b632782f7162e076c4d0834d165e0a542f782f70d3a085c163887f0ba6191469a811509ca3a0c5ac8e67025a01fc47e42c7970236145e142b9800a3db210bc2f7179d04b61a6903b0b92085c09682c70cd20c4c78f81eb05710bde1a68b2f0d3a2b6426d8411048a0bda327c34d0c9e2f3c26e8b8d0662174c7b3464f869a211434b834d0c9e18ac182814b17f20ee2327c697069a199a324cb7d1b9e2eda323c3df21711916185904513a918662ff85af0b522ffa306c3e30c0f36dc2b245d194ce29f448b412d825a085c81d8303022a174214ec4d70539178626e8f1486130dec6d9412d842e172c184812d0c6a3bc2096c217061204b431a8b268baf0aec6f880bc8ba30fb448145b3900e05ec3b143dd8f6a0f7210dc2130b9215c431a821a85270a4c11a421b8436242a2d6c3f11ba1169e1788eee8b470ce445f459f8c46291a2a7c677031115262ab89ae8a3301dc614432986522922267c19d0a3113361ef844c864b006c19244cb8d3239c2021c34b0bc2010a252c5c503490f561ea86290b350ade1408265856e0992246cd8f0b3103661a78a9701b111f63208323129e31fa234ca030499103e1a78903081d0c1e03e9022830b0c1c2868184838b02cc0e24185839e061404d8acd03b1103e5fd802509c10f4e13d90b283f30b8c67f81f885ef0d3c0ed89a10e8606ac5a442b587ae37ca14ec5c70d6909ae07b85de84030b0442c41f182ca03ac0b141ef8c52114468041e399be2eca0f0c49d09ed05be047816e810f021c0b7416989ee13d431b8a0682530b0c27a411f9756144c5da410d944e) (ReplayFast.packedGroup 6 0x41d41dd47359262030465f472982723c5238fc71d0e0f3f8c1dd4295826a3aaa081c295029e37540818f0f0dcb177403846d1a16e434c78c4295852a1b445c68f148da3157c36846e3885201c2367c4490909040e0818f110d9e1abe3578f148da31e0c24546cf829e37540818f110bc33c6420ac42500e1040e027829519ea33dc6188103082a3f2c2aa80ed0ca22e342f044158046342a081c103052a013c61883c307f6171c20a84188d9713dc28e44d38e52134a14ac2950abe1212364c269033d0eee2c68ece852b112414a814b07763b7a35ac41b00e10a5614a8fe11e2a3c44357c0710d57108478c43bb8942053c25c8dd51e1e1774063803500d21acc3558bf507d23c441dd8fe08d4705e465b8ace8cef064c32fc1431d5519766ea8f110cb3109478c45dd88563c622c0c42d1e31157e06b80dd04a5130e6448c870d0902ae2a680aa81bf0cfc06f438d8c7a0e32257c2250b2d127e2a484c30bb908862e4863d0abe1a1427f84af1bba189c006859d060e1d7c10785ad152608821f6c3730b0108864c08b8d09ba1474110400d801a02542868779093d00361f685570019193e12c80908c9310d474f4645953e2e1485443239b4a06cc1914631948a1a122fdcdb90b7517c642180fb1411175e0af81138096118c70d89070206044c1fc8d5f1bb9139e1df844b062a2554041420d841a26b21e7c405079e08fc12280d51dfe3c645688f6c879f37dc2bd8df4865f0c1c51e42ed89be147209fc4e3099d04265b78fa716e5041e1a888aa811b042442281550f0101c65898107065e01c43ad8a9480e30cbc1e782ed161e01c409f85cf09ce293c1b985d713c20d1c55a834b098e0cec57d808d15e21a34307912489cf139c4f085d793f604fa273c2ed027e351c372832f879e0bb458a8b0f22ce2c5a176c2ed027e173c3ad8a9514c633c2038c3cf161e2344011895903fa0cbc468802312b20f3c58781fd0caa08cc0388a95094e2c5c6e38347162a0aac8608a4f1c161e32038c3cf161e0cfc3ad8071108e2c5a1e7c02312b2139c32a85550c7a04fc23582330c5e01744c986dd079e3a5417481f72182293a273c9e10bae15542b88307162e194427345d780461a8a197cc1d13c104fe09f82ed860e2c5a09fcb130eb62a542de8b150ba604fc0fb82ed0d5a2782176c651156a0d1c11982510b2e050c5a3413f8eb62a54328802312b230744f08e57156a0d1c119867d0d2a3c042cb8bdd065e0bb4586813f06da24ea2dec651111d0cf61ad833c84330864103802a8b73016c03c846f0e35027e028809e8b570c1c4c045a38b46141c34c90d50ce21bfc2cf81d112c1168e00a90d48b3f079c011821c8b03174c74f869109c6299a2bec355214915ae0fb85688abf18b46ee455183fa15422adc389015d12be31e84ae8aa3008c49c44e189b21e74314866a898327d41b540578032015a257c5c71f7511a686a8468809b013412a44a3897a0fbc4e4449f95fa00ac10c85dc893b18cc6e08d00811b194c2e58e57046619f4176808c8933140c26b83631a020fbc25e447d812e006402485dc813b426404e8b6104a90fd62e0893f07ea152401544459d1a1112235c6550fea08cc36e44458a92272463942bd8aaa152431740df9d6a037c15e85ee81bf08cc2aa86550c7a3ad402e8851132635b426183c30ade351c06f43d38b5217e21dac6530cce19ec8a791b70ce6155431d8233232621441e184c28767087461b85bc871b143433a435191de03ec41340aba2be02ac2dc434d8cf60ee2110c5e904410b9663883fd098108364da85a1136101c616780230caa160411982e31d7e0bb4038834c827f195431a8379027e2582046c2e5041a0de42cd834f011a122a1a7c70118b611b2172c24d04a201c40e08a5a82c70b94105412f825e072c0b1434d843a0de4014862e86830964015402d805a036219ec4d9136d0cee26c8ab4809b013410e40bb817617ca19cd1151319092e574824a865b37d40cf8e648653415c1da421785820d5410b43238d9e245a18bcf750b0a3c82181c3f91eb10b9e2a588b885c70b3c6c3426586aa076c26b85d504ca0b8606b8486858f0d6c1644295892e1262131c66f12cd098631d8c4e8457267c24f410f821e28fa114caa302b9085e0e783b884273b146ec8af2842317547628524840718f42b8862d0d0907ae1a08ea683a735f428588a91a0200ac25c8970833f1cd463641258d320b1a08dca750f5a285a08cc04907a504562e285d6820b23f403f8b5881d72fcc44c81b915c1010e06e84848047190401180430ce20b8c22283390caa08cc3bb90191b8a03ac101846b09c20cec1e7826281eb16bc30640438046010c1a7844505c21954119877706520494176812f071a0de41518596813f012c15b402380460d4460581d301ea11143d48dc70ca6457419e80f7023607dc101834b013e19ac2f484c7022a041418b84ad091e1dac554819e820b14747b681eb1ed503d601183511816074c320844501ea0b843298211023204940828e570cd619cc0a783230b460b9a108c02304521112011c023088a03d476d8dc4822b143424e843d09ed008e2b58023088a0ce425781d30ab603dc08a8203042211ec5c68303052904562ad80f70ad6008c22280f5067212bc0e9832d171a041408a8295042e08ac1098260852b)) (q (ReplayFast.packedGroup 6 0x342438886f107d211242258e5d008212ec0b8813721ca3c2a0a3c0550852031c81781468307038c76741279e2a3c3c78c842700e1040e78b81af0abe345a034c0691e2e040c788812703063c3a093cf170a6a157c242806902063c442318e5d024e050c25c41278cb23752034cf1700763a142af81270332375401880c700d21acc35f8535090a112423183bc8333157c09381430a6a121423181a0824f028478981031e220f04237819b081614d409380c701963c2c0e083ce824f028478981031e2211bc1e08f0f0a6a066437986df0d6600ec742803f00b601e42af80691baa19dc873828302863aac070812712263c3476783752169068625c8e5c8337028478981031e220f0423787190a6a066639280a11e26157c242844905da10e209ac27504bd040e01d855f0a6a12142458fe1082e147427f880108ee1372050c701033639740cc8edf00763a140bc81031e1e00fc050813508920f346ea91470e69066e22c819a833b015475581431ba9066e0cc8edf01421c0409a41998142066472e845908e5066608180a102aa06643809146833300ec05081031d0a3b3c0bb81551baa3c3c01f87350892133a0c1c41d1e3105b613f86e70e42324a081c0a10e02139a050c03b03363974081804103060284787845b0a0902860cc817103060f2c76780a11e2e067401d8e8501c6066c72e8f15188e1b4c209816d09be116421f41998336397408180410abe0ac20c1c19b1cba040c020855f0562028478b8f151e22040c01d8e851d9e038c0b880e90811040e0508f171d9e066c72e8f150862157c67a8cf71baa160406480c71e163b7c22c87011e22108c0cc81710306040c6588488833300ec7428e1b060e3c3c25484d3172d02860cd8e5d08b2202c6ec8f0f00763a1476780e30336397478a855f013205c462386d30826068476f844309be05b405081990daa08220d0c03b1d0a3c5476780e3188e1b5c0d081ad04b90826755813b1ba9066e767819b1dbe082478b803b1d0a05e478a825d035a068436b829483431bd41dd419b9e2a00ec74281a11baa03043808f11084624c47678177063e066c1458f0e83431c0401d84091e223c5409d8eab08363c64788803b1d0a06cc2af81a11e2e06a41ae87450fb203521aec4a90e3a1c3c29784d0834306847f28b96841310c42c6803b1d0a3c54061819702f214a40df835d0dea3c3c8498b97041116366ea80c10b033c4c78a8dd50b0211543718f0e8b033c5401d8e851baa00c418786b10e2e33e47878b971b363c422b3c4250a73316c788408184d20a242fb80808a0b0f146c68fec89cf115409a84731dbd066e01d8e8502ee038c3588413033605b2267c03b1d0a3b3c0bb8dd501c61c048a389310d62104c0cd816d09be110a0cdc55f0336354c78644b988ea3aaa23bc693226911d60c9803b1d0a030c2af8acf0d461b7c29386bf0d9e147a1e6c3cd0d8241d4767858d0cbd10365678eaa832300ec5fe8e84826b3c440d9803b1d0a3b3c0718173032204d46ea8031018e103437a86f3216e418c034816d0516451a206c1b31e2204d46ea80c700763a14767819102e6157c0df8527090904d6767803b0abe2da42428f170a7a04d472e8041030e026214ac03b1d0a05cc0718f15052a311c6ea840986ba3c3a1e6c03b1d0a112422c83bd8a3e39721ddc55f0776350c78543bb80763a1407181910dda05b426f855f017a0eec78d83bd1fd63c421dec19100ee016c23b800e87770a5c1518f0b026e3c321aec3c5008a368214ac03b1d0a031c18f8f0f18b63f1c78884df0846271a145c4df1f8d09760d9803b1b1108263808f10826f032c630413580763a1401b807508ea016c29380e3033a05dc0818f150a863b7c06187051916312c37982670506418c0b6858309be0d7412e843e820700ec74280e308ea133c26f8fc71e1e03a65cb8209188d011e2af8c991e2e00ec74285671dbe032c0cb8ecf02e6138c0df8cab123900ee09b8f111fc204dc7888135008e00ec08183cd211603a20c0cf1502eb109c78c4147806a0e2a09bc0471e2a04d435a8f0e826b01c462d8f11008e044e3558f1481d3008c56b40839c363972023c103008e020c0748f0f009e12e41e18c3114de14142e3834e81d3040c0a78dd50106397401780c10a8614d476f8f1701d23c4c767817509cd03a638080468107040c2af803b051640b42e58cf519ee12da023cf11029e17846ea403b81063c3c01d8e5d03023b7c7678191020605c429380471baa031c1de404780763974767804702e2040c2af8cf519ee04dc75580e9013607fc24340e981d2149c67a8cf708b2119c7898fd11e2e138c23884ce810700ec0898e5c80773b3c01d8edf0106375408185270e0a1bd485b9075126204d42c08f14826b040c29a8f1702723aac074827e807700ec787817102063b3c14a81990a723c5c2c686df20c634ec26f84e31f8e3c4a041c103010605c42938137028e3aac76f833507761bd201dc1030076020e06180828077040c01d8f1508123aac0a781710a4e37542a18edf026a0cd2204c03b0e510ef60df81358da21bd201dc03b1d560ef476781030a4e10a449886b70dee1c1409a8ede877b04dc6ea408383a23b7a01dc03b02e21c1c38e86c3077a020c78884490896366c78943bd877a106c20684090af211dc2198f1a8777) (q (ReplayFast.packedGroup 6 0x18f4240853d018d026604c80730d32007402485470032006c2818507014211ec05d816b14de05740b283450266167422b40bb842a0262057c9a30ae102662e080af0ade11ec34c80730092151c2818f1f01320d9a057c0730d3201242a3850708f6140c2e083670142189c2ab85590aaa15b4801841901fa02bc0118345060e27bc584882910c502be0f8802a814301cc23d80490b8218f434c80a10ae205ac31686350c4e011462180ab8a061be2050c5c10d3224fc04cc20f102101ce29a85c10d32149404c80171836410c381824300e5026623d84430a4a02642e0869908f618f40d780bb015e182c2998160813311ec2e0893f0a6a008c221804906be1fd429281af035a02bc04c81a51546057a04cc2150046091c24c822880e702ec30540618be224e2024c5c108f6388c2e0863d0d323f4c0248011074e182a02cc5570ae9012631e85c1024a1a6423d853f0c6100b60398059005a006c1748e5e805b02640398699002a02fc27f85c300b200b42368609213201240f6824e805b026434c805900e602ac0168023002a0fd434c86930d36006c72f82d508620c1c06a8d0d0141016601180bf00e6026434c801500c2016206acae1146603ac8a4402d804602fc2ef811701321a6405f8073002a170c030802c817f026434c80bf07d60fcc6be802300c6300205fc4ff19f201cc05583f501aa167c19280bf045503560f6801b00a201143e740bf89fe02640b486990a4502ae01289f6815303545e2406181321a64161843d00c23562051c55114650286450898d1b562e8a04cc073013213fc2e1843d0142204412d81f3140e11fa050c66f073a04b204cc5c309fe19bc34286211a0901ce04c82c500e610f42e18ab301070284140407380e60bc4503808280e701cc04c40a181260d0204cc4ff02d2020e12b847e80e7008c161406d8ba602aa034c0231255011e014801d04390106452820c807f0d5c3ad808c807702a4150838680630e5c19c400980123b7c01d8031008d00ee0348f0f007e17746ea403180763a1401f8dd5006201b40508f13008201a478783bf0d621c8c18a8ece808301047f0801d00d23c3c0508f130abe33d467b84490896026472e406998b6010201fc0091dbe05540208c5b00d200ec7428f151e1e12a40508f13077e00fc2af8f19175a109c0398e5d08960fa4389816719523b3a039c4bb194e01f4584406980763a1478a8f0f0952028478983bf007e002476f855f02e204ec0e88eab090a038422480ff0db61c5478c842707d101060048edf008204ec7888dd50cb200ec742803101423c4c3708f108083010475580a11e263c4438f8b8b00123b7c0aa811280833aac78880a11e2600ec7428dd5006219740208b8a808f3c5c0d48e7c80831c743908fe30d7609bc4cd400980e6011c0208f0f00120284789803b1d0a01a472e80c30896147c36086bd20ea007c567819c80d301cc02380410012065c0508f1300763a140348f11010616e40719075014501a603484a1017e01ca071c0470012065c0508f13010616e48498b8a817f157c67a8cf71fc2007405f809908ca031a04cc0bf090a121c4418098817f119c05f9058818f12dc342848b0d261372034c03b1d0a0104787803f001202847898ecf01c605cc271806901fd029e22580528147451c0a1840c810701cc0208f0f01423c4c004847100763a140638dd502863aac78c80e1083a05b2039c041024d01a673a891c808f010478780470dca3752023c03b1d0a060c0238eab00d23c2c14180411e1e002401d8e8500e63c6c1478f0d03561ce4788808301d2050c78a408380763a140b8817913563972039c0a11e260024238803b1d0a07042938ecf02e604fa034c55f050e0a247868c8f1e35011e053828301423c4c0208f0f077e00ec742803f0012065c03c80e1159e31a40348dd508ea39740398f0b008e093413b85a3213101ce0ef8134808f0284789855f050e0a247868f1b008e149c24540699fc61adc0c8404180e63aac01d8e85159e41d437a80690082028c19a85270abe11d472e84630909010600480731d5600ec74280e101423c4c2388197036601e467a8cf720a6150406180c71e1639746ea804108c6241c2eb827d058a0442039c07100e637542b38f1880e714e40a186ae80d300ec742817102f2020a004cf1700d20284789800908de3c440818f1500763a1462d8f0f095204dc0d684171fc226dc01391831e322c240398132826f00ec0d9815e82073c5462d81751e1d00260048f1b00d23c5c0d9803b0abe1f640d6815e8013040c786819501423c4c03c803b1d0a173c14780091e1e051c72e8037018605e40cc818118b63c4402d83c10e5a34241e786f1026e3c2a0c0c055030106660048f0f00d23c5462d86ab1e210606817838a828f00247878f170abe33d467b890708c602fc7e884848013040c786828f032a01a478a80a11e2601e401d8e8507ae12a40a38dd5033200240cd8e5d0302068422484bb192e1eaa0d0c0a11e260efc01d8e85007e0fa4389816701fe05cc767418180d206020cdc44b1c1106660348f1502ea0284789807900d23c540818f0d032a0a3c0a38dd500763a1425483d71e2e066406180cb1cba3c2c020827d1e3209144df8efb0aee131476a419981423c4c03c8195051e051c6ea83bf00763a14254803f0e36) (ReplayFast.packedGroup 6 0xd5c34b90a503662ed4113887b214508a689d8226844b0f8c1ef8bbd16a6171c1128227860e2f22112c4ff027e0b74538421d86260c5a08cc5c10c4e3a7202cc3ef00b1034608c80d121fe15da109c4970bd508465d0821882c308dc30280a880eb01d40b0412580ea0492106c07521f1082603a872a83e701d48d241c980ea15020dfc0750d4906a603a8226820301d44eb40ff8aba3ab207cc49d094612fa072c6270cd5030e89a867b236d00de264860c801f039407f800f032e05e40618bfd0d6e1bdc0df85270d661afc28f844917060d4c01b80670b0e0a9c20381a90a4e03e2072cbfd0d661afc0cb817901861adc37b81bf0a3e0d4c01b806700e203fc007852708922e0c82486b120da01542388acf099a040407280f900aa05e41a98197006e019c5fe86b10d66412435f851f01861adc37b81bf00e211c4266810101ca03fc0078527089206a60218f3a81f3010c7a181451d61039603a80c302f200dc13482a701ca0be400f80f905b611341ed86a081ff01d40cb817901862ff435b86f7037e0d4c01b806703520a9c28a90f881cb03fc08080e505f106a60cb817906a600dc033839304ce06a403880071e7210942158f3518b63cca0d4c03702f2065c033835307320e4c13380070392065c0bc8bfd0d6e1bdc5c186b120da00dc03381b3159e06a20e4c075032e05e40618bfd0d6e1bdc0df86b1082600dc0338583123a0dc428890f883533a940a2897a801f01d40cb817917fa00dc03390b700aa11e40078587051e0e620c5c4ff0ce905f645185d3114105ee07b884a825325cc419807f115501e64c08f29179101de585851d1f423e7403e843680eb0c1c106807900ee01d4094817b0ecd01d603a8d3d0252008c0c5817d0352261a0bec7ed06b604a403c8211100e05f41638783202e26a45bb84c70c4e32f41d2880282fb201c6e3879082531ae43f64079831601e43a681290e9e01dc3a387ed1b8e05f203cc18b00461d24094874f00ee1d1c0e48c1d05561d8c03c81f703fa1d745098da90ec107260c5807704121d1a0bed0330ec501de0e487df0fda1a540be807700f21f9c7e487c903e61f8c02486c50ff6135427687d483e701dc03c8d190f921fdc3f184ed0ca2315c3e841c982fa062c03b8079039213ac3ab41c982f605f4094807700f213ac3d1417d8fda062c3e281c9041a07cc109877b100a13ec0be8a768427347c0bd875083e708343f6818b0f8a084c3b0881b0f3e13ec0f9421384221fb4109818b0f8a01dc03c8075043a1e7c2e284fb09fa1d645bb8d391a1a1f244c388031bbe1f8a10ec7c500f2201c27d8d0d0cd2204a109c6930d2a201a108c18b02f61d52106c1290f4107263f687c5025201e427f896d03921e947e487a683931fb427f818b0f8a172c53b896d03921dec3b081f382f620120e4c5b30317062c40e818b0422062c0f9818b03921db40c58079103a343440b800d1a3e1f1a0e4c18b00ee0724106418b82521ae40c580150f2a087403b83648317084c112850d1936062c03b80750292391a112c22504261462112c44304261404112818904ae0732112c2130cde14043cf850100ee01d41128a7f1c9e392434486870456174c11487a684571e5c46c87a484530dcc3cc421d8f420dcc3ca42138f8a025403b807904261a4c2e28737147608ac10e87bd09d61eea10ec229043908ae3e286930e6e1714047809504ee0d9a114c07700f208a43f984ed16ed08a603c807520f61f043e6421d80ee08744014213812a347c109421d8fa213a43fb421380f21e3a094c1292276207409482119a32205c024877b103d082603a826c825304a43f687db2146136403b807909da1f2a094c12900461a5c31d820902fa0c2c3aa42098d2e1da46e98775150e1f2a0bec0230ed104a6011878904122074011817d0eca140400a8257019e1dec40f8bd30252188c50380bc82fb05f40f9c0230f1105f603b807504221db469c87d702fa07cc1354211950e1f5c03c8299103e3f2440e420d9a4a1e6a104c7f90f3507ce1eb807900ea416c40b8e4307e21f1a0f8c51d023e3da20efc5c112d507261338014837707b423441ab8efe17fa0d4c17b0e910696338855a834338544c3419d90ca2ab40dc8b648337079c14041998d361cda0c8cf351e920e54774418398f631f43424181892a14920bac1bb06d502d605a848a82e7008c4c5416d8b4a01c20b3c5d50a4a0844541821282cb4304536400f832e11e4007416186ee436c1cd82ad0249051e2aa8dda827f19c41d4413b860e26d209bc561066d04d62e0893f041e29ec70d82b6824f32e41eb8e9905fd049616b8a63233230747fa8479032e469208bcafd1b1e0c9a089c1c91b250446160820f17d504161a383b48207174c4c640e983fa09c2071c4191f96155c8d040d59426189c44740c78ca21a4c33385c10fea1bbc1e186cc817f0dcc57640bb917a0dbc46640a3820a21fa050cc45013b358420f8d5481330e7c6d84073814622f2024c63d0b820494024403b9cae00ea024c0990092189404e40498132170405d856f0ae2012411c86dd08f6135c05783fb0786415426d80a100e6027435486d90e661b1c03e857f17cd02762e0863d096d012604c847b0b82135c05d856f1fe6008c2b884db002e1cfc107809d00920c1c4ea887e8177026426b862d0b82))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c47e410d9a4e118c62f40e5816601c431e863f00ca0fe422480e508c6067c63740e58c7a18fc1fc8449016601c42128463033e3192032c065013b03f404e40b380e218f430f861b0c7e190413380b3008e09145f882371d5a106405040b384ce0394071810d1fc2316c20b801d012e304c61980710c7618fc6228427187a13744bf80b306aa30aa04bc10d1fc2007420b8c5b01ba01c431d863f021e045c08a84dd0a6a150c08f842b18de35d404b8cda823f18fc31d8071022e045426e85430a6a03746318ccf1aa2025e04b897f032e05c437580b2822f10b472941159a9e04462158d70821f00d40198ce6821b038c03880e7120e028605080fd81fa0f6461a40fd883a109461940e798de31942128c1281c708fc12480e70c36187c2cd863d0c76038c69840e7847e187c30d841715c6165a072c26701ce03f4038863d0c3e186c31d863f021a03946a5842b084e30d46ad823f09ba166c002847b03f1043614889011fc103f6073807b0d0218f431d863f0cfe35841a783f901aa3552073c07101ce109420f80e51aa9039e07380f9988a03be1248d3081cf01c4210841d080a01ec340863d0c3e186c31d863f0c8203946198ce71a9e08fc26e814f0a86166c67d8c81031a333c2bf8179212d0396148863f064a097a071c00500fa2f243028cfc81ab0c1c0f440d19522174c54740b38166187c30d80dd055e251416940c7984630d42c28c48810b192c2a5808514c6446c1bb89790736436c07385e50bc60722057c6b90029026e3ff807480f306e429740439b86289a003c0070092148c00381af018e1a4c024863d008615244cc818b0a39010e34980490b82121402189a4807708742db40078d2600ec06a82430cce18a42e080790d26031c20b800700760d6c3af8627142609147af8dc70b82031c49f835b052600ec02480c7023e105c0b040078b8224fc01d82bf1b8e031c11a8693015e026c436803b0b821a4c12186670c5201e401d82cf1b8e170434980af0136090c07786670c4a18a4122893f057e031c11a82d101ca195c024863d0ac217d406880e3000e052c0f28d8303ba169c1fa40ef834e14b2071c63d177e11f2068c03b048a170449f82bf1b8e031c11a82cf01ca195c02485610bea0344071838903ca001a071c03b01ca170434980af01360b3c024863d03be2cf2057d04304863f5a04dc4d900760b3c6e3809b07120afc0de80230d260d6c3af86270c86284c8d081f7048a056c057802d004601246e3836d01c630740868a0c81c71ec434740af81ca25dc551409b86b6026a003c405000d026e16480e307ea17040248023127e00ec1678dc7080a1a4c3338627015e468450982450592038c4cf8629057e031c11a82d101ca195c2b085f50136043c07e815b02460d0c003c0ef000e0dec10e811f01f103be58580ee821f00ec34986670c4e03940248023059e371c8d08a13048a0b2407181e512ee2a8c0ad80fd937604ca07ccdff084a3dea071c6930cce189c8d08ff300760afc23f812b036100ee34980490076035c242875f0c4a189c8d0845f0dfd00ee01d8c5b0fea038a01dc5c10d263a6c1ad869304a600ec12a40ef9cd237fc2da8f7a813f155c57e85c9043200ac04f857681cb045c0118076815b01dc09a4079825a336427c407780f201dc2e48a0714f60b1410782570502045470d40798c6a377203bcddd0b3a01dc2ab816f1ab101de31a85550c4e18cc16186710092172431e84330d4e039433e869309e203bc15d80790706048423f80d301ae0a042b680ad01fa01dc25e8b8c81df10cc1c28079860e1bf403c40e58aaa10cc2e48eb8815b081c26e849d0426154c108408b844e01660888bbd015a083c0928b53015a04445de85c900b22dec57e80e510f2022c2bb8ddb07ae18b431380ef0cce19ac5da867d098e14c43c3844d03662eac218810f03c1039602c8b7b0046262c0568111177a172415a85768117022c561802313160d240658a1080b302b40888bbd02e60fdc07280f910f2142c2e4805915fa080c33188a881f304445de808b158602b457e8ddb1fee2ed40dc85370a5e131c08f84fd01f105ce0888bbd164a02b2072c111177a02b426c80e51bb504960b98111177a02b40068879024a2dec07d8cbb024a2dec0d58bb5038b132403841ab83561a5411341ab82222ef411080ac824b04445de85ad02222ef410780ac8223044409284a717910496088812516f6371c5e38ad9176a03d603884c901e9049619d81108197298c8cc847906ee0b5c1cc839b183a3fd4065819703e504460458ac314220ddc011898b07320e6c0658124815b05cc0888bc711ee02b45de8cc5023316bc0384111815a2ef41138023131623dc0fe8dc7183a2842056c22701162b0c47b8023131602b45e3807521ae28441b68373231629c2056c02313160d6c6e3901702322842045c22721461a5c26380231316467c508808b177a0d6473984db00e244c45bd8bb50c52189431581110a6214ac0d9811f015a21e41128cbc815b0e340e2806b0651022e05688790116089c34b8359039e01c41dc85af059e2f1a056c0ad16f6008c4c580fb044e428c263828d00e102b67398226811708a45da822706ae428c263869704562ef4899862503562f1c167808b015908ae011898b0456331447b41ab835614c2115c229044e) (ReplayFast.packedGroup 6 0x1440a686810002061c84c4001801601440a6815900ca01f40008033111633aa019c00b00a205340378681031a0194019807d0c7619040fe8c531065000603d8c7518f209a4000407d8c7623f2037c06f00a10196028800b02a60192037c15300150196199806480cf0534642406580ca383c6bc406580a2002c340867902b2151a029c63d0c7e3912028cd3100a218ec038863f00a634a421080c480a7014431d80710c7e008469384270189014631e867f0d02002c06b8051090e112403885270c3e186c33c863b1a6200140328d27021a01147068d290b3610841508d2d017a053c037818f0306014c66440658c76014431e8d31000a002c06b848700e201ec340867f0c8210746948591049a3f841a78277008d014631e863b0c7e11ec0388d3107f2349c03e82f6806b01ec709400b806a025c033800b08f6014201ac065006a019a04bce0f00c9019e03284c700e2019c61980a71889019e032800b0c7a18ec31f83f908f62e32032c065018e30f2032c06700ca031c62d8d4e80cb01c4005806508f61d04088406580ca019c04b86810c421c0429a86ca80cf019c028c0710c7a18fc1fc80511b31019e033809d00e1031e31f805180ca18ec0284067889201ec31e863f0c82019c68a846318ca067c13382690b1e33a2033c00b08f618fc03884250e5e35c2032c00b0c7a18ec31f806500e2019c0638d9907f211ec5c68d5b084a098204bc63d0c7e0fe404b8070818f019c038806518b6025e08b811480cf18fc31e80670c76002c27283f880cf019c06380650016025c3a0863f0c7a18ec038847b060e0bda04bc157199e025c65a87011a9a138c55c81511901031e0328d7500f63474038863d0c7e10942158d5d1aa23bac1e183f918d62fc422480c681930c1c5c040c78d9233b2033c065001618ec31f8067171a002c03280670c7618fc062c4dd1a59019e31e863f08f60fe40388d27085634c2032c6810cf218ec31f8067187a222c60a8b8d00ca151a050c3071775019e31d863f09ba019c31f800b0c76137423d863d07f230cc0f48071098e101403e842e80cf002c31e863f08f601c41fc80fd188901960a48c2a804318fc31e83f90d0219fc01040338c7a18ec31f8e1917350086775834e80170084019800b00f601c41278067014e02842318064814f109c2158c3c814330cc2168d4e80cf002c03d824f090e034c032c67f00f60192010c033001601ec0388255049e008407e807b0cfe054402d848701a6019614081ec80b718ec0378071098e187c30d86230c7e188402d80d31cee122c29a807d04c605fc70281ed215212b407184aa80b71a0433f834e804318f431f83f908c61124019806f001601ec31d8255049e0014118807102a2316c07384dd0a4e00840c7805b00a6307c2128cd080b7320c2128c148067002c0198c4519de35c401a80a0806700cc02d8c4500de002c03d8d2119de336c12a8d7b028a0a2423c8101194100ce0198c45001601ec190807100f618f431f8d2119de093c384806507f2118c22486c918dd016e31d863f1aea014629a84dc8067311402d8051001601ec12a815700f634846a28033098e1a0433c863b0c7e19fc32083b719b606541ca815100ce130c0b88661157501be31d863f0a86137202dc00b19dd0146028800b00e201bc6b8807100f618f431f80a1184e30bc61a828700b6106c61983f908aa118c2248c39182611bc01c80c504d22f8c0ca81a3183e1c9c62040a180e201ec31e863f0852108c6a58d1507f2118c22486c918c901be6108ce9084633aa02ac301174501466228d71006b01c462d81168017002c0288e0d00de08e431d861b0c3e166c1838bc90bd2007e67e8d64801701c4050806f00e2007c0058c45022e045430f861b047200d42cb8416806b00d40a28ca100f634846838285019201541a2815706aa31741878cdb1a8a1ac40c98c25035235d423887011ad5002e00f806f00e201ec31e863b0856001421380c7047215e461e8c23028a30641a28aab02ae0d5460a8c1f0016064c61782a3014e30241c740e387c63862053c63d0c82149c7f08701008e30e405382771825007e0378c331aaa031c1aa801e818f18f430f861b0c76001411c8596803f01c408b8d4f0472051464a807b1a2633ec1428071022e353c02a80c9068a2aac0ab8c5d1902333c69b8bfd184a1ac46a88701003e3532037c0c71856349c02880e31a623834694806f0af215ec69980e5854217b2037cd2700a23834694842500f6343c31e863f01ca10041e28d2b19aa1c8435d806e81cb01ec68780c91a4e11540868e7b1a55038e03d8252818f30ac69880b3885601c204bc06500e101ee340863d0cfe190404b829700f602cc7f080e30e721814661834f018e094413d8046818f02cc04b86810cfe181414b873919860d3c06e835504ea082a059c07b018e025c31e861f0c3618ec2cd8605000901ee03d80b2818f01ec07c409780f6025c059c23f047a30aa04bc097082e025c05980710c7a18ec063800519fa0b145e485b11221031e07780c700f601f462240c7812e01ec31d8bc9082e031a04bc61f0c36165c4a6867f00f61a0431e863b0c7e08fc622807d22ee0d3c1fc81e9186501ee072867f0d02047c1a7827501ca19fc340811f069e3f8403d863d0c82011c04b411f99e602cc31d82c5021f)) (q (ReplayFast.packedGroup 6 0xc1c5a541dd860e27f20e9c30711c107261838972836f0c1c5ac41b5860e2ab20d9c30716e506c61838b64835f0c1c43241ad860e22420d5c307114506a6183882683470c1c4a94199860e250a0cac3071271064e1838982831f0c1c4ed418b860e28220c2c30711dd060e183892082ff0c1c487417d860e23320bdc307145505e61838a5c82e70c1c4614171860e2a420b3c3071395058e1838a6882c30c1c45e415f860e214a0abc3071091055618388aa82a70c1c4194151860e21fa09bc3071085049e1838870806b1934346836d006902de12b80bc80ab0c1c01182cf02060b0409380b7178607f402a807107c604da093c3071242174c48f40b7860e0b3c02a80b70b1615540118127020502de18382cf0b16008c08182c1059a03dc07d817d039e02dc10a8184816f46dc74a86830b8e02da081c1030275053e582800a829b125400541498ce20ba4042412f825e059a095c33f0255051607b85df00150506088819880d71254035406587d6019209ac5090f5d04b6278800a82570df441c412598a2002a091c3df00e104463398216820b170c34d808c815f1a740eb857c80cb0fcc0e940379eae3d4c2718ed2800b045401b8ac7000a187455f4005822a00dc5638dc713a219340118949015e019456089a9118e0c9c2e780050d1600b44b740af958a01945608aa500a604448af403780e202bc55f8065158216bc08a8037155e0cf42fc808a815f1ae408a4065822a008c4a48065109a048c549810513a20b5c89480af1485048e08a8007158e2b142e988690115019608a8007158e008c4a480650243047c0454065822a04144e88d9100c9047e1e98070822f05ec48b4115860e2b22088c0710b6216bc2d28ac9158e16f4045400180021eca086c00111bd040600084ca81fb00042b940f9800207fa077c0010e1503b6000844681d700044b140e78002328a071c0010e190386000896a81a7000451140cd800203b2063c00112d103160008d9e814f00048b5409d80020eaa04bc001196102360008684810b000431c407d9d820d3a03dc4ff001501660248cac806b0d5441c401f8baa06b426b83552259002e00f80350d2e002c03d8071039e0d641dc82a50eb6023402c8baf0b5217fa03dc035233e007a032c33d155d007e55e8023130a0194037801e80cb00d45058dc7175e007c08c8a0b003e01942ff82ab072e07dc01a8ad900e201ec8af85650c262e1c3f48ba680f7002c1f083e316820f744724065806a0d24270800a803f019404d801e80cb019450540678b5201c2032c03515b2019400fc01f006901960328ba911e2002c00685f509050196032806700f62ea403882ab04ce00d4005807d0b520e641b98105002a29e203ec2ab04ce00d41c983471e7204140b18f6d0bb207c203dc06517be00d40828be51d6e2fa2033cad9006901966e3803480b707f4201405387c201c2028c257039a326a005c00b006b0c1c5d8400b8d72002a010c3e300e1002e0118051001620ac4c381b900ca014a005c051006a002c00380211b8e016c50d4021806a002c6e38051004201bc41d40218016014401a802101f6019c50c806f810a032a033d00d058e2e62010c05122362864806891705f60db401040658016371c01a400b801601941838ad280cb01941838bd880cb0c1c444898100f1014e8a4892c806b002c55e803500a621cc0dc8da514d5014e0118987001600d45368acb0ba2220201ac053006a2f5c0058acb0046026c4c3405b83c64662029c053006a002c70f8abc806b014c01a800b13a628645108a1f09de22cc6d78a1d1526232450d4053806a20ec011882b0016213c04d8886806b21cc01a805180162af201ac2e906d62ebc01a836d17aa1fbc2e9839b1d3e0e640db81b505521a442388208806b0ba4290900c8067191c038400b860e2ec40118985006a002c0198ba8806b01c41ac914307a6022a019ce7316ea01c41f18df310e5008616a836b1381007e5d4800b800e2eba002c1e50d190006000800b0c7a18ec31f8021006a00140228c31129a0904183801f179100160108001001618f430f861b0c7600cc02880048067008400580710066000430f861b1aaa106c6b0841700a309042cb402180e200cc0108d29084234c2010c0710066008469384271a6100ce000807b0cf219fc30580330016050c000800b0c7a187c30d863b00a100ce000800b0c7a187c30d863b006600d4028cd71000a165c1208d2c806b000401a403380660004005807b0cf219fc30580d70a6a122a019c051000201ec005815902a600cc6b98d1b193a35bc66b80e1051211e40e4405180a6002c028815f000201ec33f86790c16002c06b863d0c3e186c31d8d31000a16542cb805b090d014e005814f1a5901460aa8d2c8067002c0ac80668003014400586810cf219fc0388159029a000464284c30842109c641802119010006028800b00a619fc03d800105020d541a280cd02b201bc03286810c4619e431d863f0c8201f44c18a09155e0b5c0198e0f0a8e1f645038d9514d100ce31f863b0c7a2e6c6758d710ac600ca03ec0510016014c33f807b00020a041aa8241019a099c0a6814102b201bc03880650d0218f433c863b0c7e18844458cd71a36327468182231a7e32642a384f31b7e03ac0bf8d1080a7091c005403380a6353a000c06f0016) (q (ReplayFast.packedGroup 6 0x330c26b82df1d85005e015801707de004c01b80dd01ae0d8c102840e806f004401583f1090d00ae11081190442004c0088017004604ec0158ca50fc20de4332832f006e01bc10081e0806f00440158c551a02008c009813b044207d428186e88057004401182210026005c01581f5004604ec1f5850306c6135c4a5822d07fe3abc07b84b500ba03ac4cb832e80570fac00880230276004c281801706c6135c116825907fe2a7c0b8401380223a44110811903f1004600b803718b600ac118804f008a004c00884810d3202f449784d70396012c659815c8097072c0554011806e0fdc11083f3002226ec2428523010e008c1eb8249029a01cc2188155089a01da01bc04b0046005c1eb8c5b03de00dc28180490442329462a899f0c3210440808213047900de00b8c5b03de012c00980231376298401b83910126329462a82f30b11024e4dd80130a4636b4039805907460f54101868e806f012c4dd8523002e316c0f780370442005c1af8a61040a2a4c12f403780460f5c2b08ca518aa267c0398619006e084a039c1a10259012e0098023002e0f5c1f8850908aa11ec11086190a9a316c1d181ef0d9604b40258569012a00a4049807315be001204ac11b0141012e2308dcd1c963efc8074013802e04f4009804b07d60bac119865518b618bc2cc83790bce11fc0989046809708cc32a8c5b0dba16643a98ca50bce432404e40138466316c0154011802e004409e823302b10046008816f00960474285801718b600ac1188013002a07540c6402b8b321814458401380220fcc022801708ba0e8c30c816f0096047400c8023043e08c400984b3148207344dd8ec28023008c00b824f046208b40088625026a097a009c10b0442142c2a68095018a22540524011802e093c11682330462008c62d802b00220f242ca40118c06180467c801301ce06946b380110222241c2a7402b82160ff40158463038611fa127c01707ce056662d810b0442005c1eb85990c3218142a68b5b049e05642b5824c849f088430c83d716c61efa124c619042715342b4894100ed055620181c900cf055485c81528077031417c4017849e092401d824700460fc474880ad048e29841eb8213002e019c0be4213848e298403381b4802f005c53090b902be019e2f98c588077093c12383f1036e093c011824704923a4400b80ad0076089c1eb806702a242e4109403b86ee0c341c9824f044e09247e5824707e23a4453089bb0b820e3c49f82350be600ea127c2c704923a44127808b02da2f0212ac8cb0915093e12784d904aa17d4124806709060fc455a8a2c84ab17d412480670232120c1f883eb07e62fbc26c811900ce008c4d390a315ba19341bb911b01ee0b94513814c849f168404542498d72089c123806700920fc40d9804900ce0fdc1eb849915fa241c0c18a41217206aa123c22702da0882122c0530ac9066e0e4804900a60882081c103033501c620f807084871084038400b89e6002a120c4f5001508f627b800a847313e4005421b887a002a10ac51b0015082624d800a83cf140400541a189fa002a040c4fb001500e601c80808217001c00b406d821601b20ceceb7044d05262aa86550291066e0cc82dd032a18640cd81990c3206740d180df019506763b883730c21066e081816990d2089a09ac0f900c9042e038810b0b5e088206cd11b0391035601181c881971fc411040c585b20b5c0b340bb800a07cc0508a8d03e102960b982d902c202ec18c4095832a06647be81a280ef07240fe81d2806f3734035402d858a1864052802300ee0884016800b0fe234342e784310fca05a44e7402d805a008c03b8221014a3734038861906da137c22180c500ca03541fc809522be16941138233068a0a6c01b8b9104e502566e6836d014a1864016802300ee0884062865b012903164a880c4812b137c03b82211b9a1864032820912a2072406581dc805b0294038809506da326c011802d0016373403b8029044203644c38b7704460f8c65c40d984422024557900d024d03160ce839b0369029616280490442040430c8dfd0fc9025e10d8076812b069c06d8d168127143c60085aa80d71864056822100ca00a42a6806b1802143c08a8083814201e40a8406b8c32002c88081b6805302b430c822100ca00b428486710b8a16ac28e82c300d6024c70d8097012a009401481e70105025628481351a0203dc25e84c70a5627240d080c5042901ae28486710b8a036404b80a480cb1714285806b012a08e4338802d0a3a0b0c1bf80970336019211cc06b03e2045c0f4423783d2375c0f8414180de0772035c14100d602b411081e900de07ca0a0c141000901ae0568619044215340a08619036e07a408a8dd703e20ba40359101001502b600b80ac845733141104229857a088204cc1b901310896549822684470c1c5c94221860e2f0a068c30701a1046e183811a82530c1c0944061860e01820cec3070339068618381a0817f0c1c05f4073860e01ca05dc3070175028e18380a2820f0c1c0834109860e04220fac30703e908761838350842f0c1c6024215860e2672109c307075d0846183858a84170c1c55d4209860e0c6a103c3071dcd080e1838e6a83ff0c1c3c241f9860e2f3a0f9c307142d07c61838a7483d30c1c4c841e5860e292a0f1c30715b507861838aec83bf) (ReplayFast.packedGroup 6 0x8c0d190c103ee18642e980cb003f17242e98ddb0aee46dc04f83d7116a250400f407380e6001203ec7fd0c3101ce30c87fd00d5012e30c806b00e2012c039854d045101ce49b806a80e318646d7822680d700340fc404b801a07e4025861900ba174c74b800480970f54006804b03c2063c326868d0ba61862025c06b00960054191406b809600340b881e50136059a025c073001a008c09d80870329003601181e9000a375c0068015009607c2006c00d019237cc0a8401f8a1e053a006c005004601ac00a804b001a058c6eb8192801b017c03580150096008c038800d00fa0f940568220801b003400f407d9bae05e2038c06b00fa0054025808100e20592040c06b00fa0f5c0fb816b04420f940fe81d308f605fa03ec10f0a4e01141eb807d03ee07f40b5822080fb43040f8406b80fa032404c83d7021e008c04081e900d6054204cc071019102060118987035a05fc7368da7044207dc0b5407d805207c40118dd703d101c6024801e809719c402580030cf61bfa035c0fb013100be860806305fd003e08c8606801317241e3400186922b64329833b1cae1a4c0048df5001e3d840388f59090611242318bf91e7200bc77f80011e7200bc77f8253041e08bc69140018566000412982e915d100be73282690659003e72b86930cfa19ec56c804e8013395c349867d0cf62ad42638ad906760d248cf8c090a4600240278def1ebe120c0598f5108aa3d6c23884631cc6030401784491bf22fe47748f35032e0834007819f054e12c4557404f80fa120a004cad91cae1a4c1a48415009e022c2bd857f1bee0394004404f880a0cc444d40378026054201ac441047900b601680291b9a07e2016c619005a051c4648220805b00a46e6804e8053008c05f802d1b1602dc11080bf005200d40f4802d00d6462c01b406b8026054400280790a1e0b0c11c4061817e00a401a802300d500d604081008053186405f802d016e0884338874b00c21294014803480c302fc00980b7044200b43a5918b03d20dac16a82fb00c201bc10540bf83f202dc05cc2211192186205bc6191d6e0892058c2f503ba01dc60e409785ea025c06c40ab8b9e408421d40438ce2041403d911b0446193402140a785ea018409b818b014e0774082807b091e081c25640a782c2327c6a040a5833a186204ec1370136057a04bc1df01f606ba04ac615126d024e287824081233d1c0388f48811f457c30c40898f7e1862043c6ad0c31018e0ab80fb02c50056341801503e2079c043808900c602361b980048113008c34180150a1a07240bc8dd70369018e347860f00c5021e283820303cd018e7e08618802b19c4009801501fa1864025806305d20dac1b6805d1ca2010608a90d703f1000e0098003002900760ca83770345000e00182210026024200dc13b044e010424640038a0e004c04380030b9a006c31b823d0882007482c91048037141c1b58e5f003641640c481c71019021e04380d500ba004c11080b9010e07f404481df110a0bfa044c0131081021e11089510c3101ce01181a280bb004c087405187ca100a025c01301c1000e00980030c6618d431380c6800701140f38003047a18dc1b5801303da0db431480d3095e0172001c0450ce2079c04680130006002c754853b03120c444af8fff0436345c6ac4003808a079c009863704121cf472f844104b6193c7ff81d5044206240018574808b004c00a40359a1a10d40db4013808a19c407c804b0442014430c854d006a004a031c1f9000a1ab40f940138b764404009405d844e08448134051808a141c88280450a0e023c0448051042a02da028c14f001608241a0404580a2012c11086190a9a01740f38045005a0dac31b823d086216fa022c05d00e639441d1808706da018c517804480c7017412b86190862366c2f787c9044e018c31486330b29021e30c805d03ce0dac31b823d00c610c43e4822680e701740f3869f014e01cc1b582790c6e06241d0800a80e701740f3867104f20da40c484c1034e01cc291804480e7186421887c9044e1954086844080bb014402582210c3201746e6802d0e96462c0f48d0d086a05040da405d83f217d4039805d01dd01ce02582210c32174c0398b31036101ce30c8e6f036d018e0f38257047a002c6cd85ef1062018a02fc02303d1017664d81cf0d3d012e549804b012e1864006822704223b240db404f8c32089c10888688097025c027867103ce012c334869f042a14ec0c48089016d013e027804b015e079c12b80cf017a05d41d087730c6e18d417882ef062209dc11e899f0161013e5928619001a0f5c4a081b68097079c022814f001618cc1e885c90682086402f8574808b079c120403783c601bc0bd403583a2326a015c171017e008c0f086450275005e113822102da08040118221002e00ac2fc82268057060c8e2813a803f0084110401783b644ec0118355006a005c30c810300920b3c110834d1bcd005e0158035003e03ec0ab82d9002e008c10081070c320b741b08eb700c20db411382cb222e0b3c06f8220806b008c00b801f006a2162015c017003e008c42c802b006b04ac0308055006900ae00b801f004608040c9812710b20a940b18d2502ee09b4083401f8a0e03dc0eb8186802f175407b892f003e0602009c5d3036500460088013002e00641f98045009e)))) (q (q (ReplayFast.packedGroup 6 0x11e008832a808b2ad40014043975a000a020c011119500fe00881bc807b19b4001403b936e000a01bc4db000500d632980028067194400140318d26000a002c011000900be0088ad4805b0044169402b8cce000a014c4d90005005600a886e803f0d6c001401b838a048c65e4017802201bc55740158022000c557801513fe2ad456c84c70a6e2dda00ac01516ee1ae400140158022387c557401380222abc5bf89ff013625d2008c00306ae005c00983d70022048c010801b1782007c5ab40118036004400a4013803600440098015802e2dfa009c0170026005443e801b8036048200ac003002a428c2638cbc802f005c001401d8c96022a009c1cf08ba004c00e84828027000c22e913b1812000c34b913b01de004c194401580060054011875b0052022c08f898e8053000c89d8cac80371d6c001401580061d6c011801112ea006c1eb80150046262400fc0032266189c70e401b8006428c263801b0f0e01ea00ed13b0005006e00180150036008c00e813f0b8e262200ec0030046467c4c7893d01160c24034401b8006008c0038988802b000c00a80179b8e00fa00ac0030046004489d8987002a03d44ba40158046263a009d19f000500467398002801b0cf40014009981237e40ec40038046004c002800300260042001c0230026001400b8003002a0124004801b029a00340e981c90366007404d81791d2e435c0ee81490d120422006c02d002e000c00a80490012006c0a68029003e003403f802b025100b60018015009200a40d4807d035500ae00e809b02e605840a48070803f0054004801b029a068422983d70df5005600d8017005200240a681a1036e043c00f81ad00fe0054227401f8012007c051815107ae05146d840298036005c00481a1029a08f46ec876e8037000c00d80490406000c08580490105006e087807d03f1005e00b8003805606dc01b8221005e00ac0098003004601dc008c029046d000e0088023000600cc01640118442006c0fb8247023200440098031005207e40a883ad017500ce0198035000600c401581b6806f088402980888067004c014803480630884029802b003d006e0158221006206da008c0370012004c019801b07aa140c123813d00221bea01bc02f00660dcc01582210c32153400d824502f100ce00d8023005b07a463381f08037008c004801300c2000c015801b005a07240cd8066805b088401680090026018401580330162014c02d4033844200b400485030456091c09e8922805b00240098061021d006e004801300660184001810f005e006c0164033804600240f48c0f02a200bc01582210ba205e410b803180a6023a015c013000a00ac0a880310066080c03c80a0806b00bc1b981f08067008c0098009006601840f4814d0a120884491810e806707c4009808d002600ac018800502a24034050403188f602e40fc402b80be004c01882f500060024110861900660194036802a8067088400181f1222e043a018cc0f001100be0098004803b2f6c004401b8046004c1b68221003606ac0a98373198a02740ab8d810a89006e110801b01d207e200dc37300260db400e81991b02006a016c041002700244078012802b10c411e40138c32004c00a81f900120e8c2e9868b0a1e080c092401f8146114a009ce510026005406f8013002a08cc19f802d0c32008c16081e90442007c0fb824b03d61fc41b68c6701a100b6110810f002a008c0f481fd003f00c48608216802b004c01180091b9a007c2c98509002a19541718233027a011c07f83b2802b007c00980091c96164c1108015004607a40fe803a803f11740118dcd00b2088400a81b700a602240fe8066802b37340874013805a007c00a801318b24604242402d844e186432d8220803f002400a8dcd0c32008c2228221048e07a444b810e802b0d542f48211002a0ae400bc44500110056241801380120d5426b8e1100260994170812e8027002414e8016801b060c0d9807f0355002602f80130c3200240068037012a032407d82fd03ee00b2004c10f003e07dc0fe8221001203240a880a5236e171c00a401f819200246d381508027004c0f84015806606da009c00905b203246d581508013005400981f1002a045c00a800d0bea00240578482802b002400a8859054a01542fe800c802b00241aa80450375003600683550011003600f800d002a017c0fb802e803f07e4004800d1b9a007c110801500be07dc33883811c22029c021809700a2032200fc00903f2373400a805f0092316400f8671070202ac053401f801207e462c85cf0c3205a40fc846b03f2002462c800d059e005402f81f7018a044c1d8836d05fa319c0314015801211740fc400d801207e4708800903f229cc1108023001a064c6e6818503fa2e3426e8efc801b00545c6800c802b07e47088008801b07e40048a73044200846e6845d00460b3c2588107060a12ac303803d03fa07ec30786170922124c12381ff037e093417186df043e0c740ca4009801a00240fc400f8042003a004c0050c32174c01181e90012003405f8e97043a17ea004c0230c32002411088c900d50026035808100e601740258015003e07240bc81d307da1724004803519b208f200fc5d3002a007c1b98e9f0c921a442188092803f01740b9820f003d0206039805d009601ac0be81b503ca) (ReplayFast.packedGroup 4 0x840b6914c802b0014009800d004600540108017011605b48af898c802f004c00a8021008a0034045816d0606005401d801300420034263808b02da457c17380530c4a00c447c80e31b79005650780231312014c3148013007a011400691991766002e2878377003a144c00583f916a2006c0918453183a436c34680391eb1002e03d800a80270114007c9ff16f2008c00b8974801b00f402d8483001a003c01d8c9b0296212a007c05b007a02d40078c09006600ac33e867b009e011c05e802301ae036c026815a801f0374016400d80b600ec2638023008a00345e080150042263c65e887c801b008c01e805b001a01142bc803b098e003c0028531009606e403a883c801f00ec2638023001e004a006c03b098e00f402d800d16ee0124011802f130d0126514800f144900be5bb8bb9001e026c0174045805200ea021cf591ea210546f64041812237aa01ec03700770114002803b0082010a01dc03b082e017c01e81910a2e090c412403d80a208fc01e81c10076105c024405180be014401e8c090e85017e01e80511bf1012601d80a90115011e01984508023011c01080488007004412a40018002000a003c00700050176061800280b711dc00140598696000a02ad1350005014e80b800280a3306c001404b802220b2024c0111385)) (q (ReplayFast.packedGroup 3 0x3601d80090052001c00740038012016c045854b02da0024001803b0286016c37e914504a1002601d8037181202d4004800d04a6037405e40098006002414f803e801300ec0018139006e003400480030076004c019802b0ce600a40068019004e03c40798bd101da02142aa80570086004402040138076000c01b80130266009405a8234802700ec01b8c08801b000c0a1803a80070014001800d00ba015433d85550ade19cc0198007007a1b74118823b0906302424f80cd1afe056a006c08b0006001c08f8a1514c6176c5e54003807a003400980150116001400b8bc1141e17641bb80b5000617b47a740178116) (q (ReplayFast.packedGroup 1 0xc01a80530e620004001c009000e000c0028a0f0012001c01d803700062ecc1bb800d000600ec004805b00a6190c3148029000e008c347800b1311) (ReplayFast.packedGroup 0 0xf800300b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32192 : (runProg 6 (evenMask 217) (s32192,get4 s32192 0) p32192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h85 h94 h100 h103 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32192 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4643,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z891 84),Z5465,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,Z5854,Z1763,Z1763⟩,⟨(R u104 Z2907 104),(R Z6854 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z268,Z5029,Z268,Z268⟩,⟨(R Z1128 u94 94),(R Z5573 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2076 104),Z6138,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3205 126),Z7078,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z466 u12 12),Z5287,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1322,(R Z5666 u100 100),Z1322,Z1322⟩,⟨(R u126 Z2384 126),Z6428,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,(R Z7530 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z689,Z5379,Z689,Z689⟩,⟨Z1582,(R (R Z5759 u43 43) u107 107),Z1582,Z1582⟩,⟨Z2626,Z6714,Z2626,Z2626⟩,⟨Z4302,Z7797,Z4302,Z4302⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4925 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z5485,Z928,Z928⟩,⟨Z1826,Z5974,Z1826,Z1826⟩,⟨(R u121 Z2952 121),(R Z6881 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5052 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5595 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z6226 u116 116),Z2136,Z2136⟩,⟨Z3317,(R Z7170 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z486,Z5310,Z486,Z486⟩,⟨Z1372,(R Z5687 u100 100),Z1372,Z1372⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6526 u116 116),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3651,(R Z7603 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R Z5399 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R Z5783 u117 117),Z1637,Z1637⟩,⟨Z2667,Z6742,Z2667,Z2667⟩,⟨(R (R Z4435 u43 43) u107 107),(R Z7849 u116 116),(R (R Z4435 u43 43) u107 107),(R (R Z4435 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4962 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z5511,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6018,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6900,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5231 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),(R (R Z5619 u43 43) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2186,(R (R Z6288 u77 77) u116 116),Z2186,Z2186⟩,⟨Z3375,(R Z7292 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z580 76),(R Z5336 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1426 76),Z5709,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2497 104),Z6588,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3935,(R Z7728 u116 116),Z3935,Z3935⟩⟩,⟨⟨(R Z783 u12 12),Z5423,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z5804 u43 43) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2809 126),Z6785,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4531⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4999 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),Z5544,(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨(R u104 Z1962 104),Z6068,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6985,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z389 1),Z5266,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5641,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2306,Z6360,Z2306,Z2306⟩,⟨Z3425,Z7416,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z596 76),(R Z5358 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R Z5734 u117 117),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2560,(R Z6646 u116 116),Z2560,Z2560⟩,⟨(R Z4107 u117 117),(R (R Z7752 u28 28) u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5445 u43 43) u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z5826,Z1724,Z1724⟩,⟨(R u63 Z2840 63),Z6831,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4602 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z899,Z5471,Z899,Z899⟩,⟨(R Z1787 u43 43),Z5860,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u104 Z2924 104),Z6859,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z287,Z5034,Z287,Z287⟩,⟨(R u7 Z1139 7),Z5578,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6164 u116 116),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u63 Z3231 63),(R Z7118 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z472,Z5293,Z472,Z472⟩,⟨(R Z1339 u94 94),(R Z5670 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6444 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,(R Z7562 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R (R Z702 u77 77) u94 94),(R (R Z5384 u43 43) u107 107),(R (R Z702 u77 77) u94 94),(R (R Z702 u77 77) u94 94)⟩,⟨(R Z1601 u127 127),Z5765,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2652,Z6720,Z2652,Z2652⟩,⟨Z4307,Z7812,Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4940 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),Z5491,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1833,Z5988,Z1833,Z1833⟩,⟨(R u121 Z2956 121),Z6886,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),Z5205,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1191,Z5601,Z1191,Z1191⟩,⟨Z2151,(R Z6236 u77 77),Z2151,Z2151⟩,⟨Z3322,(R Z7200 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5317,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1379,(R Z5691 u100 100),Z1379,Z1379⟩,⟨Z2461,(R Z6542 u28 28),Z2461,Z2461⟩,⟨Z3725,Z7615,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z740 71),(R Z5404 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1642,(R (R Z5790 u43 43) u107 107),Z1642,Z1642⟩,⟨Z2672,Z6749,Z2672,Z2672⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4977,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),(R Z5517 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,Z6026,Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R Z6923 u77 77),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5243 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R (R Z5623 u43 43) u107 107),Z1223,Z1223⟩,⟨Z2253,(R Z6310 u28 28),Z2253,Z2253⟩,⟨Z3384,(R Z7303 u77 77),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5343 u43 43) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1430 76),Z5714,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,Z6600,Z2507,Z2507⟩,⟨Z4059,(R Z7734 u28 28),Z4059,Z4059⟩⟩,⟨⟨(R u76 Z790 76),Z5428,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1695 65),(R (R Z5809 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2816 126),(R Z6791 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5015,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1088,Z5549,Z1088,Z1088⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,⟨Z3120,Z7006,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z398 1),Z5272,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z5647 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6374,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3441,(R Z7446 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z609,Z5363,Z609,Z609⟩,⟨(R u85 Z1484 85),(R Z5739 u117 117),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6664,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4239 u117 117),(R (R Z7766 u28 28) u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5449 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R Z5832 u117 117),Z1734,Z1734⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6837 u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4610 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4679 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z904 84),(R (R Z5476 u43 43) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1791 u43 43),(R Z5869 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2941 57),Z6863,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z291,Z5040,Z291,Z291⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5584,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u57 Z2091 57),Z6192,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7148,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z478 76),Z5298,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1353,(R (R (R Z5675 u43 43) u100 100) u107 107),Z1353,Z1353⟩,⟨Z2403,Z6500,Z2403,Z2403⟩,⟨Z3635,(R Z7590 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5388 u43 43) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u127 127),(R Z5770 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2658,Z6727,Z2658,Z2658⟩,⟨Z4343,(R Z7821 u116 116),Z4343,Z4343⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4948 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),Z5496,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R Z6891 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5213 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u20 20),Z5609,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z6256 u28 28) u77 77),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3351,Z7247,Z3351,Z3351⟩⟩,⟨⟨Z531,Z5321,Z531,Z531⟩,⟨Z1391,(R Z5696 u100 100),Z1391,Z1391⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3756,Z7631,Z3756,Z3756⟩⟩,⟨⟨(R Z754 u77 77),Z5410,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R Z1653 u94 94),(R (R Z5794 u43 43) u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2680,Z6760,Z2680,Z2680⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4987 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5524 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6036,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),Z6935,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5249 u43 43) u100 100) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),Z5629,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6322,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3390,(R Z7349 u77 77),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z588 76),Z5349,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 Z1435 84),(R (R Z5719 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2524 57),Z6618,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4079,(R Z7741 u28 28),Z4079,Z4079⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5434 u43 43) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),Z5817,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,(R Z6804 u116 116),Z2826,Z2826⟩,Z4567⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5019,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5554 u43 43) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),Z6100,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7020 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5277 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5654 u43 43) u100 100) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2342,Z6400,Z2342,Z2342⟩,⟨Z3469,Z7461,Z3469,Z3469⟩⟩,⟨⟨Z652,Z5370,Z652,Z652⟩,⟨Z1555,(R Z5748 u117 117),Z1555,Z1555⟩,⟨(R Z2608 u116 116),(R Z6694 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z4266 u100 100),Z7778,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨(R u65 Z853 65),Z5454,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z5839 u117 117),Z1755,Z1755⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6844 u28 28),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,Z4622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4702,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5481,Z909,Z909⟩,⟨(R (R Z1817 u103 103) u107 107),Z5962,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6870,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R Z295 u69 69),Z5045,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5591 u100 100),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u121 Z2119 121),Z6208,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3304 126),Z7155,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z482 76),Z5304,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5680 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2423 u43 43),Z6512,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3644,(R (R Z7595 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z716 7),Z5394,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5776,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2662 u116 116),Z6733,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4411,Z7831,Z4411,Z4411⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4957 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R Z5503 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1893,Z6006,Z1893,Z1893⟩,⟨(R u121 Z2964 121),Z6895,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5218 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,(R Z5613 u117 117),Z1210,Z1210⟩,⟨Z2177,(R Z6266 u77 77),Z2177,Z2177⟩,⟨Z3357,Z7275,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z576 76),Z5325,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 Z1422 84),(R (R Z5702 u100 100) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2489 104),Z6572,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3854,(R (R Z7695 u28 28) u116 116),Z3854,Z3854⟩⟩,⟨⟨Z774,(R Z5419 u100 100),Z774,Z774⟩,⟨(R Z1658 u94 94),(R (R Z5799 u43 43) u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6773 u77 77),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4514⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4995 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1054 85),(R Z5529 u100 100),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u104 Z1954 104),Z6044,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3079,Z6943,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z368 71),(R Z5255 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),Z5635,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2284 76),Z6340,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3417,(R Z7379 u77 77),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1439 76),(R (R Z5723 u43 43) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2542 121),Z6632,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4095,(R (R Z7746 u28 28) u116 116),Z4095,Z4095⟩⟩,⟨⟨(R u76 Z801 76),(R Z5439 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1713,Z5821,Z1713,Z1713⟩,⟨(R u63 Z2830 63),Z6811,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4590 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5024 u43 43) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 Z1112 85),Z5561,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u7 Z1997 7),Z6126,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),(R (R Z7058 u28 28) u77 77),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z450,(R (R (R Z5281 u43 43) u107 107) u117 117),Z450,Z450⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5661 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2347 u77 77),Z6416,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3488,(R Z7484 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z663,Z5375,Z663,Z663⟩,⟨Z1564,(R (R Z5755 u43 43) u107 107),Z1564,Z1564⟩,⟨Z2613,Z6708,Z2613,Z2613⟩,⟨Z4290,Z7791,Z4290,Z4290⟩⟩,⟨⟨Z869,Z5459,Z869,Z869⟩,⟨(R Z1759 u100 100),Z5845,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6848,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,Z4630⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),Z5466,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1764 u100 100),Z5855,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u104 Z2912 104),Z6855,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z269,Z5030,Z269,Z269⟩,⟨Z1129,Z5574,Z1129,Z1129⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6142,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u126 Z3207 126),Z7079,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5288 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1336 u94 94),(R Z5667 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2386 126),Z6434,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,Z7536,Z3545,Z3545⟩⟩,⟨⟨Z693,Z5380,Z693,Z693⟩,⟨Z1590,Z5761,Z1590,Z1590⟩,⟨Z2631,(R Z6715 u77 77),Z2631,Z2631⟩,⟨Z4303,Z7799,Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4932,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z5486,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1827,Z5978,Z1827,Z1827⟩,⟨(R u121 Z2953 121),(R Z6883 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),Z5054,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5596 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2138,(R Z6228 u116 116),Z2138,Z2138⟩,⟨Z3318,(R Z7172 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z491,Z5314,Z491,Z491⟩,⟨Z1373,(R Z5688 u100 100),Z1373,Z1373⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6532,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3661,Z7604,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z725 7),Z5400,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R Z5784 u117 117),Z1638,Z1638⟩,⟨Z2668,Z6744,Z2668,Z2668⟩,⟨Z4439,Z7850,Z4439,Z4439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4964,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),(R (R Z5512 u43 43) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6020,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z3018,Z6910,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),Z5233,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),(R (R Z5620 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2187,(R Z6292 u77 77),Z2187,Z2187⟩,⟨Z3376,(R (R Z7297 u28 28) u77 77),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z581 76),Z5338,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1427,Z5710,Z1427,Z1427⟩,⟨(R u104 Z2498 104),Z6592,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z3939 u43 43) u107 107),Z7729,(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩,⟨⟨(R u76 Z785 76),Z5425,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1689 65),(R (R Z5805 u43 43) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2812 126),Z6786,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5000 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),Z5545,(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R u104 Z1963 104),Z6070,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3116,(R Z6994 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5268 u43 43) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5643 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2310,(R Z6364 u28 28),Z2310,Z2310⟩,⟨Z3427,(R Z7421 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5359 u100 100) u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5735,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2576,(R Z6648 u116 116),Z2576,Z2576⟩,⟨Z4111,(R Z7753 u28 28),Z4111,Z4111⟩⟩,⟨⟨(R u1 Z825 1),(R Z5446 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,(R Z5828 u117 117),Z1726,Z1726⟩,⟨(R u63 Z2842 63),Z6832,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4603 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4666,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),(R (R Z5473 u43 43) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1788,(R Z5863 u117 117),Z1788,Z1788⟩,⟨(R Z2926 u116 116),Z6860,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z288,Z5036,Z288,Z288⟩,⟨(R u7 Z1146 7),Z5579,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z6172 u77 77),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7126 u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z473,(R Z5294 u117 117),Z473,Z473⟩,⟨(R Z1340 u94 94),(R (R (R Z5672 u43 43) u100 100) u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2393 126),Z6446,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,(R Z7578 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R (R Z5385 u43 43) u107 107),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨(R Z1602 u127 127),Z5766,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2655,Z6723,Z2655,Z2655⟩,⟨(R Z4322 u100 100),(R Z7813 u116 116),(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z945 84),Z5492,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1834,(R Z5990 u28 28),Z1834,Z1834⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z5206,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,Z5603,Z1197,Z1197⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6240 u77 77),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3323,(R Z7217 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5318 u43 43) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1385,(R Z5693 u100 100),Z1385,Z1385⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6546 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3729,(R Z7616 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z748 71),Z5405,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R (R Z5791 u43 43) u107 107),Z1649,Z1649⟩,⟨Z2674,Z6751,Z2674,Z2674⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4979 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z5519,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,Z6028,Z1931,Z1931⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6925 u77 77),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),Z5244,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5625,Z1224,Z1224⟩,⟨Z2254,(R Z6312 u28 28),Z2254,Z2254⟩,⟨Z3385,(R Z7304 u77 77),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z585 76),Z5346,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 Z1431 84),Z5715,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2509 57),Z6602,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4062,(R Z7737 u28 28),Z4062,Z4062⟩⟩,⟨⟨(R u76 Z791 76),Z5429,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1698 65),(R (R (R Z5811 u43 43) u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2818 126),Z6798,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4555 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5016,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R Z5551 u43 43) u107 107),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1969,Z6090,Z1969,Z1969⟩,⟨(R Z3121 u116 116),Z7009,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5273 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5648 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6386,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3443,(R Z7449 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z620,Z5365,Z620,Z620⟩,⟨(R (R Z1496 u77 77) u94 94),Z5741,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6666 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4246,(R Z7767 u28 28),Z4246,Z4246⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5450 u100 100) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z5833 u117 117),Z1743,Z1743⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6839 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4614 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4683,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5477 u43 43) u107 107) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5954,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2945 57),Z6865,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,Z5042,Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z5588 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z6200,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3301 126),Z7149,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5299 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1358,(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),Z1358,Z1358⟩,⟨(R u63 Z2404 63),Z6502,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3637,(R Z7591 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z710 7),Z5390,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z5772,Z1606,Z1606⟩,⟨Z2659,Z6728,Z2659,Z2659⟩,⟨(R Z4374 u100 100),Z7827,(R Z4374 u100 100),(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4950,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z5497,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1876,Z5998,Z1876,Z1876⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),Z5214,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1206,Z5610,Z1206,Z1206⟩,⟨Z2164,(R Z6260 u77 77),Z2164,Z2164⟩,⟨Z3352,Z7265,Z3352,Z3352⟩⟩,⟨⟨(R Z545 u107 107),Z5322,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1392,(R (R Z5698 u100 100) u117 117),Z1392,Z1392⟩,⟨(R u104 Z2482 104),(R Z6566 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3757,(R Z7689 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z758,(R Z5413 u117 117),Z758,Z758⟩,⟨(R Z1654 u94 94),(R (R Z5796 u43 43) u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2683,(R Z6762 u116 116),Z2683,Z2683⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨Z88,Z4989,Z88,Z88⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5525 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6038 u77 77),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),(R Z6936 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5250 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1232,Z5630,Z1232,Z1232⟩,⟨(R (R Z2266 u12 12) u43 43),Z6324,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3412,(R (R Z7354 u28 28) u77 77),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z589 76),Z5350,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1436 76),(R (R Z5720 u43 43) u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u57 Z2525 57),Z6620,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R (R Z4086 u43 43) u107 107),(R Z7742 u28 28),(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩,⟨⟨Z798,Z5435,Z798,Z798⟩,⟨(R u65 Z1704 65),Z5818,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2827 63),Z6807,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4578⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5021 u43 43) u107 107),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u85 Z1103 85),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u7 Z1993 7),(R Z6108 u77 77),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3195 126),Z7021,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5278 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R Z5656 u100 100),Z1282,Z1282⟩,⟨(R Z2344 u77 77),Z6408,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3470,(R Z7466 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z653,Z5371,Z653,Z653⟩,⟨(R u63 Z1557 63),Z5750,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2610 u116 116),Z6698,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R Z4278 u43 43) u107 107),Z7779,(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z5455 u43 43) u107 107),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1756,Z5841,Z1756,Z1756⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6845 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4711 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z5482,Z910,Z910⟩,⟨Z1820,Z5964,Z1820,Z1820⟩,⟨(R u121 Z2949 121),(R Z6872 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z5047 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5592 u100 100),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u121 Z2126 121),Z6212,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3305 126),(R Z7156 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z483,Z5305,Z483,Z483⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5681 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2431,Z6518,Z2431,Z2431⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z719 7),Z5395,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5777,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2663 u116 116),Z6735,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4415,(R Z7832 u116 116),Z4415,Z4415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4958,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R Z5504 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1894,Z6008,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6897,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z5219,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,Z5615,Z1212,Z1212⟩,⟨Z2180,(R Z6268 u77 77),Z2180,Z2180⟩,⟨Z3359,(R Z7276 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z577 76),(R Z5328 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1423 76),(R (R Z5703 u100 100) u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2490,Z6576,Z2490,Z2490⟩,⟨Z3866,(R Z7696 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z778,Z5420,Z778,Z778⟩,⟨Z1659,(R (R Z5800 u43 43) u107 107),Z1659,Z1659⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R Z6775 u77 77),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩,Z4523⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4996 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1060 85),(R Z5530 u100 100),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1957,Z6052,Z1957,Z1957⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6944 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5256 u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1244 57),Z5636,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2287 76),(R Z6342 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3420,Z7404,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z593 76),(R Z5355 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5725,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2547 121),Z6638,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4098,(R Z7748 u28 28),Z4098,Z4098⟩⟩,⟨⟨(R u76 Z803 76),Z5441,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1717,Z5823,Z1717,Z1717⟩,⟨(R u63 Z2836 63),Z6812,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4591 u43 43) u107 107)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5025 u43 43) u107 107) u117 117),Z247,Z247⟩,⟨Z1114,(R Z5562 u117 117),Z1114,Z1114⟩,⟨(R u104 Z2070 104),(R Z6130 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3201 126),(R Z7059 u77 77),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z459,(R (R Z5282 u43 43) u107 107),Z459,Z459⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5663 u43 43) u100 100) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2377 126),Z6418,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,(R Z7491 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5376,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1566 63),(R (R Z5756 u43 43) u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2619,(R Z6710 u116 116),Z2619,Z2619⟩,⟨Z4291,(R Z7794 u116 116),Z4291,Z4291⟩⟩,⟨⟨Z871,(R Z5460 u117 117),Z871,Z871⟩,⟨(R Z1760 u100 100),(R Z5847 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6849,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4659 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),Z5468,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,(R Z5857 u117 117),Z1765,Z1765⟩,⟨(R u104 Z2914 104),Z6856,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z270,(R Z5032 u117 117),Z270,Z270⟩,⟨(R u7 Z1135 7),Z5575,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6154,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7097 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u76 Z469 76),Z5289,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1337 u94 94),(R (R Z5668 u100 100) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2388 126),Z6440,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,Z7548,Z3546,Z3546⟩⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R (R Z5382 u43 43) u107 107),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨Z1591,Z5762,Z1591,Z1591⟩,⟨Z2632,Z6716,Z2632,Z2632⟩,⟨Z4305,(R Z7801 u116 116),Z4305,Z4305⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4933 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z5488,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨(R u121 Z2954 121),Z6884,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),Z5193,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z5599 u43 43) u107 107),Z1182,Z1182⟩,⟨Z2140,Z6232,Z2140,Z2140⟩,⟨Z3319,(R Z7177 u77 77),Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z5315 u100 100),Z493,Z493⟩,⟨Z1375,(R (R Z5689 u100 100) u117 117),Z1375,Z1375⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6536 u28 28),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3663,Z7605,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z736 71),Z5401,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1639,Z5786,Z1639,Z1639⟩,⟨Z2669,Z6745,Z2669,Z2669⟩,⟨(R Z4455 u117 117),(R Z7851 u116 116),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4966,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),Z5513,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6022 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6915 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5235 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2188,Z6300,Z2188,Z2188⟩,⟨Z3378,(R Z7298 u77 77),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z582 76),(R Z5340 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5712,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u104 Z2500 104),(R Z6594 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3955,Z7731,Z3955,Z3955⟩⟩,⟨⟨Z787,Z5426,Z787,Z787⟩,⟨(R u65 Z1692 65),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2813 126),Z6787,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4543⟩⟩,⟨⟨⟨Z141,Z5010,Z141,Z141⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),Z5546,(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨(R u104 Z1965 104),Z6074,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z3118 u116 116),(R (R Z6999 u28 28) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z395 1),Z5269,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),Z5644,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2313,Z6368,Z2313,Z2313⟩,⟨Z3428,Z7437,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z598 76),(R Z5360 u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),Z5736,(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6650,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4115,(R (R Z7764 u28 28) u116 116),Z4115,Z4115⟩⟩,⟨⟨(R u65 Z840 65),(R Z5447 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z5829,Z1729,Z1729⟩,⟨(R u63 Z2843 63),Z6833,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R (R Z4606 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4667,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z902 84),(R (R Z5474 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1789 u43 43),(R Z5864 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2939 57),(R Z6861 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,Z5037,Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z5581 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6176,Z2083,Z2083⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7133 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z476,Z5295,Z476,Z476⟩,⟨Z1341,(R (R (R Z5673 u43 43) u100 100) u107 107),Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z6448,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,(R Z7588 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5386 u43 43) u107 107) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1603 u127 127),Z5768,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2656,Z6724,Z2656,Z2656⟩,⟨Z4330,(R Z7815 u116 116),Z4330,Z4330⟩⟩⟩,⟨⟨⟨Z35,Z4946,Z35,Z35⟩,⟨(R u84 Z947 84),Z5494,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1838,(R Z5992 u28 28),Z1838,Z1838⟩,⟨(R u121 Z2958 121),Z6888,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),Z5209,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1202,Z5606,Z1202,Z1202⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6244 u77 77),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3325,Z7220,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z522 76),Z5319,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1388,(R (R Z5694 u100 100) u117 117),Z1388,Z1388⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6554 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3752,(R Z7628 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u71 Z749 71),Z5406,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1650,Z1650⟩,⟨Z2677,Z6756,Z2677,Z2677⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4982 u43 43) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5522 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6030,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6926 u77 77),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z5245,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),Z5627,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2256,Z6316,Z2256,Z2256⟩,⟨Z3386,(R (R Z7305 u77 77) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z586 76),Z5347,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1432 76),(R (R Z5717 u43 43) u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u57 Z2512 57),Z6606,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4063,(R (R Z7739 u28 28) u116 116),Z4063,Z4063⟩⟩,⟨⟨(R u76 Z795 76),(R Z5431 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2821 u117 117),Z6799,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4559⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5017 u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R Z5552 u43 43) u107 107),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1975,Z6092,Z1975,Z1975⟩,⟨(R Z3123 u116 116),Z7016,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z5274,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5650,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6390,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3445,(R Z7450 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z621,Z5366,Z621,Z621⟩,⟨Z1553,Z5744,Z1553,Z1553⟩,⟨Z2596,Z6672,Z2596,Z2596⟩,⟨Z4247,(R (R Z7768 u28 28) u116 116),Z4247,Z4247⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5451 u100 100),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1744,Z5835,Z1744,Z1744⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6840 u28 28),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,(R (R Z4615 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R (R Z5478 u43 43) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5958,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2946 57),Z6866,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R Z5043 u117 117),Z293,Z293⟩,⟨(R u71 Z1163 71),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z6202,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3302 126),(R Z7150 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z480 76),Z5301,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1360,(R (R (R Z5677 u43 43) u100 100) u107 107),Z1360,Z1360⟩,⟨(R u63 Z2409 63),Z6506,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3641,(R Z7593 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z713 7),Z5391,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z5774,Z1614,Z1614⟩,⟨(R Z2660 u116 116),(R Z6729 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R Z4387 u43 43) u107 107),(R Z7828 u116 116),(R (R Z4387 u43 43) u107 107),(R (R Z4387 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4954 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z5499 u117 117),Z969,Z969⟩,⟨Z1879,Z6002,Z1879,Z1879⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),Z5215,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),Z5611,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2171,(R Z6262 u77 77),Z2171,Z2171⟩,⟨Z3353,(R Z7270 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z573 76),(R Z5323 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1393,(R Z5699 u100 100),Z1393,Z1393⟩,⟨(R u104 Z2485 104),(R Z6568 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3800,(R Z7690 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z761,Z5415,Z761,Z761⟩,⟨(R Z1655 u94 94),(R (R Z5797 u43 43) u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2692 u20 20),(R Z6764 u77 77),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4992 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5526 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1951 104),(R Z6040 u77 77),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3059 121),Z6937,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5251 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5632,Z1235,Z1235⟩,⟨Z2280,Z6328,Z2280,Z2280⟩,⟨Z3413,(R (R Z7355 u28 28) u77 77),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z590 76),(R Z5352 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R (R Z5721 u43 43) u107 107) u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 Z2535 121),(R Z6622 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z4087 u43 43) u107 107),(R Z7744 u28 28),(R (R Z4087 u43 43) u107 107),(R (R Z4087 u43 43) u107 107)⟩⟩,⟨⟨Z799,Z5437,Z799,Z799⟩,⟨Z1706,(R Z5819 u117 117),Z1706,Z1706⟩,⟨Z2828,(R Z6808 u28 28),Z2828,Z2828⟩,Z4579⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5022 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1105 85),(R (R Z5557 u43 43) u107 107),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u7 Z1995 7),Z6114,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3197 126),(R Z7032 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z5279 u43 43) u107 107),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1288,(R Z5657 u100 100),Z1288,Z1288⟩,⟨(R Z2345 u77 77),(R Z6410 u28 28),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3471,Z7470,Z3471,Z3471⟩⟩,⟨⟨Z654,(R (R Z5373 u43 43) u107 107),Z654,Z654⟩,⟨Z1558,(R (R Z5753 u43 43) u107 107),Z1558,Z1558⟩,⟨Z2611,(R Z6702 u116 116),Z2611,Z2611⟩,⟨(R (R Z4279 u43 43) u107 107),(R Z7780 u116 116),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5457,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1757,(R Z5843 u117 117),Z1757,Z1757⟩,⟨Z2878,(R (R Z6846 u28 28) u116 116),Z2878,Z2878⟩,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4715 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,Z5483,Z915,Z915⟩,⟨Z1821,(R Z5968 u77 77),Z1821,Z1821⟩,⟨(R u121 Z2950 121),Z6878,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z297 u69 69),Z5048,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5593 u100 100),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u121 Z2128 121),Z6218,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),(R Z7161 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z484,(R Z5307 u117 117),Z484,Z484⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5682 u100 100),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6522,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3647,Z7598,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z720 7),Z5397,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5779 u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2664 u116 116),Z6740,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4422 u100 100),Z7837,(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4960,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),Z5506,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1902,Z6014,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6898,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z5220,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u84 Z1213 84),(R (R Z5617 u43 43) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2183,(R Z6272 u77 77),Z2183,Z2183⟩,⟨Z3372,(R Z7288 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5331 u43 43) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1424,(R Z5705 u100 100),Z1424,Z1424⟩,⟨(R u104 Z2491 104),Z6580,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3868,Z7714,Z3868,Z3868⟩⟩,⟨⟨(R Z779 u12 12),Z5421,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1663 1),(R (R Z5802 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z6780,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩,Z4527⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4997 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5540,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1960,Z6060,Z1960,Z1960⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6961 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5259 u43 43) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1248 57),Z5638,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6348,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3422,(R Z7409 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z594 76),(R Z5356 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1447,Z5730,Z1447,Z1447⟩,⟨(R u121 Z2548 121),Z6642,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4099,(R Z7750 u28 28),Z4099,Z4099⟩⟩,⟨⟨Z808,(R Z5443 u100 100),Z808,Z808⟩,⟨Z1720,(R Z5824 u117 117),Z1720,Z1720⟩,⟨Z2837,Z6814,Z2837,Z2837⟩,(R (R Z4594 u43 43) u107 107)⟩⟩,⟨⟨⟨Z263,(R (R Z5026 u43 43) u107 107),Z263,Z263⟩,⟨Z1118,Z5566,Z1118,Z1118⟩,⟨(R u104 Z2071 104),(R Z6132 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3202 126),(R Z7072 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z460,(R (R Z5283 u43 43) u107 107),Z460,Z460⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5664 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u126 Z2380 126),Z6422,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,(R Z7527 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5377,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1580,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1580,Z1580⟩,⟨Z2620,(R Z6712 u116 116),Z2620,Z2620⟩,⟨(R Z4298 u117 117),Z7795,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩,⟨⟨Z882,Z5462,Z882,Z882⟩,⟨(R Z1761 u100 100),(R Z5848 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6852,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4663,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5469 u117 117),Z897,Z897⟩,⟨Z1768,(R Z5858 u117 117),Z1768,Z1768⟩,⟨(R u104 Z2920 104),Z6857,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z285,Z5033,Z285,Z285⟩,⟨(R u7 Z1137 7),(R Z5577 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z6162 u116 116),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u63 Z3229 63),(R Z7105 u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z470 76),Z5290,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1338,(R Z5669 u100 100),Z1338,Z1338⟩,⟨(R u126 Z2390 126),(R Z6442 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,(R Z7550 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R (R Z5383 u43 43) u107 107),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1600,(R Z5764 u117 117),Z1600,Z1600⟩,⟨Z2651,Z6718,Z2651,Z2651⟩,⟨Z4306,Z7802,Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4935,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),(R Z5490 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1832,Z5986,Z1832,Z1832⟩,⟨(R u121 Z2955 121),(R Z6885 u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z5204 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1184,Z5600,Z1184,Z1184⟩,⟨Z2145,(R Z6234 u77 77),Z2145,Z2145⟩,⟨Z3321,Z7195,Z3321,Z3321⟩⟩,⟨⟨(R Z514 u12 12),Z5316,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1377,(R Z5690 u100 100),Z1377,Z1377⟩,⟨Z2454,(R Z6538 u28 28),Z2454,Z2454⟩,⟨Z3668,Z7614,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z739 71),Z5403,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,(R (R Z5789 u43 43) u107 107),Z1640,Z1640⟩,⟨Z2671,(R Z6746 u116 116),Z2671,Z2671⟩,⟨Z4459,(R Z7852 u116 116),Z4459,Z4459⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4967 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),Z5515,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6024 u116 116),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),(R (R Z6922 u28 28) u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5238 u43 43) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,(R (R Z5622 u43 43) u107 107),Z1222,Z1222⟩,⟨Z2242,Z6308,Z2242,Z2242⟩,⟨Z3382,(R Z7300 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z583 76),Z5341,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 Z1429 84),(R Z5713 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2503,(R Z6596 u116 116),Z2503,Z2503⟩,⟨Z4055,(R Z7733 u28 28),Z4055,Z4055⟩⟩,⟨⟨Z788,(R Z5427 u117 117),Z788,Z788⟩,⟨(R u65 Z1694 65),(R (R Z5808 u43 43) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2815 126),Z6790,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4547⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5012 u43 43) u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,(R Z5547 u117 117),Z1076,Z1076⟩,⟨(R u104 Z1966 104),Z6076,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z3119 u116 116),(R Z7000 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),Z5270,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),Z5645,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6370,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3430,(R Z7442 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z606,(R Z5361 u100 100),Z606,Z606⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),Z5738,(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6652,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4227,(R Z7765 u28 28),Z4227,Z4227⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5448 u100 100),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1732,Z5830,Z1732,Z1732⟩,⟨Z2858,Z6835,Z2858,Z2858⟩,(R (R (R Z4607 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4674,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),(R (R Z5475 u43 43) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1790 u43 43),Z5866,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2940 57),Z6862,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z290,(R Z5038 u117 117),Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z5582 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6184,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7145,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z477 76),Z5296,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1352,(R (R (R Z5674 u43 43) u100 100) u107 107),Z1352,Z1352⟩,⟨Z2401,(R Z6494 u28 28),Z2401,Z2401⟩,⟨Z3633,(R Z7589 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z705,(R (R Z5387 u43 43) u107 107),Z705,Z705⟩,⟨(R Z1604 u127 127),Z5769,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2657,Z6725,Z2657,Z2657⟩,⟨(R (R Z4334 u43 43) u107 107),Z7819,(R (R Z4334 u43 43) u107 107),(R (R Z4334 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4947,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R Z5495 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1843 u40 40) u164 164),Z5994,(R (R Z1843 u40 40) u164 164),(R (R Z1843 u40 40) u164 164)⟩,⟨(R u121 Z2959 121),Z6890,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5210 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),(R (R Z5608 u43 43) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6252 u77 77),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3326,(R Z7225 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z525 76),Z5320,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1389,(R Z5695 u100 100),Z1389,Z1389⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6560 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3754,(R Z7630 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z751 71),Z5409,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1651,(R (R Z5793 u43 43) u107 107),Z1651,Z1651⟩,⟨Z2678,Z6757,Z2678,Z2678⟩,(R (R (R Z4478 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4983,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5523 u43 43) u100 100) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6032,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),(R Z6931 u77 77),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5248 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),(R Z5628 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2259,Z6318,Z2259,Z2259⟩,⟨Z3388,(R (R Z7322 u28 28) u77 77),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z587 76),(R Z5348 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5718 u43 43) u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u57 Z2518 57),Z6614,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4071,(R Z7740 u28 28),Z4071,Z4071⟩⟩,⟨⟨(R u76 Z796 76),Z5433,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),(R (R Z5814 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z6800,Z2825,Z2825⟩,Z4566⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5018,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R Z5553 u43 43) u107 107),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R Z6094 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7018,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z5275,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5653 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2326,(R Z6394 u116 116),Z2326,Z2326⟩,⟨Z3446,(R (R Z7451 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z625,(R Z5369 u117 117),Z625,Z625⟩,⟨Z1554,Z5745,Z1554,Z1554⟩,⟨(R Z2607 u116 116),Z6690,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4254,Z7769,Z4254,Z4254⟩⟩,⟨⟨(R u65 Z851 65),(R Z5452 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z5838,Z1746,Z1746⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6841 u28 28),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,Z4621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4687,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R (R Z5479 u43 43) u107 107),Z908,Z908⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5960,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2947 57),(R Z6867 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z294 u69 69),Z5044,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1165 71),(R Z5590 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z6206,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3303 126),Z7154,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5303 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1361,(R (R (R Z5678 u43 43) u100 100) u107 107),Z1361,Z1361⟩,⟨(R u63 Z2411 63),Z6508,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z714 7),(R Z5393 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z5775 u117 117),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R Z2661 u116 116),(R Z6732 u77 77),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4407 u117 117),(R Z7830 u116 116),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4956,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z5500,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,Z6004,Z1885,Z1885⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),Z5217,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),Z5612,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2173,(R Z6264 u77 77),Z2173,Z2173⟩,⟨Z3355,Z7274,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z574 76),Z5324,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1421,(R Z5700 u100 100),Z1421,Z1421⟩,⟨(R u104 Z2488 104),Z6570,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3823,(R Z7693 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z772,Z5418,Z772,Z772⟩,⟨(R Z1656 u94 94),(R (R (R Z5798 u43 43) u107 107) u117 117),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2731,(R Z6772 u77 77),Z2731,Z2731⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4993 u43 43) u100 100) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1051 85),(R Z5527 u100 100),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u104 Z1952 104),Z6042,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3071,Z6939,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5253 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1239 57),(R Z5634 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2281 76),Z6334,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3415,(R Z7370 u77 77),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z591 76),(R Z5353 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u84 Z1438 84),(R (R Z5722 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2541 121),Z6628,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4091,(R Z7745 u28 28),Z4091,Z4091⟩⟩,⟨⟨Z800,Z5438,Z800,Z800⟩,⟨Z1712,Z5820,Z1712,Z1712⟩,⟨Z2829,Z6810,Z2829,Z2829⟩,Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5023 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 Z1108 85),Z5560,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u7 Z1996 7),Z6120,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3198 126),(R Z7051 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z440,(R (R Z5280 u43 43) u107 107),Z440,Z440⟩,⟨Z1296,(R Z5658 u100 100),Z1296,Z1296⟩,⟨(R Z2346 u77 77),(R Z6412 u28 28),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3472,(R Z7472 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z657,Z5374,Z657,Z657⟩,⟨(R u63 Z1560 63),(R (R Z5754 u43 43) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2612 u116 116),(R Z6704 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4286,Z7781,Z4286,Z4286⟩⟩,⟨⟨Z864,Z5458,Z864,Z864⟩,⟨Z1758,Z5844,Z1758,Z1758⟩,⟨Z2885,(R Z6847 u28 28),Z2885,Z2885⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4723,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5484 u117 117),Z917,Z917⟩,⟨Z1822,Z5970,Z1822,Z1822⟩,⟨(R u121 Z2951 121),(R Z6879 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z298 u69 69),Z5049,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1172 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),Z6224,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3315 u127 127),(R Z7168 u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z485,(R Z5308 u117 117),Z485,Z485⟩,⟨Z1370,(R Z5685 u100 100),Z1370,Z1370⟩,⟨(R (R Z2449 u103 103) u107 107),Z6524,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3649,Z7602,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z722 7),Z5398,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5780,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2665,Z6741,Z2665,Z2665⟩,⟨(R (R Z4434 u43 43) u107 107),(R Z7838 u116 116),(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4961,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),(R Z5509 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6016,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R Z5223 u100 100),Z334,Z334⟩,⟨(R u84 Z1215 84),(R (R Z5618 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2185,(R Z6284 u77 77),Z2185,Z2185⟩,⟨Z3373,(R Z7290 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z579 76),Z5334,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 Z1425 84),(R (R Z5708 u43 43) u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u104 Z2495 104),Z6586,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3931,(R Z7716 u116 116),Z3931,Z3931⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5422 u43 43) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z6782,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩,Z4530⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4998 u100 100) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R Z5542 u43 43) u107 107),(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨(R u104 Z1961 104),(R Z6062 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6964,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z387,(R Z5264 u117 117),Z387,Z387⟩,⟨(R u57 Z1253 57),(R Z5639 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,Z6352,Z2295,Z2295⟩,⟨Z3424,(R Z7413 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z595 76),(R Z5357 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1459,Z5733,Z1459,Z1459⟩,⟨(R Z2556 u117 117),Z6644,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4102,(R Z7751 u28 28),Z4102,Z4102⟩⟩,⟨⟨Z811,(R Z5444 u100 100),Z811,Z811⟩,⟨Z1723,Z5825,Z1723,Z1723⟩,⟨(R u63 Z2839 63),(R Z6816 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4595 u43 43) u107 107)⟩⟩,⟨⟨⟨Z267,(R (R Z5027 u43 43) u107 107),Z267,Z267⟩,⟨Z1121,(R Z5568 u117 117),Z1121,Z1121⟩,⟨(R u104 Z2072 104),Z6136,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3204 126),Z7073,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z462 u12 12),Z5285,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5665 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2382 126),Z6424,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,(R (R Z7529 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5378 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1581,(R (R Z5758 u43 43) u107 107),Z1581,Z1581⟩,⟨Z2623,Z6713,Z2623,Z2623⟩,⟨(R Z4299 u117 117),(R Z7796 u116 116),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5464 u43 43) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u100 100),(R Z5853 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6853,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,Z4642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32192 ok32192)
