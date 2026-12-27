import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36619 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567060045848) (lf 7674755344256643710998) (lf 90117)) (node (lf 94569074278532) (lf 109962706092076) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1130494775867523092) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696963176) (lf 936838887815544840) (lf 24696963176) (lf 24696963176))) (node (node (lf 1663115) (lf 9060384820) (lf 8560181050895361425440) (lf 1663115)) (node (lf 106114751766673) (lf 8412634134196832010298) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 1130507970812559392) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25502367860) (lf 666609712409772044) (lf 25502367860) (lf 25502367860))) (node (node (lf 46732801155093) (lf 1117015861950873696) (lf 1044953871946678310) (lf 46732801155093)) (node (lf 1432179870104141854) (lf 126457528238156) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 123160269275294) (lf 134703731834954) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277083) (lf 7231799298206673846292) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 126450682986520) (lf 972891881875308612) (lf 2080595991)) (node (lf 1026932878649892996) (lf 137998641561608) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608643271) (lf 76967558873096) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457357) (lf 7453367392674450538516) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335431) (lf 125353386082328) (lf 96768029392922) (lf 1335431)) (node (lf 162734700544008) (lf 136350985551916) (lf 162734700544008) (lf 162734700544008)) (node (lf 130306155323533) (lf 1130525562193559572) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 891806189405683720) (lf 2007251) (lf 2007251))) (node (node (lf 7526974222789667537028) (lf 102260219002891) (lf 855780697230000164) (lf 7526974222789667537028)) (node (lf 1387172460461703188) (lf 1008908578226700346) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1531287650685190164) (lf 1103486373316771876) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17249018081) (lf 792716007184711692) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256777031044749778950) (lf 868363) (lf 122058140155998) (lf 10256777031044749778950)) (node (lf 106115691323553) (lf 868436) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 138002669437008) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408169) (lf 1071938082556821524) (lf 3408169) (lf 3408169))) (node (node (lf 53328528777233) (lf 16643981336) (lf 53328528777233) (lf 53328528777233)) (node (lf 1646665) (lf 16845832200) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 96766955520008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244383) (lf 1071975468502990868) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630618117) (lf 85771235786780) (lf 1044942872669356058) (lf 4630618117)) (node (lf 1417261) (lf 13690830900) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1130511268676403222) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 14497021960) (lf 958517) (lf 958517))) (node (node (lf 1302663) (lf 12885426187) (lf 8560172045895129923620) (lf 1302663)) (node (lf 855785096216887446) (lf 123158187999296) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1794139) (lf 138001058676774) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 792721504742932492) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 94561490010136) (lf 1044957171152650334) (lf 50031738707987)) (node (lf 5033730115) (lf 123159932829786) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1130512371275055172) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 7305649324896429572116) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453079196) (lf 837755298235498524) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128106595147973) (lf 666609718516678668) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 891795194289242120) (lf 8121032777) (lf 8121032777)) (node (lf 3457387) (lf 7231862349700968775702) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 94563637493771) (lf 882802294725836832) (lf 1237127)) (node (lf 103915728511117) (lf 123152416636980) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 138001863180314) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775325369) (lf 1071965570347876360) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14027202705) (lf 1106004) (lf 855785095410728998) (lf 14027202705)) (node (lf 9224227824150620029098) (lf 119860189937736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 1130511270018580522) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 7453250294686092181516) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682645) (lf 105558753935384) (lf 1044946176573243466) (lf 121506840682645)) (node (lf 55531042054213) (lf 15301689444) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132901) (lf 1130517869235929162) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 972870987932844052) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 1130512367516958732) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355992207350703931434) (lf 738678302235164680) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3506553) (lf 1044931880640380950) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 102263641554968) (lf 1071975468637208598) (lf 548875)) (node (lf 1026915284114751620) (lf 11543412780) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 101165002874900) (lf 121510062301387) (lf 121510062301387)) (node (lf 974947) (lf 765703198936973320) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 123154362794036) (lf 8560289137286418513952) (lf 42334217805837)) (node (lf 105564995944592) (lf 102260353433658) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839167571) (lf 1130517866417356832) (lf 5839167571) (lf 5839167571)) (node (lf 2056381) (lf 6272559594774731063308) (lf 2056381) (lf 2056381))) (node (node (lf 83418980732527781374738436) (lf 15033524320) (lf 891809494651682858) (lf 83418980732527781374738436)) (node (lf 12953575583) (lf 125351037157460) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818512) (lf 16443441328) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490077) (lf 8191029990041315360788) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 123151745466392) (lf 8560289157077627813956) (lf 6375596055)) (node (lf 56630687883331) (lf 137998775795720) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 101164465094664) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 8560172037099036901396) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 136348770959384) (lf 882796790993436698) (lf 1597579)) (node (lf 58827831877675) (lf 12482723892) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 137998775828502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 1044928579017981960) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 1116994971229945914) (lf 936845490522816548) (lf 253969)) (node (lf 12416606375) (lf 1035930175990972474) (lf 12416606375) (lf 12416606375)) (node (lf 65427317907527) (lf 1130512369127571492) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 8559964867118130970636) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 774704900767711256) (lf 891820490170613828) (lf 18143619768341)) (node (lf 106115557171361) (lf 1117012562409111638) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 138003608961118) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260715) (lf 792721505279803412) (lf 3260715) (lf 3260715))) (node (node (lf 87046200935750735069642768) (lf 8264916049926136627228) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729796874311) (lf 138001997414408) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 891794094777597960) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 936831191234068502) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 1026906486007955484) (lf 828752502127362080) (lf 10000375941)) (node (lf 164929764409356) (lf 126450682986548) (lf 164929764409356) (lf 164929764409356)) (node (lf 14027448523) (lf 1130517865746268182) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 118760006991880) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1026930675263766600) (lf 972891879727824932) (lf 1187857)) (node (lf 1107989974287171734) (lf 126456722931776) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12765696389844703002698) (lf 1130512369261789222) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260681) (lf 7453205258689818394636) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 1026915279751708696) (lf 909834889216999492) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 1117012562409242714) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 138003206406212) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 8560027921910960783380) (lf 3211583) (lf 3211583))) (node (node (lf 1335331) (lf 8486367050803601473564) (lf 1335331) (lf 1335331)) (node (lf 119311039013061) (lf 1130485979237498892) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608659657) (lf 999881586956746760) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457393) (lf 828753600967917590) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4899020805) (lf 1035922481624170540) (lf 1044931881311469600) (lf 4899020805)) (node (lf 6936768500368374268044) (lf 15301640244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416017) (lf 16846094362) (lf 5436416017) (lf 5436416017)) (node (lf 136904835801273) (lf 1044946171204288520) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812111379) (lf 125353386082390) (lf 936849888703545382) (lf 1812111379)) (node (lf 1126004372998078634) (lf 13422641224) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 138003206193194) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 936845488912203788) (lf 3227925) (lf 3227925))) (node (node (lf 121506572181645) (lf 12885426200) (lf 122060287705182) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 16845283354) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 118761215451216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 118759068172308) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 10469851164) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1130525561656688652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307430383788) (lf 882793492458504200) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375485) (lf 118759605059606) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922904) (lf 765699900402040858) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 9150566939844758159404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 1103489670777962516) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007699) (lf 936839987327189000) (lf 1007699) (lf 1007699))) (node (node (lf 81000834017453136398098442) (lf 136348770959412) (lf 7305658340891777351716) (lf 81000834017453136398098442)) (node (lf 3557187619) (lf 12482936890) (lf 3557187619) (lf 3557187619)) (node (lf 6107586579) (lf 1130534359092019232) (lf 6107586579) (lf 6107586579)) (node (lf 2105533) (lf 7231790286609372577804) (lf 2105533) (lf 2105533))) (node (node (lf 10000416900) (lf 15301927012) (lf 1044931881982558250) (lf 10000416900)) (node (lf 21475369022) (lf 14630469716) (lf 21475369022) (lf 21475369022)) (node (lf 123710025212113) (lf 138004279984232) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 747678904554307604) (lf 3244321) (lf 3244321))) (node (node (lf 14966595743) (lf 14630469656) (lf 8560226107782356140102) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 134701180551176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 936825693675814920) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 8560181044298291658772) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 85770967089180) (lf 1071947978161569818) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 12885426228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 1130493676490096662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056371) (lf 114361021104136) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 12483387450) (lf 891813892295540772) (lf 647215)) (node (lf 12416508055) (lf 109964048269376) (lf 12416508055) (lf 12416508055)) (node (lf 12618104422856248672278) (lf 1103509463061299236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 101164465209356) (lf 3227907) (lf 3227907))) (node (node (lf 1261025489527685140) (lf 85767544340504) (lf 1044942877501489220) (lf 1261025489527685140)) (node (lf 141300197695649) (lf 15033172054) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005126304) (lf 1130511271360757822) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522861) (lf 7453205263087864905748) (lf 3522861) (lf 3522861))) (node (node (lf 123705863954589) (lf 864776894657495068) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120437257) (lf 14496522248) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274569) (lf 999880487445102600) (lf 7047274569) (lf 7047274569)) (node (lf 3375461) (lf 7231844335302459260950) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 10469212171) (lf 8560027928508030550048) (lf 13221666949)) (node (lf 97318390292621) (lf 123151745466420) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1130534358420930582) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 118760409694216) (lf 2040055) (lf 2040055))) (node (node (lf 2214731785) (lf 1035940073810214988) (lf 792727004045983782) (lf 2214731785)) (node (lf 1531963) (lf 112163608428616) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 1130525563401519142) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 8560027917512914272268) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 123151745187864) (lf 1044942878038360132) (lf 15944730714125)) (node (lf 14161600707) (lf 125359358771296) (lf 14161600707) (lf 14161600707)) (node (lf 13134604255219359170628) (lf 1130514570432561222) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3350935) (lf 7305658332095684329492) (lf 3350935) (lf 3350935))) (node (node (lf 3422871587) (lf 9150503880653881835548) (lf 3422871587) (lf 3422871587)) (node (lf 972891882211819716) (lf 747674511809495052) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 128108541542600) (lf 93461307146248) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359091) (lf 8191102048734865047574) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760533807327459983364) (lf 11543085067) (lf 999900283084193824) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 16643981364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 1103472079396962336) (lf 123709085573321) (lf 123709085573321)) (node (lf 9187586568371679461560) (lf 1071971067906097160) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013707411) (lf 704523) (lf 1071957877524906022) (lf 12013707411)) (node (lf 12953559213) (lf 13690896460) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393488019486) (lf 16443179184) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277079) (lf 891813890684928012) (lf 3277079) (lf 3277079))) (node (node (lf 990895282853224588) (lf 13422362648) (lf 1071978769453793374) (lf 990895282853224588)) (node (lf 112713432342661) (lf 16845766773) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 134705745428584) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 909828289731313684) (lf 3408201) (lf 3408201))) (node (node (lf 55528894275619) (lf 94563637559340) (lf 55528894275619) (lf 55528894275619)) (node (lf 8043708269824413548682) (lf 134700106727444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833839) (lf 999887084514967560) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473789) (lf 7305793441184017317910) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 9328820248) (lf 891800691847462938) (lf 1335429)) (node (lf 7046750245) (lf 125355869110316) (lf 7046750245) (lf 7046750245)) (node (lf 121510062301381) (lf 1130514567077117972) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 1071947978161569800) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 864793387331960843) (lf 8781397866791225835556) (lf 112710479093893)) (node (lf 1466515) (lf 8486484160886587736122) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 96768030105636) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 972858892767887372) (lf 1941725) (lf 1941725))) (node (node (lf 17044108140563) (lf 15436144742) (lf 108864000622662) (lf 17044108140563)) (node (lf 106115691421873) (lf 1117018059967332436) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025113761) (lf 134703329247300) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 891794094777647124) (lf 3227943) (lf 3227943))) (node (node (lf 999903581619609750) (lf 1035953265466703896) (lf 1044953874765250640) (lf 999903581619609750)) (node (lf 8486430125394151096454) (lf 16443113480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 81365605449736) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 8191291198819703324692) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 837755301926486044) (lf 108863999754266) (lf 2483101701)) (node (lf 94569476931722) (lf 13422362676) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 134702523662358) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 107764488110088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 105558888153099) (lf 1044936279626416164) (lf 1302673)) (node (lf 12819259543) (lf 12885590080) (lf 12819259543) (lf 12819259543)) (node (lf 16644833497) (lf 138000521805862) (lf 16644833497) (lf 16644833497)) (node (lf 3318163) (lf 118756651253772) (lf 3318163) (lf 3318163))) (node (node (lf 32437539397651) (lf 1026906483658555416) (lf 118761215885392) (lf 32437539397651)) (node (lf 9445602264933595480224) (lf 15435874390) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040483) (lf 138003206357054) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 8560009907512451268628) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454621) (lf 1026906483658752028) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101532530700077023240) (lf 134705744510984) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 860261) (lf 720658405899026440) (lf 860261) (lf 860261)) (node (lf 3506533) (lf 8191075027137100775446) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 837764098019508268) (lf 7674593220167616217120) (lf 73735)) (node (lf 130303739125901) (lf 119853881704500) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 138000118136858) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 936857579513495560) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456909) (lf 123154362794068) (lf 936845490657034278) (lf 11879456909)) (node (lf 32439015923739) (lf 13422461000) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820241098) (lf 134701986955306) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162383) (lf 7010510422517748121612) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635340) (lf 426008) (lf 999907981276201030) (lf 1279039888305635340)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (node (lf 13134604255219358924836) (lf 138003206422598) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3506497) (lf 8191102047635353419796) (lf 3506497) (lf 3506497))) (node (node (lf 11208532131) (lf 1035913683047972892) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766045380) (lf 138000521592844) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 61030076801067) (lf 114354578210824) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408249) (lf 882802294054748182) (lf 3408249) (lf 3408249)))) (node (node (node (lf 352267) (lf 102263909990452) (lf 7305793446681575456800) (lf 352267)) (node (lf 7449468971) (lf 8043681238323460374586) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 138000521756704) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007707) (lf 1044957166320730120) (lf 1007707) (lf 1007707))) (node (node (lf 945853788350218387) (lf 14630838362) (lf 7674737338654227218470) (lf 945853788350218387)) (node (lf 35738356244527) (lf 119860458373196) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269373646) (lf 134703329181764) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522841) (lf 6051207677487115059220) (lf 3522841) (lf 3522841))) (node (node (lf 2214846491) (lf 13690830872) (lf 972886384317087812) (lf 2214846491)) (node (lf 918844288368394372) (lf 137998104625160) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808365639) (lf 1103512766159634536) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244363) (lf 1044936278552674324) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 8412553061706957799468) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 720657312494387220) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958094) (lf 96768029392904) (lf 1958094) (lf 1958094)) (node (lf 9059893259) (lf 8560172038198548529174) (lf 9059893259) (lf 9059893259)))))) (node (node (node (node (node (lf 155653) (lf 94560952975371) (lf 972888580253368342) (lf 155653)) (node (lf 125355869642914) (lf 9150503889449974857772) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 1130496974890811412) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337872) (lf 118758261948424) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1155085) (lf 9328820276) (lf 972891879459389472) (lf 1155085)) (node (lf 105564995944592) (lf 918836585679126586) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 1130511269347491872) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105595) (lf 5903624713299868942348) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 1117015862219309152) (lf 8781695105466144456742) (lf 46732801187861)) (node (lf 1432179320012783646) (lf 1117004865827848268) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122610177917086) (lf 138002266718282) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293467) (lf 7305586274501646270484) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 7114227736) (lf 8191291225207982391364) (lf 4228112411)) (node (lf 1630279) (lf 82471224000520) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 720652908340805640) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178833) (lf 7674728321559367811092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 126452897726488) (lf 936838887815544858) (lf 1597575)) (node (lf 162734700527624) (lf 1008908577555300404) (lf 162734700527624) (lf 162734700527624)) (node (lf 121509793800333) (lf 1103509461987557396) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 936842186350477320) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 102263910203450) (lf 882802294994272292) (lf 7527046280383705464964)) (node (lf 11363716796102272647188) (lf 123157785346106) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232641470535) (lf 1130507971080994852) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018049) (lf 7231799293808627335180) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256777031044682629126) (lf 16644104312) (lf 127555698294888) (lf 10256777031044682629126)) (node (lf 141300197744817) (lf 16643981396) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 16443441336) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457321) (lf 6051252713483388846100) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293661) (lf 774704901304713244) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 138001460477960) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 101165002031112) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277151) (lf 8560289130689348747284) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 85770967367708) (lf 1044943972181000218) (lf 2483200005)) (node (lf 24741897609229) (lf 5772050484) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1103490770423824406) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 122058139484168) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 109960223162440) (lf 972886382169604132) (lf 1695879)) (node (lf 1107989974287270054) (lf 8486529200181396406336) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232909905947) (lf 1130507971215212582) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 828750301761896460) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 864785690750451736) (lf 936853188446388286) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 125358956118106) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1103496271069052996) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 7674584206371291693076) (lf 3473723) (lf 3473723))) (node (node (lf 8265006124671624773776) (lf 9150422815860589019164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119311039013063) (lf 1103463281961631756) (lf 119311039013063) (lf 119311039013063)) (node (lf 991337) (lf 909809593067159560) (lf 991337) (lf 991337)) (node (lf 3285391) (lf 7674584207470803320854) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 94567328809004) (lf 891809493980594208) (lf 1368199)) (node (lf 130304007577741) (lf 1117015860944044084) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448841) (lf 138001997414426) (lf 5436448841) (lf 5436448841)) (node (lf 141303956185305) (lf 936859778536783880) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 936845490254913676) (lf 688139) (lf 882806693175001126) (lf 936845490254913676)) (node (lf 1126004373065261234) (lf 123158724870216) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101305037) (lf 1130512369530224682) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 101166882062348) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638221) (lf 1026926274868150296) (lf 118761215950928) (lf 103914654638221)) (node (lf 46734143692805) (lf 136354743648356) (lf 46734143692805) (lf 46734143692805)) (node (lf 128108474179749) (lf 138003206455370) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 101166882127892) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 123155772080156) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1130514566540247052) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 747685501624123400) (lf 15906676941) (lf 15906676941)) (node (lf 3539321) (lf 882806692101259286) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 102258473893899) (lf 8560289131788860375062) (lf 286739)) (node (lf 125355869642884) (lf 1026915279752052780) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323595) (lf 138001058529300) (lf 130306155323595) (lf 130306155323595)) (node (lf 974931) (lf 96768163627016) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 123154631229492) (lf 6272640672762163413028) (lf 80999653353768227677749252)) (node (lf 12886352016) (lf 1026922976333430842) (lf 12886352016) (lf 12886352016)) (node (lf 6107603027) (lf 134704671227936) (lf 6107603027) (lf 6107603027)) (node (lf 2105589) (lf 792714907673067532) (lf 2105589) (lf 2105589))) (node (node (lf 85771907383428) (lf 125353654567012) (lf 909823893161197610) (lf 85771907383428)) (node (lf 12819325087) (lf 136347495612500) (lf 12819325087) (lf 12819325087)) (node (lf 193520556818464) (lf 14496956539) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522845) (lf 8559964871516177481748) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 125351037157400) (lf 8560199086184591867974) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 16844537864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 882782497342062600) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391829) (lf 7674737328758622568468) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 1105944) (lf 891803990382395418) (lf 1335443)) (node (lf 58827831894059) (lf 918839882200645684) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707800064226900869260) (lf 1103469879702585366) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 12349472776) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 1116994971498381370) (lf 118759068303396) (lf 385041)) (node (lf 12416606359) (lf 126456320278586) (lf 12416606359) (lf 12416606359)) (node (lf 52232641372183) (lf 1130514568150859812) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 738667307118837772) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 85765396856856) (lf 936856486444400708) (lf 13745439023113)) (node (lf 106115557105825) (lf 14630469718) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746397716005191888) (lf 134705745166440) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309867) (lf 828750302298767380) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919820304) (lf 8412490002516081475612) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453641) (lf 138002265882632) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 909808493555515400) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 6125039690877872898070) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 1116978478555529244) (lf 7305649331493499338784) (lf 11074117765)) (node (lf 1351104630041640972) (lf 136347495596084) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 134704671146006) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 891820483057057800) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 1035937874786959432) (lf 8560226089090658467876) (lf 1140957193)) (node (lf 1107989973884518550) (lf 12885770304) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12765696389844703002650) (lf 1130514568285077542) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326217) (lf 972865489837752332) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 11543085080) (lf 936856486981271620) (lf 1286173)) (node (lf 14161584323) (lf 14630600794) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 1130525565414785092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244351) (lf 6272640663966070390804) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 105563585773596) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035269) (lf 137998104739852) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 1044917583901540360) (lf 136904835915977) (lf 136904835915977)) (node (lf 3482023) (lf 7231871356900223533078) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1677860873) (lf 94567328989228) (lf 882806692772347936) (lf 1677860873)) (node (lf 8707709976289488486564) (lf 15435874356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 138003608223770) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445854497302812360920) (lf 118761215098888) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812127763) (lf 125353654517846) (lf 118759605190694) (lf 1812127763)) (node (lf 12953559227) (lf 136352864600136) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 1130525563669954602) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 118759068106764) (lf 3162391) (lf 3162391))) (node (node (lf 846764701413179532) (lf 918844280247222296) (lf 127557845844072) (lf 846764701413179532)) (node (lf 125907571876035) (lf 137999447662624) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003056068993060733092) (lf 1130525566220091472) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260743) (lf 1044931880506163220) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 136349911810076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 1130534357749841932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 891800691847462920) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 999900282413105174) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 109960223064088) (lf 96767760924698) (lf 1106053)) (node (lf 15503515811) (lf 8412724198492798189612) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 1130511268542185492) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007667) (lf 118758396182536) (lf 1007667) (lf 1007667))) (node (node (lf 95118293082253) (lf 1105972) (lf 7453232293481722200100) (lf 95118293082253)) (node (lf 3557187603) (lf 1008908577555529786) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 1130494776941264932) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 7305577262904345001996) (lf 2007277) (lf 2007277))) (node (node (lf 85771907383428) (lf 15301640203) (lf 936849888971980842) (lf 85771907383428)) (node (lf 175926223028256) (lf 1117015860944044116) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179345) (lf 134706147754094) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 765693303332225044) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 1026943867054456856) (lf 1044953874094161990) (lf 12819095703)) (node (lf 127007083520195) (lf 137999715434504) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526567) (lf 118756651139080) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539285) (lf 7674755343157132083220) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 85765396856843) (lf 936842186350477338) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 918844280247222324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1130494776001740822) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 14496956424) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 900825487650652224) (lf 936849888569327652) (lf 81605370723245044590002182)) (node (lf 16577405095) (lf 8265060184905422045248) (lf 16577405095) (lf 16577405095)) (node (lf 136904298930377) (lf 1130534359360454692) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 882782497342177292) (lf 3252619) (lf 3252619))) (node (node (lf 1261021641035644936) (lf 85767678558232) (lf 936857585956028486) (lf 1261021641035644936)) (node (lf 141300197630113) (lf 125351439925334) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397715736690848) (lf 1130512370872401982) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375413) (lf 7674566191972782178324) (lf 3375413) (lf 3375413))) (node (node (lf 123708011454623) (lf 85767544537116) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259970569) (lf 16846094344) (lf 57729259970569) (lf 57729259970569)) (node (lf 860263) (lf 1044916484389896200) (lf 860263) (lf 860263)) (node (lf 3391845) (lf 7305631311597431685142) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 94561490010123) (lf 792724804620042272) (lf 13221798021)) (node (lf 130304007577771) (lf 125351037157428) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 137999446966298) (lf 14966972619) (lf 14966972619)) (node (lf 2023655) (lf 999906875724562440) (lf 2023655) (lf 2023655))) (node (node (lf 5435957257) (lf 13690830855) (lf 828755801064947750) (lf 5435957257)) (node (lf 34638576115755) (lf 1008916274136907848) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029675210) (lf 1103509463195516966) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 6272640659568023879692) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 125351036878872) (lf 909835988728627270) (lf 18143888187405)) (node (lf 15235342531) (lf 1035951066711900256) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219359170596) (lf 1130517868967493702) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3408193) (lf 7453232284685629177876) (lf 3408193) (lf 3408193))) (node (node (lf 6644097059) (lf 112160655638556) (lf 6644097059) (lf 6644097059)) (node (lf 1044949476249747652) (lf 1130494775330652172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093896) (lf 12348243976) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424627) (lf 792727002972241942) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1138699) (lf 11543863340) (lf 1044936279357980704) (lf 1138699)) (node (lf 8707709976289488437388) (lf 8486367067296275890234) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 1130493677161185312) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445854496202495295672) (lf 122060286967816) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161191059) (lf 1035947770391609434) (lf 7305793449980110340134) (lf 14161191059)) (node (lf 12953559197) (lf 1026932871938097228) (lf 12953559197) (lf 12953559197)) (node (lf 12913148743045081579550) (lf 16845832368) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326231) (lf 909828289194442764) (lf 3326231) (lf 3326231))) (node (node (lf 990895282651824268) (lf 112155823800344) (lf 1071984267011932264) (lf 990895282651824268)) (node (lf 125907571875973) (lf 16443113595) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 130856380227694) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457353) (lf 936849887495585812) (lf 3457353) (lf 3457353))) (node (node (lf 3557138469) (lf 1008900880973856812) (lf 3557138469) (lf 3557138469)) (node (lf 927853687049044106) (lf 81372115058708) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902862) (lf 1044923081459761160) (lf 16040902862) (lf 16040902862)) (node (lf 3506557) (lf 7453367393773962166294) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 9060401176) (lf 909815090625380378) (lf 1597573)) (node (lf 7046750217) (lf 126455380754476) (lf 7046750217) (lf 7046750217)) (node (lf 130306155323589) (lf 1130517865612050452) (lf 130306155323589) (lf 130306155323589)) (node (lf 111830139851395718072385586) (lf 96768432095240) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552835717) (lf 864793392365174842) (lf 792727003911766052) (lf 112711552835717)) (node (lf 12550824099) (lf 981886980462428218) (lf 12550824099) (lf 12550824099)) (node (lf 1531287650685304900) (lf 138000521789476) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1941693) (lf 8191020978444014092300) (lf 1941693) (lf 1941693))) (node (node (lf 47830836387863) (lf 15435874315) (lf 111063023878218) (lf 47830836387863)) (node (lf 106115691421857) (lf 15301640276) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345490593) (lf 134703463465030) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260711) (lf 936830091722440724) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 15301640216) (lf 8560289163674697580624) (lf 1318945)) (node (lf 1035937878814244998) (lf 16845766664) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 720657306387382280) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 8560226080294565445652) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 864776894657298443) (lf 114361557975066) (lf 4630585349)) (node (lf 102266125508746) (lf 112155958018100) (lf 102266125508746) (lf 102266125508746)) (node (lf 7449747535) (lf 138001058545686) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 108863999754248) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 105562445103168) (lf 7674701308757696561188) (lf 1695889)) (node (lf 12013854871) (lf 12885606464) (lf 12013854871) (lf 12013854871)) (node (lf 16644776136) (lf 101166210785318) (lf 16644776136) (lf 16644776136)) (node (lf 3350935) (lf 999876089398640652) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 1035913683047514136) (lf 1044949474571255888) (lf 50029725442067)) (node (lf 9445602263833815416992) (lf 868438) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181475939) (lf 1130525565012131902) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 8781370836397368541204) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454609) (lf 1035913683047710748) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101532530700077006856) (lf 127551604064264) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500738633) (lf 96767089754120) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 8560009908611962896406) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 864785690750451723) (lf 972868789714862112) (lf 188423)) (node (lf 103915728511141) (lf 1117012562409111604) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 16845766682) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 118760543928328) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14026940557) (lf 126452897726548) (lf 118759068319782) (lf 14026940557)) (node (lf 11585104751532957909018) (lf 1026930672914841672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1126021967331868874) (lf 138000521838634) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211535) (lf 7305658327697637818380) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 102260219002904) (lf 1044943977549987910) (lf 1279038238836817932)) (node (lf 46734143692867) (lf 1035953265735155812) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474425541) (lf 1130525565549002822) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522881) (lf 8560036929110215540756) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 1116978477548601372) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 138001058463756) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 14495727624) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 936845489583292438) (lf 3424633) (lf 3424633)))) (node (node (node (lf 614411) (lf 105557411659787) (lf 8560172043696106668064) (lf 614411)) (node (lf 4228243495) (lf 8486403096093294919738) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 134702523744288) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007675) (lf 1071978764487606280) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 14630469643) (lf 972886382303821862) (lf 1220629)) (node (lf 35738356244511) (lf 123158993305676) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008928926708908190) (lf 138001864065092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 6272568606372032331796) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 119852807913496) (lf 8560181070686570725444) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 81371712356360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65428391780423) (lf 1130534363923857512) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260747) (lf 7674701299961603538964) (lf 3260747) (lf 3260747))) (node (node (lf 55528357404677) (lf 9150422824656682041388) (lf 55528357404677) (lf 55528357404677)) (node (lf 1679437) (lf 1130491477332590612) (lf 1679437) (lf 1679437)) (node (lf 16040902862) (lf 101166075904008) (lf 16040902862) (lf 16040902862)) (node (lf 112159246352395) (lf 7674737329858134196246) (lf 112159246352395) (lf 112159246352395)))))) (node (node (node (node (node (lf 548869) (lf 9060122648) (lf 972891878788300822) (lf 548869)) (node (lf 1026915284114751620) (lf 112161729380396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104460) (lf 96766956363796) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 24696914000) (lf 1044925280483049480) (lf 24696914000) (lf 24696914000))) (node (node (lf 42333143965709) (lf 9060401204) (lf 8560226086891635212320) (lf 42333143965709)) (node (lf 12886352044) (lf 9150503897146556252218) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229187940496) (lf 1130512368859136032) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056429) (lf 6051198665889813790732) (lf 2056429) (lf 2056429))) (node (node (lf 46732801122309) (lf 15033491552) (lf 101166882308138) (lf 46732801122309)) (node (lf 12953575611) (lf 13691076684) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 134704134488144) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 7674521155976508391444) (lf 3326235) (lf 3326235))) (node (node (lf 6375596059) (lf 136347495596056) (lf 8560226106682844512324) (lf 6375596059)) (node (lf 47834058006599) (lf 134700240912392) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726957799) (lf 747674506507681800) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211601) (lf 972885281584218132) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 9060565016) (lf 765703198936973338) (lf 1204363)) (node (lf 1400875) (lf 1035930175722176564) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1130531059751780372) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 118758664650760) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980976582794) (lf 102263910219834) (lf 891809494249029668) (lf 7527046286980976582794)) (node (lf 1387172460461588500) (lf 9150611983537613340730) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232641470487) (lf 1130511269615927332) (lf 52232641470487) (lf 52232641470487)) (node (lf 17248821441) (lf 7453160222693544607756) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671546515) (lf 16643981323) (lf 130854233178222) (lf 10671546515)) (node (lf 141300197744801) (lf 1008926169741606998) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709622460577) (lf 14497022075) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195179) (lf 6125039689778361270292) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 7084324429206577840156) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259987013) (lf 138001863180296) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076843046387410583718) (lf 855765297221763080) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3318163) (lf 747680004065935382) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 85771235803164) (lf 1044949469739221018) (lf 4630683653)) (node (lf 1351104630041640972) (lf 119852807913524) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 1130512368188047382) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 127555697704968) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 109960223178824) (lf 8560181053094384680996) (lf 1695903)) (node (lf 1107989974287270038) (lf 125357211287616) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909840411) (lf 1130511269750145062) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7231844329804901122060) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 94563637493784) (lf 1044939579503476798) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 1035947768177016922) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 1130517868833275972) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 972867689397911572) (lf 3506491) (lf 3506491))) (node (node (lf 1008911880453079184) (lf 102265050841116) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035271) (lf 666609718919331852) (lf 128107132035271) (lf 128107132035271)) (node (lf 860233) (lf 936831191234035720) (lf 860233) (lf 860233)) (node (lf 3408241) (lf 972867689532129302) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1630343) (lf 94567060389932) (lf 936845490254381088) (lf 1630343)) (node (lf 103915460010125) (lf 15033172020) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 138002265882650) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185273) (lf 118760812396552) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 119855827861590) (lf 891813892429758502) (lf 1204243)) (node (lf 1126004373065261226) (lf 9150611991234194735176) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 15101304989) (lf 1130514568553513002) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 882802293383659532) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682637) (lf 1035933474257109016) (lf 999913478834339920) (lf 121506840682637)) (node (lf 55531042086981) (lf 136354877866086) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 1130525565817438282) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 891809493175287828) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 9150611967044938924060) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 1130517865075179532) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 96767760924680) (lf 15906676909) (lf 15906676909)) (node (lf 3187075) (lf 891813891356016662) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 102263909990424) (lf 738678302235164698) (lf 548883)) (node (lf 1368103) (lf 11543429164) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 1103486372243030036) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 101166210138120) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 126452897726516) (lf 792724804888477732) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 102261695610938) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1130525562998865952) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 828743704692031500) (lf 2105581) (lf 2105581))) (node (node (lf 85771907383428) (lf 1117018060974129252) (lf 936845490925469738) (lf 85771907383428)) (node (lf 105565935583390) (lf 704596) (lf 105565935583390) (lf 105565935583390)) (node (lf 193520556703776) (lf 138003608895582) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178785) (lf 720657306387431444) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 704536) (lf 972891882009526342) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 134700912082952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 891789696731021320) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424597) (lf 972886381095862292) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 774704906874748956) (lf 909818389160312858) (lf 1597587)) (node (lf 58827831861283) (lf 1026926274868150324) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898132620) (lf 1130491477466808342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056419) (lf 104465416306696) (lf 2056419) (lf 2056419))) (node (node (lf 647185) (lf 12483354682) (lf 1044931881579905060) (lf 647185)) (node (lf 12819308711) (lf 12483117114) (lf 12819308711) (lf 12819308711)) (node (lf 65427317907479) (lf 1130517866685792292) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195139) (lf 747674506507796492) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 837755296490422296) (lf 118760410579012) (lf 18143619768329)) (node (lf 106115288670369) (lf 1026943867054456918) (lf 106115288670369) (lf 106115288670369)) (node (lf 8302034753247350751392) (lf 138004280049768) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391789) (lf 7231844334202947633172) (lf 3391789) (lf 3391789))) (node (node (lf 87046201075363972919787536) (lf 9150359765465805717532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259986953) (lf 138002668584968) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274597) (lf 936830091722391560) (lf 7047274597) (lf 7047274597)) (node (lf 3490145) (lf 792721505414021142) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 1116978478823964700) (lf 7674584212968361459744) (lf 13221601413)) (node (lf 164929764360204) (lf 688180) (lf 164929764360204) (lf 164929764360204)) (node (lf 14966989007) (lf 1130525562327777302) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 909834881834975240) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731789) (lf 109960223342664) (lf 1044953871812460580) (lf 2214731789)) (node (lf 16711688377) (lf 136352327729216) (lf 16711688377) (lf 16711688377)) (node (lf 12765696389844702937114) (lf 1130517866820010022) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178765) (lf 792723703766220812) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 5637570584) (lf 118760410644548) (lf 18143888236565)) (node (lf 15235326147) (lf 136354072559706) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130531062973005892) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 792724803814735892) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 109961632350236) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906181) (lf 1130491476795719692) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 87963077918728) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506545) (lf 7674593214670058078230) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4899086345) (lf 1116987273641295879) (lf 891813892027105312) (lf 4899086345)) (node (lf 8707655931444491223180) (lf 136347495776308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858317001) (lf 138004279394330) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445854497302812360888) (lf 999913472794427400) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570256915) (lf 136348502523990) (lf 999900283486847014) (lf 5570256915)) (node (lf 12685107373) (lf 1026932871938080844) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 1130531061228175402) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 1044931879969292300) (lf 3211543) (lf 3211543))) (node (node (lf 990879889489035404) (lf 109956800512024) (lf 130856380727406) (lf 990879889489035404)) (node (lf 125907840311491) (lf 137999850315814) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 1130534362313244752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 882806691967041556) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 837764092583641132) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1103464382010146836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960551) (lf 936836688792256520) (lf 7449960551) (lf 7449960551)) (node (lf 3416479) (lf 1044936278686892054) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 112159246352408) (lf 101165807435802) (lf 1138821)) (node (lf 126455045701766) (lf 123156845821996) (lf 126455045701766) (lf 126455045701766)) (node (lf 121509793849485) (lf 1103490770289606676) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 999890383049900040) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 425995) (lf 7674593222366639472676) (lf 112710479126669)) (node (lf 1532083) (lf 12482953274) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 1130496975964553252) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 7453151215494289850380) (lf 2007261) (lf 2007261))) (node (node (lf 10470203524) (lf 15301959780) (lf 1044936280029069354) (lf 10470203524)) (node (lf 175926223028256) (lf 15033172052) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179297) (lf 138004682637422) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326241) (lf 101165002080276) (lf 3326241) (lf 3326241))) (node (node (lf 14966579351) (lf 1035951066443415576) (lf 8560289158177139441734) (lf 14966579351)) (node (lf 127007486189767) (lf 137999849668616) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 1044912086343319560) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 972888580119150612) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 85771235524636) (lf 114361021104154) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 109956800512052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1130496975025029142) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 122057602613256) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 105558753935371) (lf 118759605174308) (lf 1187979)) (node (lf 16577405079) (lf 8486421113790339317824) (lf 16577405079) (lf 16577405079)) (node (lf 136354476007624) (lf 1130496976098770982) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260675) (lf 891789696731136012) (lf 3260675) (lf 3260675))) (node (node (lf 1261025489527668744) (lf 981870486713761816) (lf 118760544796742) (lf 1261025489527668744)) (node (lf 9445602264933595545776) (lf 1117018059967332438) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746396616225063072) (lf 1130514569895690302) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3391797) (lf 972865490374623252) (lf 3391797) (lf 3391797))) (node (node (lf 106113677893777) (lf 981870486713958428) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729796874249) (lf 138003608223752) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032805) (lf 1071938082556772360) (lf 8121032805) (lf 8121032805)) (node (lf 3424613) (lf 7674566193072293806102) (lf 3424613) (lf 3424613)))) (node (node (node (lf 882795696851353733) (lf 94567328546860) (lf 828753601639006240) (lf 882795696851353733)) (node (lf 95119232770189) (lf 136347495612468) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 137999715434522) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 1044942872669356040) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 13690830859) (lf 101166882275366) (lf 5436088337)) (node (lf 34638576115739) (lf 1026930672914825288) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126021967399051474) (lf 1130531060959739942) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293453) (lf 792724803277864972) (lf 3293453) (lf 3293453))) (node (node (lf 10477894764999764770828) (lf 126450682724376) (lf 936857586492899398) (lf 10477894764999764770828)) (node (lf 14161633475) (lf 126458870415456) (lf 14161633475) (lf 14161633475)) (node (lf 107598678058756990325784612) (lf 134704671539270) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440961) (lf 7674593213570546450452) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 981870486714220572) (lf 3422904355) (lf 3422904355)) (node (lf 1044953874296258756) (lf 1130496974353940492) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136355080077512) (lf 107756703137800) (lf 136355080077512) (lf 136355080077512)) (node (lf 3252619) (lf 972870988067061782) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 102263641554996) (lf 1071957877122252832) (lf 106507)) (node (lf 3154468903) (lf 7527172404258653405242) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 1130494776672829472) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056315) (lf 127557845188616) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 119856096428122) (lf 7674728331454972461094) (lf 12013723795)) (node (lf 12684992669) (lf 13690912844) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 134702926528574) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408153) (lf 936849886958714892) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615890572) (lf 1026932871938015256) (lf 8191237178713918963774) (lf 8117414157133615890572)) (node (lf 125907840311429) (lf 16443179131) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 138004682965102) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 118759605043220) (lf 3162443) (lf 3162443))) (node (node (lf 6778363941) (lf 1116987273641361452) (lf 6778363941) (lf 6778363941)) (node (lf 981897982156300426) (lf 137998641610772) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1958118) (lf 747687700647411720) (lf 1958118) (lf 1958118)) (node (lf 3539325) (lf 7674728322658879438870) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138823) (lf 9328836632) (lf 118757993480218) (lf 1138823)) (node (lf 7046733833) (lf 1116987273641803820) (lf 7046733833) (lf 7046733833)) (node (lf 114912724033677) (lf 134704671129620) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 101166478606344) (lf 2023669) (lf 2023669))) (node (node (lf 112711552966797) (lf 918836587893719098) (lf 7674611236765148987428) (lf 112711552966797)) (node (lf 12550824083) (lf 9150566947541339553850) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650685304852) (lf 134702523777060) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1810621) (lf 8559955859918876213260) (lf 1810621) (lf 1810621))) (node (node (lf 10256524826167014998022) (lf 15436177510) (lf 114361558761552) (lf 10256524826167014998022)) (node (lf 106115691389105) (lf 15435874388) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890961617) (lf 138001998348358) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309863) (lf 118757188124692) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732825) (lf 15435874328) (lf 8781695136252470034526) (lf 35736342732825)) (node (lf 1035941177416278150) (lf 16443179016) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805189808295) (lf 738671705165299720) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 8781587009179482718228) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 864776899690758172) (lf 127555697704986) (lf 1409392645)) (node (lf 837764100167843978) (lf 1026932871938015284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 1130507970141470742) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 111063023042568) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 1116998270033264704) (lf 972881984123027492) (lf 1302667)) (node (lf 12819161239) (lf 119859653066816) (lf 12819161239) (lf 12819161239)) (node (lf 136354476007624) (lf 134702523793446) (lf 136354476007624) (lf 136354476007624)) (node (lf 3449251) (lf 6051252709085342334988) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 1116978477548142616) (lf 127557845778536) (lf 50031738724379)) (node (lf 1597507) (lf 16643981398) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1130531062570352702) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 792723704303091732) (lf 3522869) (lf 3522869))) (node (node (lf 864779649745649808) (lf 1116978477548339228) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 114912455614661) (lf 138004279394312) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032805) (lf 101165136265224) (lf 8121032805) (lf 8121032805)) (node (lf 3359083) (lf 792723704437309462) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 864785695783780396) (lf 8191102054232423186464) (lf 319495)) (node (lf 97318390243469) (lf 14630469684) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 16845832218) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 206716307144808) (lf 999907975236206600) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 11879587985) (lf 136348502523988) (lf 999895885440335910) (lf 11879587985)) (node (lf 11585104749883086422042) (lf 13422477384) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305051) (lf 138001058709546) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 7453232280287582666764) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 1008908577555300376) (lf 1071965575314260038) (lf 88521223348365)) (node (lf 46734412161093) (lf 9150621013826612281444) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 1130531063107223622) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 792727002838024212) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 10469670940) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 1130507969470382092) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355992209000575549514) (lf 127550328356872) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3449251) (lf 118759068188694) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155211) (lf 105562444922932) (lf 7674737335355692335136) (lf 1155211)) (node (lf 7449468967) (lf 900822187169611834) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 101165808181280) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056411) (lf 1071984262045827080) (lf 2056411) (lf 2056411))) (node (node (lf 29139004497941) (lf 14630871130) (lf 972891879862042662) (lf 29139004497941)) (node (lf 11732417495893935505438) (lf 1026932872340865100) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123160269373598) (lf 134703463399494) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195163) (lf 792716007721582612) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 123151745450008) (lf 7674755369545411149892) (lf 4228128799)) (node (lf 1026930679425286276) (lf 134700106678280) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808136231) (lf 666609712007053320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 972881983049285652) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565667) (lf 8265006130714777223212) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 1103472078591655956) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902862) (lf 882795691481792520) (lf 16040902862) (lf 16040902862)) (node (lf 85770966892568) (lf 972886381230080022) (lf 85770966892568) (lf 85770966892568)))))) (node (node (node (node (node (lf 155659) (lf 9328558104) (lf 8560226081394077073430) (lf 155659)) (node (lf 125355399856260) (lf 1116987273641623596) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 134702523645972) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007735) (lf 1071946878649925640) (lf 1007735) (lf 1007735))) (node (node (lf 42333143932933) (lf 9328836660) (lf 999917875270238240) (lf 42333143932933)) (node (lf 11879678096) (lf 112162668904506) (lf 11879678096) (lf 11879678096)) (node (lf 1728595) (lf 1130514567882424352) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 6124985642184786214924) (lf 2056413) (lf 2056413))) (node (node (lf 83417800140907063963435012) (lf 15033171979) (lf 855780697632653354) (lf 83417800140907063963435012)) (node (lf 106115691405471) (lf 136353133035596) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 138002669371472) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 972859992816402452) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 688152) (lf 1044953873959944260) (lf 4228112407)) (node (lf 56630687899719) (lf 82471626653704) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 96766418583560) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 8191237155624174780436) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 136348502523928) (lf 101166210138138) (lf 1335435)) (node (lf 58826892337187) (lf 1116994970222805044) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707854109071898132676) (lf 1130534358286712852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 999892582073188360) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 102263910383674) (lf 909823892758544420) (lf 7527046286980775231620)) (node (lf 12819308723) (lf 125356808634426) (lf 12819308723) (lf 12819308723)) (node (lf 47834326425623) (lf 1103490771363348516) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303889002688) (lf 7674521151578461880332) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 86871553228934) (lf 16644137080) (lf 936853187909517374) (lf 86871553228934)) (node (lf 106115557171377) (lf 119853881704534) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441441) (lf 122058139721822) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244331) (lf 6272613642368306118676) (lf 3244331) (lf 3244331))) (node (node (lf 87045020344130017658339344) (lf 774704903452196892) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 40136939708425) (lf 134703462531080) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 882786895388639240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342687) (lf 891795194289274902) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630814725) (lf 981870490002604060) (lf 792723705108398112) (lf 4630814725)) (node (lf 164929764409380) (lf 125351037141044) (lf 164929764409380) (lf 164929764409380)) (node (lf 7449862223) (lf 1130514567211335702) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 130854232637448) (lf 2023543) (lf 2023543))) (node (node (lf 927828394321723526) (lf 1008916276754251848) (lf 8560199067492894195748) (lf 927828394321723526)) (node (lf 1107986675349635222) (lf 1035933474525855808) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 50033349713947) (lf 1103490771497566246) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 7305631306099873546252) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897477251082) (lf 1008900880973791256) (lf 891820490707484740) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 126458467762266) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 134704671522884) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 8191093040436098662420) (lf 3162431) (lf 3162431))) (node (node (lf 1008911880453062800) (lf 864776895999770652) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128107668906183) (lf 1130484879725854732) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835916005) (lf 118757322309640) (lf 136904835916005) (lf 136904835916005)) (node (lf 3441009) (lf 8560027923010472411158) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1677795333) (lf 1008900883859898412) (lf 118759068270624) (lf 1677795333)) (node (lf 130303739076749) (lf 1117018059967332404) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 138002668584986) (lf 6510223433) (lf 6510223433)) (node (lf 141303956054201) (lf 999910174259494920) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1543675923) (lf 123154362794070) (lf 909828290939273254) (lf 1543675923)) (node (lf 1126003273486450858) (lf 126457259802696) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832738461) (lf 1130517867088445482) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 891809492638416908) (lf 3195157) (lf 3195157))) (node (node (lf 103914386137229) (lf 105560230330392) (lf 1044949475108126800) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 16643981418) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 1130534361910591562) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211591) (lf 936845489449074708) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 126454307012636) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 134704671064076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 101165807435784) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 936849887629803542) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 105562176487448) (lf 747685501624123418) (lf 548899)) (node (lf 3154436131) (lf 8486484153190006341676) (lf 3154436131) (lf 3154436131)) (node (lf 121509793849541) (lf 1130507970007253012) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007715) (lf 891803990382395400) (lf 1007715) (lf 1007715))) (node (node (lf 81000834017446539126980612) (lf 136348502523956) (lf 828753601907441700) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1116994970223018042) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 1103509462792863776) (lf 6107586627) (lf 6107586627)) (node (lf 2105565) (lf 7010429357724455305228) (lf 2105565) (lf 2105565))) (node (node (lf 10470203538) (lf 1117018061242564708) (lf 118759068352554) (lf 10470203538)) (node (lf 1581121) (lf 1117012562409111636) (lf 1581121) (lf 1581121)) (node (lf 123710025212121) (lf 134705745100904) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211553) (lf 738671705165348884) (lf 3211553) (lf 3211553))) (node (node (lf 12819112095) (lf 119853881704472) (lf 8191291226307494019142) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 137999446966280) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 909804095508938760) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473749) (lf 8191246162823429537812) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 774704907143184412) (lf 936839987327189018) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1035933474257109044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 1103472078725873686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 108863462883336) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 12482723851) (lf 882806693040783396) (lf 385055)) (node (lf 12819308695) (lf 136351925076026) (lf 12819308695) (lf 12819308695)) (node (lf 65426780905495) (lf 1130525563267301412) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 765688905285713932) (lf 3219847) (lf 3219847))) (node (node (lf 18143619751945) (lf 864776894657298456) (lf 999906881227702340) (lf 18143619751945)) (node (lf 141300197695665) (lf 123152416637014) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191840) (lf 138004682702958) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457325) (lf 7305631310497920057364) (lf 3457325) (lf 3457325))) (node (node (lf 106113677910173) (lf 94568469331996) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874309) (lf 16443441160) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274597) (lf 118757188075528) (lf 7047274597) (lf 7047274597)) (node (lf 3514795) (lf 828750302432985110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 972867690203217952) (lf 11074183301)) (node (lf 97318390292645) (lf 119852807929908) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 1103509462121775126) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 936856480001851400) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 112159246434380) (lf 8781695104366632828964) (lf 5435957261)) (node (lf 16644571321) (lf 918844280784126024) (lf 16644571321) (lf 16644571321)) (node (lf 12765696388194831515674) (lf 138003206160422) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 828752500785184780) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 119852807651352) (lf 999906881764573252) (lf 18143888236557)) (node (lf 13624729795) (lf 1026943867457142880) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1130534361507938372) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309887) (lf 828753600833699860) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 8412634117704157593628) (lf 2886000675) (lf 2886000675)) (node (lf 128107668971721) (lf 1130493675819008012) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093924) (lf 90162369609736) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539313) (lf 972868789043773462) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4899151881) (lf 1116987274916986924) (lf 936849888300892192) (lf 4899151881)) (node (lf 8707709976289488486540) (lf 868404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 138004682096666) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445854497302812229816) (lf 1044949469739221000) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10134659219) (lf 1106006) (lf 1044936279760633894) (lf 10134659219)) (node (lf 12685107357) (lf 1117004865827668044) (lf 12685107357) (lf 12685107357)) (node (lf 12913153249393756454942) (lf 1130534359763107882) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 882806691430170636) (lf 3227927) (lf 3227927))) (node (node (lf 990895282853224596) (lf 1026930672914726936) (lf 1044957171689521246) (lf 990895282853224596)) (node (lf 125907840344261) (lf 138000118751274) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 138003609223262) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342663) (lf 891813891221798932) (lf 3342663) (lf 3342663))) (node (node (lf 6778298403) (lf 864785690750517292) (lf 6778298403) (lf 6778298403)) (node (lf 120410416455883) (lf 1130485979774369812) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927727) (lf 118757993480200) (lf 7449927727) (lf 7449927727)) (node (lf 3441021) (lf 972881983183503382) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 9060384792) (lf 882793492458504218) (lf 1204357)) (node (lf 2617548809) (lf 9150611975841031946284) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871693) (lf 1130512368053829652) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 1044926379994693640) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 1138740) (lf 972868789983297572) (lf 95118293049477)) (node (lf 1466531) (lf 8265123232001670463546) (lf 1466531) (lf 1466531)) (node (lf 119860928987282) (lf 134701986906148) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007229) (lf 7674512144379207122956) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 1117019160754192486) (lf 107764488994884) (lf 1237015)) (node (lf 21475368992) (lf 125351439925332) (lf 21475368992) (lf 21475368992)) (node (lf 141302345490641) (lf 138001461477438) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 882786895388688404) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 15033171992) (lf 8560226109981379395658) (lf 14966841503)) (node (lf 927851487757353094) (lf 138000118136840) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941383) (lf 675621309442588680) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 972891878654083092) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 837755301658050588) (lf 107764488110106) (lf 1409359877)) (node (lf 102815948431523) (lf 1026930672914726964) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 134701986791446) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 127555160834056) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 105562445086784) (lf 999900283352629284) (lf 1187975)) (node (lf 12819259559) (lf 112163071557696) (lf 12819259559) (lf 12819259559)) (node (lf 15034163400) (lf 134701986922534) (lf 15034163400) (lf 15034163400)) (node (lf 3293443) (lf 909804095509053452) (lf 3293443) (lf 3293443))) (node (node (lf 32437673631771) (lf 1008892084880637976) (lf 1044943977013116998) (lf 32437673631771)) (node (lf 9445602264933595545760) (lf 15301640278) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859683) (lf 1130517868430622782) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 8191075026037589147668) (lf 3424565) (lf 3424565))) (node (node (lf 123705863938193) (lf 1008892084880834588) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101532530700077023300) (lf 127551201411080) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047258185) (lf 82465117093896) (lf 7047258185) (lf 7047258185)) (node (lf 3457381) (lf 972865490508840982) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 837764092583575563) (lf 7305658338692754096160) (lf 1105927)) (node (lf 130303739125925) (lf 704564) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 137999849668634) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 909835981346619400) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805715085) (lf 9060401236) (lf 891809494383247398) (lf 10805715085)) (node (lf 34638576050203) (lf 109958277005384) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967399051466) (lf 1130534359494672422) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3326221) (lf 828753600296828940) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305635348) (lf 136347495333912) (lf 118760544862278) (lf 1279039888305635348)) (node (lf 15235375299) (lf 15033253984) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 118760544362566) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473729) (lf 972868788909555732) (lf 3473729) (lf 3473729))) (node (node (lf 6644129827) (lf 1026906483659014172) (lf 6644129827) (lf 6644129827)) (node (lf 1044953874766045382) (lf 134701986709516) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61030076801099) (lf 108856348983304) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375481) (lf 101166882144278) (lf 3375481) (lf 3375481)))) (node (node (node (lf 221195) (lf 102258474123275) (lf 7305766425083811184672) (lf 221195)) (node (lf 4228243499) (lf 900822185693216826) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 1130496975696117792) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007723) (lf 130856380121096) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 1117012563684425818) (lf 8191237165519779430438) (lf 14161207443)) (node (lf 1564735) (lf 9150566957436944203852) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 138001461411902) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424537) (lf 1044936278015803404) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 1117004865827602456) (lf 7674737355146901635140) (lf 1302559)) (node (lf 1026932878649893058) (lf 138001460928574) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 57731273252903) (lf 1130534363252768862) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 999900282278887444) (lf 3195211) (lf 3195211))) (node (node (lf 6778429477) (lf 11543150636) (lf 6778429477) (lf 6778429477)) (node (lf 981896882577490058) (lf 1103469879568367636) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040902862) (lf 765702099425329160) (lf 16040902862) (lf 16040902862)) (node (lf 3383707) (lf 972885281718435862) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 123154362794008) (lf 747687700647411738) (lf 1204359)) (node (lf 162734700544036) (lf 11543593004) (lf 162734700544036) (lf 162734700544036)) (node (lf 121510062301325) (lf 118757188919316) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 882798990016725000) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 102263641767994) (lf 101166882258980) (lf 6346382602072256233604)) (node (lf 1387172460461703204) (lf 119859250413626) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12544308434414017740820) (lf 138001058660388) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445858999802391134396) (lf 8781316788803793485836) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 84023517438318590189256710) (lf 136348770959466) (lf 14497022128) (lf 84023517438318590189256710)) (node (lf 106115691389089) (lf 136347495776340) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890961569) (lf 138002266783818) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375401) (lf 1044916484389945364) (lf 3375401) (lf 3375401))) (node (node (lf 53328528777241) (lf 868376) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035941177349128326) (lf 12349038600) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 747678904554258440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539291) (lf 1044953870738718740) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 85770967351324) (lf 936856480001851418) (lf 2483134469)) (node (lf 102266058326154) (lf 1117004865827602484) (lf 102266058326154) (lf 102266058326154)) (node (lf 6375989323) (lf 1103489670912180246) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 114361557975048) (lf 958549) (lf 958549))) (node (node (lf 1695883) (lf 12886007872) (lf 7674728330355460833316) (lf 1695883)) (node (lf 16577257623) (lf 8486511185782886891584) (lf 16577257623) (lf 16577257623)) (node (lf 136354476007624) (lf 101166210834470) (lf 136354476007624) (lf 136354476007624)) (node (lf 3482023) (lf 6272613637970259607564) (lf 3482023) (lf 3482023))) (node (node (lf 50031738740763) (lf 10469212184) (lf 130856380661870) (lf 50031738740763)) (node (lf 4765294659) (lf 8486511200076538052698) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 1130534361105285182) (lf 6913024035) (lf 6913024035)) (node (lf 3359035) (lf 828752501322055700) (lf 3359035) (lf 3359035))) (node (node (lf 1008894837821505680) (lf 10469408796) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119310502125765) (lf 138004682096648) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258185) (lf 882787994900283400) (lf 7047258185) (lf 7047258185)) (node (lf 3441003) (lf 828752501456273430) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 900814492534374444) (lf 101166882226208) (lf 581639)) (node (lf 130304007577765) (lf 1026943867054456884) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 138001460477978) (lf 1712209) (lf 1712209)) (node (lf 136905775456473) (lf 1044943972181000200) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14027071633) (lf 136348770959444) (lf 1044931881714122790) (lf 14027071633)) (node (lf 105016045559979) (lf 981894677043822664) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853197) (lf 1130507971483648042) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 792727002301153292) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638229) (lf 12482723864) (lf 936859785516154954) (lf 103914654638229)) (node (lf 55530505183301) (lf 126459138850916) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 1130534361642156102) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 7674611227969055965204) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 119857237147676) (lf 15235063971) (lf 15235063971)) (node (lf 50032947060803) (lf 1130511268005314572) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355992209000575549482) (lf 130849265893384) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3473785) (lf 999895884366594070) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1400971) (lf 109960223064116) (lf 972886381901168672) (lf 1400971)) (node (lf 7449600047) (lf 109963645616186) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 138001058627616) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056379) (lf 5534689831825006821388) (lf 2056379) (lf 2056379))) (node (node (lf 46731190542357) (lf 1035951068926492768) (lf 8560226090190170095654) (lf 46731190542357)) (node (lf 11732417495893935505438) (lf 125358016593996) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008928926708908190) (lf 138001998282822) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 828744804740546580) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 125351037141016) (lf 8560199085085080240196) (lf 6375612447)) (node (lf 1026932878448541828) (lf 81372115009544) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777123) (lf 675616911396012040) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375437) (lf 7305793440084505690132) (lf 3375437) (lf 3375437))) (node (node (lf 125905692565637) (lf 8412580083304722071596) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1103473178103300116) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449944145) (lf 891802890870751240) (lf 7449944145) (lf 7449944145)) (node (lf 85771235328024) (lf 8560181045397803286550) (lf 85771235328024) (lf 85771235328024)))))))
set_option maxRecDepth 524288 in
private def p36619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8637080b2a4a348ec928478b8fda1e2a973c641051e0a82972c3f91a694b8e318862505954b8618e8c5ca5bf0a3c14f52dd9a6a110469f525b81ae496a96dc44f0bf11b9e37387e70d894b6662c85db18c946ee8dd8b8aa5af116c2fc52d581d64ad2937c44f018d495e02d8ceb19c649bc0c49256a56f110c21f92b6a5a707641005227817202f49134bfb97f64b4c5e3814d17954b4e0a9814f17e92fee5fd8c5302a22f32958c64125614b4605d85f8a5630a3c95852aba55630a40bc8c2ca59f31dc0bc8c58a59b065c28152cb8cfa33948fa8ce2a59319f41fa92ad07f600d404652c7839e15f410852c58faa1c62961c71125831f5436352bf8cfa2eac8fa8ba8a57b01dc62b52bb80b6047295cc67d0882111495bcccb23ea332295ac05b0166499c09152b381d6315a958c29f03ca0b6a39fc7f70e7d4abe06f852503894ab633e808123ea0fd45f0840d1aa54aae0bd818118a54aa60a58144a54f18c43129239058d4a96665857d1aa14a8e3f386cea54319f462b8c650afa4a7e8fa8c62a363186c34091b10fa14a766a992911ad54a6e2f68b4aa533012c04f52978e2e4a563f38724a52706e419d529188ae49ea947c179029e02cc046928d8db21f94366528b8cfe2aaa38ec4490e394a2622084451aa11aee3b780b30d761b8a359c6b3250f1b74059528581660e3436e92838faa1da2940c05d00be332293fc2af1a511c7603e867d0e3949f61a184ab072149ee33e8502a4f315f41c652778cfa110422292759a0647d467f52738bb60d0c26283eca4e347d46ad526f81d63162936d265016549ae3ea86eea4d312ac61d52678dde1f5436e52658dbe478c08e52638302061462652618bb6311a92fc07700f2316292ec04b0401496e03e815d244d49663f286eaa46f016c91b52578956048a92ac2ad19b91c063e18700a46b0ab46794ca5994a2e4c1d38ca8a45f19fc0f0823ea42f485c3555229839a01e420e840d1a9e359c0238341002134be0fb8b2c8d571aac6598cd7042e2efa355c6ab1a5e097468a46af83020472355c6ab017a48ba355cbeb1a5e494491d8c91019a01d434486870d5633bc9178197032635dc6288c6f02e2053c357812d177d1abe075805b244a48a491a80b3023a1bb435786fd028608ac4f4522f9a5e494433f922f0619494e3f386fc8d572fac697925124763244066922900ea090433f867d049e08fc659802f007e31bc0a7808b0d9a1aac37d9253061a03140cb819307f235dc6288d6701d613140a252539a5e48bc928c6890d0a19fc1378273249b01fc926524f84e649360ed823ea4970fec33e91f5082610346af8d4f1ada0cfc1d192471aee492622985028ecb1f943b25247886e017c0c280b30db21b7435586b30f061da423584eb0715491637e92438fce1b6a91dc18f0cfe0c841864d2fa47634ba920c7010f861dea91fc70d035148d6075805b2469309e613814f00fa2faa91ec6310c4a018403182c6a47719fc68a831d061a02e414152398cfe063c18f830ca46f03ac05992358db21b6c36e86ab0d5e1acc38686fd0dde06a40a284eb023d48ce37587e50d8548c63f386e6a45f0c74697522d80fe08ea38ec40d07e91ae635c871ca4570364143420b8e3a02cc35c86e08407080c00c820aa45305e46374c27829605340a78c2717d6489e024809ea44b19f4221843f2447357c8fa8d66a443018c0ec82148f93180435fc6bf0f911af63ed86bd0f8e180290fc065068e0e6a90ec01b243700bc10047e98fd21a0290cc4570a05485e1568d2ea417031418641e5a4161cfa0f1c1e303ca18e28ffc2f309ce47fa360c6c10fc1485609e81568e6b1fb439a52138c7e122424e52118ca2190c35182cd0cdd483e0ef8030a41b076c0258204a4171fdc39951d985421cde34091d90e6d196e31d865a8f1b1f743c647d381be0cea3cbc7f70f2d1e6630d87990fba1f4a3cac7f70f29482633f82e305ca0a6c11c52078e0e48163ee8736a40700ac016854aa403139c04a81b702e147fe0da809502e146d6316861f23691eae179869e890b1f6c3ee87aa88f711ec05d8484a3fb18fc244849aa3f7005c016837883bb07740ed91eea3f347bc8fbc07f03b608e2290c34f0a4147d60408451069e0fe28f9ce6b0752396a8f8c10b0056081a173c67f05da0b9a8f7c67f05cd47b605c80bb09f51d1e3f28746a3d70bc434f51e9817603140df51e780ca0e5a8f2c76b23c71f0c37851e18b02162c31c51df817e030c01851dd8c7a15648edc6810f6a47663ee87ee83bf07740ef8638a3af01942288396a3ab02045da845307f1474e032866b0c9e0e7a8e8c669097d473e22d80c6a39b138c21651cb8c9e19c28e4c02d0225471e077810c838f138c21841c1838e02e40e04673896619ca8e2c5192387113424151c181ba46fe196828a8a5311ac3b287e50f051486040845107e1145e29485210d3d144628b85110d3d46ee5d584c5176913f60408349237513e627e80c509f146f60c88519089a13fa8ddc40708920fc28dcc68106221fac3f68752a36f139c17a869ea36b0bcc8d9c4e70d3d46c63fb87e8a35f18ec32c85530fb21ece3f687b2a35b091c8d5c6810e5e1f2c3f851a989c61a7a8d3c67907c2133a8d2c0f302dd468e2388479018d468631d864b0cb5467e33c84eb091a132232bc63b0cad) (ReplayFast.packedGroup 6 0xfe419e91f50dba1f543b4937118ea322464283ab24f14dc69b286eb031a1a0c3438531017a19f40628193088e05dc02c807701661b7c3e1874d26de0fd41fd91f50db21f943c186cd0cfe4dc416b82ff15562a8c0d18507259215f466653719a6e34cc28383ab08d54dbe0bb867d26724dbc69a52eb8cfa19fc9758c80a69b176c54d53458dd606340c993650cfa19fc06880cb01a6314c6408c8d192231e45e68c89265a1c7463b92eb990e0b5c2ed84c515351bae37580bd0cfe30cc9758c35047e076c10b8c30a5d71bac06292eb0dd630cc13a9365189a4d14614867d269a311c9b7c4c526db176c5a5534da69a30a403b8177018a02f402c867d23ea0fe4622802d00360cf41a4857d188200ec1d3838d0ece1da43f387d50d5a1b7400880b301d203440658bef185a2f240ae810ca6cb18c43128197032a0b2a9a6c0bd0cfe07240e7823f18694b8e33e8441088a4d3295eccdd2636327a375c6eb25c54a9e2ed8cde8dd7045c37592a7017231fc9978c78a56f06440cb8c80a567073c16b8d45848208ba3a7c5250e370f0c24146eb9a8a1bac971871b032e334495b92b3257a315c09680d102ee031402c930d25e21bc40a787c317a61b7c99680b3196a09e43a74d45a5c61bac38d8cb898bb013c085471b8e36316c62e831d26c91c6e0bb812d01a2016403b80eb261a4bc4378814b029e1f0c9b286df0e36085c6a2831d17b64a6464f52e3822e4b8a9b5c2d705f94da606285f8a60303ac03b92b902854bf60cd8117033219f497e93011a6d4cc620e80a0a60313e42898d38a5fb0e8406280c107560ec469993011a614ae633e86fd0fce1c3c652d2f303511bae187812d01a205dc05c8059194a4d9462b8077261a1bac37887e50f861b3436f92b901664da4649803919723304141933104824bf45e9536998ae01dc18780d1017232e494c828317a609049b3c03525f94d9605c93650516316a9b2c177025a034402c8077261a1bc43e186df0e3631a410b8d44a68715c42fe52fd829e022a90dccef263632ca6a2c177018a326c0e782750166084493b85710bfa3452652c30f03361a24343817126ca351403b86890d0e066c0b88059025a05dc6a2930d042e1bbc3ea86ff01d6052c65281450286131490d8c9b1a1a08940cb9320a4374cb497d8caf192a065c9a18ca29a8b085c90d4ca5829604b4068817700b219f465287c30de21c4c98681210352319428291f509f2318c2558c6a994b066c09680d10d923514652521ba5fa316a6a2c6df0d121a1c0cd817101a205dc06280bd00b219f433f803b243647d41fa871d082602746a08d45047610dc67082750165486e01c921a994b1a24343817102de01640388217194a486e65592fb1a05329602480c5017a19f48fa83f507f2104c652809d24354d963448687033605c40a5812d01a2045c0bb80c5017a016433e8c5700ee03ac98686eb0dde1f943ea86c30dfe05149b28ccb23ea0fd438e84131992333466283ab007601c29b2c6310c4a1314668819705954d8e062843d0882356c6bb93618b3617f29afc05900760ecc03852b78cfa4ada9aec27f19dd4d6e06280bd00b219f465591f507f232a419e8349095632941c5535989562a526aec59b26a232a410e8d5ca6af0e9c1c653558ae20852180c30126a70c3c1455351818a16242fe534f888e48929a6cc8723ea32129a5cc77263631ca9a4c30f268f090414153458cfa10fc2218c4723ea31129a1c0eb030201e416b8143261a490e93586fe8f4b004405992430d591cae3d2872aa68318c4312812f025a302c61d80ef249b018409381930585326e33f8c9b249a336a99fc0ef26754cf605986df0f861d34180531b83b64c6a99dc061032a049a99ac06101de4cd23b1c7d50ec54ce616b8302a66f018499ac18d024d4cce3a8876ea66303649968cb504ee330c997c31d05154cb603e867f04a208ea995c0ef02214ae621992b90e9f17e466b47038e9e1e943815329a51a02ca993c04b04aa076c10053258db602ca922c2d7016649140a15323865a0b3a373c03700b203440a680710dce041a990ccdb05ae33da98fc07f245d4c760a5814f25322f6a98dc67f00fe093c11e5319863a0b2a98bc2ad06714b4e02792d2a62b0b5c0a1531380b2032c0458071261f4b04368530d81d60472983c2d7045d132e24684eb09954c162758b50a5eb17e468a421f843e1c8c3ef47eb8fda1fac34052f180b203440bd81a7023a49ac3884c6981720a2a5facc5b171631a49708c690c6218945fa8c29058a0cb49828c5297eb31a497a8bf501de1a2434386310c4a4c3c1618c57065a085c62a804f021605c4636c0d925e131a66349307261a4c3c31886250586315c10d8c6d262319a4167530f85623172986c99f185204b497c8c52a6171e24984c7510dad4c1e33f923b18a60c340c98c29260b04b44cf530380ca112c980c347072d4bfe02781108dab1cac3d286d4a5fb315497dc0d904ba0a0a97cc0dd05154a6603e80d904ba4a6297bc7db0ea94bd662e8b8b25ea0b3c4cf812b185231a4158866918ae086c63652f5971631744cf812f18a60cb462d52f38a0a13e235bc72b00221e9435b52f184ba0a1a32cc65925df1a043ec87ed0fd54bb639c87238f961c8a975c5f918a11b063608790890b121428552e9878a11fa3edc7dd0fb5)) (q (ReplayFast.packedGroup 6 0x339c63b83ab029e2f5494c8049014232541fd803908d6067c03841ef80d24c7c92f936918524e2c0bb8059016604f493b86df0f861d340f7535787f611aa6a2cc35179230c49138bdf839a351217ec059025a047a0f7c069263e30a40bb80b905f903b6034931f24be4e2c0bb805926d230a405986df0f861e8c36e87d50dde1b6c3f387770dfa19f433a867f17be4e549d18cef16de33941a1935718ee4e3c0f7938d19d613141f68a9f028a13cc2eb82d501da4cc625491b083df0d0c36d87e70eee1ab436c87e50ebe4e2c93b8069263e497c05c80bd00b2052c0a692991806325402480392662028467083fb074e0f9c1b4813b03de00429d1d36917be4e5416b8069263e497c9c5817700b230a405986df0f861d3493b80b926a74c7c61482fda6a60bf29d0c0b9050d4e7e034931f24be4e2c0bb805926d230a49cec0b30dbe1f0c3a6927701720a0c18782fca737016405986df0f861d3436e87d50ed21b6c3f38725074e0cfc1c68571042a07249a4c22f26920bf29ccc01904294e5e33e867f153e2a5426284ab188d4e56034931f27272fd496c8c6ea723176c1f65331817202f4998538d80d24c7c62c817700b24e329c7c069263e31dc62c817700b21a243438bd502e2053c4ef8ceb271b06549aed3791869277e33e84c513bd4d5e0bb818d032230d467584ab098a13ca614c27726b92f7e9c5936900d24c7c92f8177018a030405e80590cfa0f6c1fa83f9080e1c741fd8bdf19de338413f8d4b01652f7e00d802d005e4e2c034931f24be05dc060805904ee02cc6148d4b18c22f7c16b803526ae4a3c0c68c82a6af19fc9ac8c409a971b743ea8769067a00bc02c83a726aa0e32614c069263e497c9c5817700b209dc05986dd0faa1da40608c2903224d549ab4c2980d24c7c92f938b02ee016413b80b30db21f9436686890d0e05c46148c83179a00ec046810d17f530a613b938b00d24c7c92f8059185206546358d4b271e2fa2614c277271601a498f925f00b24e346208bc918524e3e01d928ea71b01a498f925f271605dc02c827701661b743ea86ef0db21f94361812d261a318401d83a700e14e2e9b4838300d24c7c0bb8445088610dc9448c6f19de485c6bb8d6d0e3a34fc0c8819517d60b5c6488c51029e4c060969300a7130fe46725387a56e34ec0c78c8ca70b0ab461d5381a5821e1a93bc06924ee4bd691a8cf6a4ef03149c0927725e94e0e2ed8aac87cb09dc16b800d001e05241f28234a70301a498f925f19b609dc0bb805901661b7c3e1874d18b601a40bb931f19b64dfe13b9338a5c711049715357818a02f402c867d1aca47d41fc8d5b067a0d249ab52e38cfa4b8c223937e895b02cc36f87c30e9a0c0a252c0eb098a175c0a484f305aa12b425291b0a6ff11140c89270a6fb47d46b246eb82ee1bac33e8d3523ea34cc25592b4a5cb01a498f8cdf24be031405e80590cfa00e40e6801104620cf42ed92e4a6f704b49785379825a4c32944d2891abe10f46b353779a76065461e53758db202ca9b9c71d1a694d961588d1680d303142fc8068a68b34442c38cfe952f0b5c54b46eb8cfa10fc2218d3523ea34ca034c6eb032601a4912d22504fa09fc661522599ae09ec69f4069a68a1bac0c6819326ca02f433f806919ae324469f8d77244a33bc11f81db042e32ca912cc6f00ee05dc02c922501661b6c3f387250dfa031405c80bd0cfa0b5c0e7822f0482309c0a18147001a000c2628d6723ea0fd41fc8d5f07f60d249478d4f17d60e9c38e92471ad901a69a286eb03264d9433e806919a234ec635937319d60b5c9ba8441088a49c69388d64a6eb4dcc67581cf18d601dc0bb80c5017a016433e80b30db61b743f387d50e4a1da411a85db1aca47d41fc8d5b067a0d242be9357a6ae352a9b9c0bd0cfe08fc29ec1db042e32ba034c53d00d24d9e65c92c9842e326a034c53d00d2316a29ec447268a05dc06280bd00b219f429e8bf518ae49e492f8c5925b202cc2ed91f507f21b749508c63067a0d243ea8c610ed24d5a93cd31b042e315229ec6eb031a01a429e8c75042e4d2a29ec447268a05dc02c807701661b743ea876900d249e436f87c30f461b643f286cd0dd6063405e867f0a7a4b249b984c519ca08ec996824126ce2f8a9b9c6eb031a05dc06280b909de1414283937319c633a438d8ce6a6e71a24343867d265a4c6c0b889df029e4dc610b8bcea5931a24343867d199632d4262932d02e22f4c0a789de8a7b111c9a2817700b201dc05986dd0faa1da403492790dbe1f0c3d186db0fce1ddc37581930cfa18b431286750cfe0e0c2d492c916da330c66584c506860fb454f84f3168e14f416a936f8952128c8d852c9888e05dc02c807701661b643f286cd017a19fc2be92c904764cb498d8241042e4d9c5e752c98cfa33942628b46a4f3031405e80590cfa19fc1ed83f9005e0cf41a4823f19c232d49b892ca80d3111c9a2817700b201dc05986df0f861d3436e87d50ed21b643f286cd0dd606340c980c5017a19f4316862526de47d41fa83f90b520fec19e92790692117c38e9373198a01a45f0814f2591331603b8cc517a600ec0a7808c80d301dc02c857d071a01a41d3928f17bd4dce02c8c75190a320c9b8c57d26ad49e605e80c50cfa1bac0c9818d088e05dc02c807701661b7c3e1874d26de) (q (ReplayFast.packedGroup 6 0x19f405986db0fce1bf439282ff23ea4d841f186c70286002c075823524c23142363c19901620f8c36c87e50e1a065c27481770cfa0b5c6528c8087c71b743ea86ef00d24c7c9c68c7685ff31146718d3301d64c52058c199032a0bfc9b480b107bb4b8c64840b180d24c7c0768bef016204ec09e814b24ee497c06280b9018201640a6814f07ba10ec22092ad188e30645f18d51025a4a649138cab048200e40e6822f0e4e1f5435886c7002201c419e83a1072d0f760a780b1027604f433f9223184e2fac21a83e307ba090412e8d6d150608cc65992290e4e30863ea86b097df4b2c2208cee85ff06640cb8069263e0bfc5f78c1798524ea25f7c199032a0bfc09e814b01da49dc034931f24be05dc05c80bd00b219f405986db0dba1f9c3ea86fd0e4a1ddc3778c1317be47d45f78c91256e321c1f285db07d208cc1fd8089048202945e64bef827a052c0ca927700d24c7c92f817700b205340a7937917de2f2494c8d4497bf052c642814d029e305c5f09299244e2f7c6544c1380d24c7c92f817700b202cc36e87d50dde4d7463b42ff829603b493b8069018a17f49b08c85029e2f8494c8d5c833303b4034931f24be05dc02c81ef24e60bfc0cc92e5242e09e405986dd0faa1bbc6098c4d26f23232609cc1300d24c7c07681ef05fe0664972921704f249cc92f81770cfa131491b91f5190e3084623523781da01a498f925f02ee32146228c21825a48da609c069263e497c076927302ee01640f782ff03324b9490b827901661b6c3f387250cfa052c09e8c131842356a609c13d029601a498f925f24ee03b4939817700b207bc17f819925ca485c13c80b30dba1f5437787690db61f9c392867d098a4d6c8fa8c87188e05340a78c1917c64a64913824118254d6e262813b027a05dc06286870d0619fc6428c451aa20bf40a792ad09d6117c2988aa2a5cb01a40cc82ad01da03149b08d1c85ff01a40769273263e07bc92f817700b2064c62082d704ee02cc17f86db0fce1bf43928143001608bc1208069263e497c0bb8059273949ce062867d0bf24d3c6ad936326f90bfe0a58069263e03b40f78193188209dc16b925f02ee016433e80b30db61b7c3f387c30e4a1d349b482ff1ab635dc610cc8d23ea05340a78d6518422fa42ed9227048208ca17fcc4104ee0b5c33e84c524460bfc9398c8523ea4baa939c67f033a257a911c67d2445310633e8d331a7647d42628d3483df4b2c2628cea81db01a498f925f02ee01649b4938b01da31bc62c81ef04f202ca375c5db1a6903b633e93770dd619fc54f93770dd649cc076817725ca31040cb92b7260230f2620d37724e64e2c9b48069263e497c0bb80590332485c62080b304f24e9c0758c3498834ddc62052e5a6ee49cc9c5936902764b940cb93a726b54dde93980ed26d201a498f867d0336063c9c38cdf1a7e4e9461e84ab1a6a176c2628b268dd71bac93980ed27164da4034931f24be05dc02c9377270a02cc9d5867d03324e7c90b5385a4e603b4034931f24be05dc36d87e70dfa0514075938518794dde375927301da4e2c9b48069263e497c0bb805902824ddc05993a72757065c9d4ccdf04f234fa9d3c069263e05dc06280bd00b219f40cc921704f231dc61a8ceb0956131417e8ce50de20fe43e1833d06921dac1c583a719c14dde07681770cfa1b643f2870d188213a40cb92b7194b4ddc0968ca498831b743ea86ef24e601a40bb805903320ab463f937924e64e2c03480c5018202f433e8c4d098a311c1fc8d4b06923102939c0ed27164da4034931f24be05dc02c811703264ddc66f8d3f04f202cc36d87e70eee4e949398d34a74b01a498f925f271605dc02c80ed26d234fc66f82790166031406080bd0cfa4e8e1fc8d4b069234c2375c0ed26d201a498f925f0cfa04f409c93a3033606340c79387187a337c69f84ab04f22c9c2ed86eaa7474b940cb936925ca485c0c98069263e19f49ad939f84f24e6e61a8ceb271f12ac595535ba5ca064c03482ad27164c7c92f817700b202cc36e87d50dde31fc61d82fd095634a2972c14b01da4e2c9b4927700d24c7c92f817700b2337c69f8c8104f205340a780b3181e2f7436d9299244e1f9c65182410d5a1c949724c958cfa19fc54f82d7186a33ac25584f2982701a498f925f045e08cc0e68cb3195e176c9ad40ed80d249dc9b482f7263e497c9c5817700b230a405981ef01da0634318862523820b120f7d38b26d201a406280c1017a19f49ca83f91a960d2463040ed81da01a498f925f271605dc02c9369185202cc36f87c30f461b743ea86ef03de339c63b8c13271a33ac28384ee83df07bc034931f24be4e2c0bb805926d230a405986db0fce1c9437e927701720b5c0a1800b045e09041434c1381da01a498f925f271605dc02c9369185202cc36e87d50dde1b643f28783018a02f433e8ce718ee0eac9c68ceb098a141c672846b17f70fec1fa41ef80d24c7c92f938b02ee01649b48c2901661b6c3f387250dfa49dc05c80c1017a052c0f78c9517f6300c16b939b0292002c074822f18260904026809e980731dc0a68c02992b07bc034931f24be4e2c0bb805926d230a405986db0fce1c9437e8c9505ae0524005822f04824e7a64ac14b01da01a498f925f271605dc02c9369185202cc36c87e50f061b0c93b80b9017a) (ReplayFast.packedGroup 6 0x15c42fa453d8cfe14f25ecc0cb17b11d3e02c8769071a0e9c67d46eb87ea0fe41fd833d0dd502962fc874f014a131422c84551aa2320c9cb40a5a5b6029235bc67f00fe08fc0108c72814b32bc35b827719da13140c2874f00ee01641ee8d6101d6034c21c80b30db61b743f387d50dfa1c943b481430bf2358421c80bf018602ec22c8d5107563134052822e8d6f131433e82ff0d6e020422a802307f133b696d8cec98e71a24342867f00fe08ec11f80c703b631ca676c0610e9e1adc13b8caf0bf201dc2628d6101a6061402c843901661b743ea87690db61f9c39286fd00c201a405f80bb08b235441d58c4d045e02940a180e5024d313602c81c9001e073c1c69355199502960a586870d0a0904626809f014a01342134c4d8d0e1a1433f842d17c60224543474f827a0504676874f189a01a433f8d391a760c34187937b191a48e46944d5d8046031a3a7ccaf0e9e13146768141027a01a433f83dd1a6a0c34187937b1a8b321c91c8d1e8e9f131433e867f05ae1d3c010801d0046030c11f938899db33b469c927f1a7534e633f82d719d601fc29ed22f047e14f46684ced80c21d3c2628c83195f11542fc4c839a6a0abc68f4c7381b609ca616c67f00fe08fc017867d08aa0fe23a7c2d70e9d309e04080c697bf035c063474fa5b61ade26280690d0e19f434282ff010211541fa83f9005e0d2435b84308dd701dc06983ab248d1ade33f80c7047e036466d42ff8cfe3394058c07f245e08fc66581db0157085c6554069818a02c406580d300d22f2c633871d0bf24e52034c6eb0cfa19fc54f806905fe063c16b8d3905fe063c06280b101a602ac03482d71a6e1adc6994069818a01a405880d301561bac98f80c10cfa338c6738ce907862b841cb839d068e163c67083b319d91bae05880cb01a6031405592ad0dd6358c05582ff018a02c406580d3255a1bac6b086b71aa11bae05582ff032213146ad8d6f0162034c0c88d6b018a1ade05c874e81db149424140ab85fe06440c7818d0162034c0658069263e19f433f9369015603b4620867d1a7630f469f8d3717ba12ac38e86eb164d03b633e939a81570bfc0c8818d031e02c406980cb00d24c7c1f186b70dc60b5c5ef80ed098a02ac6864bdf97be304e5f4871d1ad52f7e33f935897932fac38e8d6c81db4e5c6b240ab80d24c7c05880cb01a60bfc0c883e3031e1b8c16b818d0d6e03ac9b480ab24be0d0c2628d7717d2176c0768caf253206bc97d46e39a7634dc5ee84c526e51ade1ee8bc90e3a31221f1cceb17aa339c262871d19c90bfe05880d100d20bfc1568c7e85ff02c406880cb179a034c644871d190e01a498f8c7726d232442ed867d0cfe320417f82d706822a6c64183df083a2a0a17fc0b101a2032c5e680d319121c746438069263e31dc9b48c910bb631e4055925f19024bac16b8c8d032a30b407580ed18e6076412e925c81db016401c81cd0d6e08d2058c069018a19f407680b118c647d49b09394816303b4034931f24be05dc062805901620bfc0c6818f03221c9c93980b30db61b7c3f387c30dfa1c943bb87a30dc64d8433e86e323ea2f7c1f18d4501d6052416b8befa6da34d21f1cc5107c634fa5efc67d0cea2dbc66f92cb186a33ac67784a516951b8e6228ce31a660f8e07582d702910bfe05880ed00d24c7c92f8177018a016433e867f0dc6065c0ca872726d22f7c17f91f507c62fbc37e87e70db635740594bef828a051c07582d718790f8e062806901da065c393931f24be05dc02c8bef07c602ca5efd3690dc6065c05880ed018a19f433f8c1317be309c8fa8d5d98824b72613cd5f190a4a2421d814f25592f7e6099369018a01a407686e3032e1c9c0ca80b124ee4c7c92f81770172016433e80b30db21b6c3f287e70d861bf43928777184e2f7c8fa8d4501d6052416b8c811a6a4bf40969391000a01c26a2cc3d188e0f949c84bdf9a660b5c5ef4c13a6d2031403480ed0dc6065c3938195263e2fbc60946e380d24c7c3719369018a03b4393921704f24952371d36900d203b493980b1263e497c0bb805901661b8c1568193242e35746a28c7f0cfa47d4034931f24be05dc02c80b30db61f9c3bb86d90fca1b0c0588c3b025a489c9c88d1ea44f03140608059067a00141cb83a100e135760768d1c9a8b01a4607d31f19b91b8e36f87c30f461b6c3f387770e4a1bf492f8177018a02e433e86e3028e05140068c0f05ae34cc69f91f5272234d2607c6df0f861e8c36d87e70eee338c9658c7719d60f9c1fd84ef0a0a141c6738ce9078611f2371c177017202f433e814b0dc6309c6528d33190247d40a6814f1a6a303c5ee85db00920fac1fd80a0994b19f433f8c4185ae2a7a613cc911a7e309c16b82410292002c11746e38cfa31dc67584ef033e26420ccc6e3016502c60768069263e497c0bb80c500b202c40c7819118821c9c93980b30dbe1f0c3a6819898330b5c363c67f27050f7662684c5188d066698f933903dd02c6076806902ee031433e8199032e065405887270d8e306417f91f526c24b7416b8ca526020f72652cc510882311a17fc195032e03b4034931f24be05dc6428c4505fe04b495c4c19a63e338c9b08bee8e4f1c9c13b82791a664d8469f4727a63e337c671936118511b1e0588199032a065c0768069263e497c0bb80c500b2)))) (q (q (ReplayFast.packedGroup 6 0x4ee09d808a982709fc03b818300b202cc36e87d50ed201a433e8ce5196a2ddc90c8ce296ef01a433e857d07ba339c2268502955702440528aaa96d74a449444aab9a2a2a8e677807f245e335c10b921a8dc71b8c6a8843525b6354a371c43d086e4b6c6b043df84f632e2052c67d00d2116c2814091814a02441ef86e30d661bc469d46b3954601dc0c182d70d652a8e06580d318251ace33e91f51aee356c22282790d651b8e04883df19d6020429e43df814a02446bb8d6507be03440658c8d1a1a2fa491d8d3b265a1b8a456c5a90e9f15f455443df812235941ef8d3b01221bc668686eb80d219fc378830c87bf02940488d7707be4c7c371cc1919d50f7e05280911aee110403b818300b209fc05986db0fce1c9466883df19d6176c16b81cf04690f7e04880a51aee110403b818300b209fc05983df1a19175e2eb91b087bf01fc36d87e70d5a1b643f286cd012201dc02c867f265a08ec11f8be90482072401a8345a452022c1ef813b82760042048c0a500d222b4048874f0dd60d1406880cb01a61b8c5559234868b0244052874f0dd64bd4052934f00ee061404888ad0e9e1bac659827900b202cc36e87d50ed21b643f2878300d20f8c1a28b6b00d20f8c33e91f50d0e1a0c33f8aad15462dc62f684c38756020402c867d19890d1603483e300ee061413c84c3027a0b641a28b6b9a6e0ab4690434580b202cc36c87e50e1a19f48fa80691aba0d142bcc57b0af219d42f691b10c7e2c821a2c3ab00b202cc36c87e50e1a1b743ea87690cea2dc41a2838f061e2ddc27581ab24762daa375c18500ee0b5c6a286ea998b320c1c7833d09d62f669ab83f696e3016405986dd0faa1da4040867d19060cf492383f8952b15f465c474f915a01a454a874f01a2032c06986e317b22aae1f1923b19111d3e04880a5152a32cc13c86250cfa22b48fa862d0b5202049a7818500ee01a402c80b30db21b743f287d50d9a1c6491b8cff155635bc38e84fd08920fd41fc83fb00460cf4063874f01be15f46628c7495574d3c03b8185196609e402c80b30dba1f543b484c30cea19fc65c857d15560b645b88344a46f02949a78077030a024454a8cb304f2016405986dd0faa1c64312867d115a47d431685a900d219fc1f19261249648da551cd33247632142988aa2a49701dc0c2827900b202cc09e924b24ad498e699830d063a3472930cd6f1aa5492e36c87e50e1a01a49258d5d9a66357491d85071909495e034867f1a7f330c69f830ca4971b743ea871904f2016496343e3810219f41f14d6f84f201649638ccc9abb19fc699830d24760c3c0d58c84952b0294312867d115a47d431685a90122061403b867f05ae48dc54a4d4b869203642184a958dd6032c0698bc88dd709dc9a786b380b212b21f1c44901c207be6ae83f8812301a433f809107c64c7c0f78cdf061a48d415e830f247630d463b80eb09564dec09e8a9487c71acc0528091196622b4034867f07c61bac912827d061a32e469fc31d19811bae33e80810cfe08fc01783f707f60fe422481db0476090431291f50c5a16a49a7818500ee016405986d90fca1b349148d6f08261baa659d2171a7d1ace048867d115a47d4052934f030a01dc02c8cef196a337c13e83e30d661bbc92b8c35055e33725eccbd90e3a341a375c6870d0a19fc218809d2496489a048c8ad010202949a7818500ee016433e83e30122018c98f81ef185202cc37584fd089233846a583f88dd74c7c61480810cfa339c5fd80bb0dd52fee98f934f00ee061402c8c2901661b7c3e1874d0602336a1f1c08100d219fc06480cb01a60f8c11f8021018e1124683932d17c9024605282f7244a189433e88ad23ea18b42d48081269e061403b80590cfe02cc36c87e50d9a32cc5fd823b047e00bc0ed83f70122492e09e9237955a17b45555229806a023a048c3fb0482016405986d90fca1b34312862d0b5202446b7809d244f27a42f689e69adf4dc45e94bfb814a4d3c03b818505ee489402c80b30dba1f543b486d90fca1b34312867d115a47d431685a90102130c33a867f03de2dbc65a857d155604f416a834519ce0f8c224803517f602321a2c0590756320c1c78345266132ce040807700d219f433f8cef047608fc120802f03b60fdc65983fb249600e40478bea9a8b19fc035895e915b48a405284c51ace4d3c0c2807700d2016491b8ce504f235bc4568d35244e03446a248ad99ca19fc16b88b1115a031c0708d029adf02942628d67246e339413c934f030a01dc02c80bb1ade02cc0688c871a060a2c1968d1e9adf131491b8d6f19c933b636f87c30e9a33b2923c0bb051548de26280b0a45313146b080d3014a359c9a7818500ee01640588ce504f2489e0598d6f8dbe1f0c3a68d6e9547141c5514d6f80d219fc6768d6f1a6902c633f80b09adf34e41864d63855a347a69ccd1f063a340a676c18526fd029665792db014a17e21eec43500b20d0c1ee4c8380b20f761d5838c814b02946b28d6b017e11646ad8ced1a7614f467583dd24fe498a1eec3ab014a35941a1843500b20f7464146f1863a34a21eecd65086a034c03b80590ed21dac3ea87c30dba1bc405982751a1a334491d82bd191a4de41ee4ced814a11646ad83ab068602fc21a80d300ee01640c1853d19d609dc05986dd0faa1da4641c38d18e7) (ReplayFast.packedGroup 6 0x9d45ee932d19bd07561d584370706117c03b806900b2060c17f922508ba02cc36c86db0fca1f9c3c186fd152a14f40ea80c3017e19f4093876f005a14145ec41d58186024403481d48a7b01dc0c1805901661b7c3e187a3017e024464a853d263612ac618821718652a5636e87d50ed21b6c3f386fd0db21f943c186c3030602ec05f83ab086e024403b806900b219f41c5838f067a001400683f700e205240a283fb05ae052c2358aa30a0a067c2be81bf18e90bfe0c180c3017e10dc03b806900b219fc17f8a95016609dc13d8cd1196a12ac11f8c330056049a3b7c0bb0c6218940e2832d05850bfe22a8183017e0eac21b807700b219fc5e480b304ee09ec17f8cb506864cb411d838b17a609043b783ff261248a25e4c0590db61b743f387d50dfa1da409d838a952b115421b86db0dba1f9c3ea86fd0ed204ec6398c82868b030c0eac127030602fc03b867f00560394077823f0292051416b8c028277060c0488077001a0d0c0a482d705fd0246034867f0122075409d80c901a2032c0698a9518f22f9491d830d00fa322418e844d06892dde2fc8cb296db02cc933811e8277024433e80690276140a54ac67d1a6e46f464048ad82f24aac15e8c808d9f036466246c78cfa46f491d8d368af319f4263c08107f10d1691e80c68277024422b813b19fe01a433f81d50122115c931813b8122113409d8d0700d219fc0ea8091089a04ec69b830d063a348209dc1d5068a4bd4048845b068a0754659813b04f2114c219807700b219fc68185db098e02cc09f8aac898f1b743ea8769152a0f721a2c1d50122114c1a284c71ac634d2263c4c703aa024422d8cb30d8e04ea263c3450122114c0ea80690cfe04f40a084c71a6a0c3491d82bd061e321c9bd8c46898f10cc03b81d50122116c659813b04f2016409f80b30dba1f543b482d9098e15e41ee434583aa024409d845300d219fc1a286cf1a6a0c3418e8d1e8d9f024422d862508ae18b42d481d5196601a433f85db155215f469f434583aa024422d8cb3027609e4219807700b204fc05986dd0faa1c6496392568277075409d8345263e48d466f43458122116c09d81d51966114c22b84330c5a18942d48cdb068a04fc54a928a868b0d140ebc27d197104ee0ea813b263e495466f413b83aa024422d8cb308a6115c226843300ee016431686250b521b3c0eb88ad02764cb466f8cb5247609f45bb92cf0d7504ee0ea8bdd027648ec0bc8bcc915b1a1c342808307fe10b433f8a868d9f0754048843300ee01a433f813f027a22b4367813b265a337c186831d19b904ee0ea809108b632cc229843317aa04ec5e948ad83aa024422d8cb308a610cc6728ccb027709f409d46cf806a0ffc04686cf0fce1e145b541d5812201a433e81d501a2034c4568b6d237a4a446424b6d89d24a7253dc44d08ae354a456c09103aa034406580d317ca01f463c8cab05ae0324034867d0c5a189433f8383189a13fc66285f9115a2f242d4871d07ea322466684130a2a15f45b683d114f5331603180c6989b02442298c4c97cb19f45f291bd179922b61c1867d0c5a189433f85f90b5222b48de8c87192231d42ed874e915b35846b685db115931e633e8c79237a341a655c67d192646f463b932d1799324e5f2932d19cd31360ea80d30196024433f844d179e35846838be5265a339c16b9382915b0e0c31686250cfe22b46664b6d874e35220eac67d012201a492481d495570ec4235422f810219f41fc834900460fd434283e3018e03640e341d5812201a433e81d50866140a0eacaab012201a433e81d5045e3064649422f83aa0244034867d045e140a2bdc21b268908ce0c1807725a908be22b845b1abd075604880690cfa140c555827700ee060c02c80b30db61f9c39282331832075403186dd0faa1da416b8091089a35841d58c4d045e0904681823581760a1a0eac2330bd60e0c555827700ee060c02c80b30db61f9c39282d70c5a18942d481d503af4a9494541d58bd618941c1862d0b520b5c13b80770cea19fc26385db046a2aa40e781d703aa15ec5b691b0846702446628cef00c62aac13b80770306016405986dd0faa1da436d87e70e4a1b643f2878305ae0244034867d0cfe32ac1ee8b6b0ae20fec1f083ff2732229c1198503048202ec22d80a317d533160488cc519df4b5c6b34cc5955609dc03b818300b202cc36d87e70e4a1b643f2878305ae024465580690cfa2dac1f082350a06073c22d8cd6995701a433e8503179f113422d8d6c96d719f41d592f308d52aae0488aab0cfa01a49244aab812201a40528b6b155609fc0c1809100ee016405986df0f861d345e78301a63e30041808cda980301a493d430184fe02ec1804bcf955609fc0c18091182604ec5e78c00992748646a84c01812201a433e921919fd2f3e13f8183068b340c03b805901660d0c1a2807f0db61f9c356807700b219fc11f8019005607240ed8c9300720044074811118010d1602c80b30dba1f543b480690cfa15f41ee8503089a341a09dc07f00ee0164059809100d219fc98d932d047608fc12081c902764a446a886db0fce1ab436c87e50d9a01dc02c8ca917c200e41a2413b80ee016405986db0fce1ab436c87e50d9a2f3c01c821719962f4c1a1813a979f1b6c3f386ad0db21f94366807700b232ac5e78343006a)) (q (ReplayFast.packedGroup 6 0x2ae05580b11a6e038404880690cfa07542fc8cb311fa34cc03291f514f334d4063867d00fe4a9c47a48fd9966330c33e862d0c4a0e0c5e441d5815602c469b8cc3012219f431686250896113c5e68d3281630244034867d016210cc28181d48edf19f4219806909fe354c2898d5883ab19f40ea934f1aee1114220937d17b1075621985f8816302c40558c01012219f43168625089a115c22d8bcf14f62f2466640b181560244034867d03aa02c466680e111f207be47e80c6816302ac0ea85f9012219f433f81ef188219f48fa838300ca01a453c876f01624b2a53ccd6b19d6277e07083888edf019404880690cfa23f406386890d0e038406c80dd192632240b883ed829e277a0f7c0910cfa18b431285a917b22a54048867d0cfe310455141d58156024433e867f03aa48941f681ef0896333454f82d719ce4c6c10b8cac87db060c03b805901661b7c3e187a3012219f43168625070616a41f68cd1199a335c2798b47070e15cc6678ae1079e33521f6c0910cfa2a540c1807700b202cc6bb8ced154507560c180ab012201dc03480590c62189422a844f08b235846b58ccd1aa609ec05986db0dba1f9c3ea86fd0ed231cc93e8c49068a470416140ab83aa02ac2198c00815702ac66181d500d219f4281809100ee115c22d84531a6632cc69a857d06860f7457c8767072f1f9c3bb40ab815610cc21b843b086a17e491140ab83aa01a433e80ab0a050e2603f80c685ff02041fa40ab83060754048807700b2115c22d8453244a02cc36c86db0fca1f9c3c18777015633246658cd706862a5c5b540ab80ee060c02c80b30db61f9c3bb87250dfa189422d862d08ae16a422980c3012202ac6a8838905fe0f9a055c0770306016405986db0fce1bf404880690cfa19fc05582d702922a6407280eb0afa049c62840ab80ee060c02c80b30dba1f543b48aa3182615f498d83dd0155075622f809100ee016433e81d507da11841cb8d3b198634cc0c291f51a6a17e49128cb301661b6c3f386fd0eee1dbc57c44618cfa10e421a9270872f060c1f681d5012201dc03480590cfa17e491280b30dbe1f0c3d18bd900ca0e5c66888fd09de141c63a80dd018d0e5e33e91f500ee060c02c80b3012219fc53c839718821b7c3e187a30db61f9c3bb8183012201dc23043978742019419e839694f319f4048867f14f2310433e91f50dbe1f0c3d186db0fce1ddc0c1809100ee2f842778ae1167e02c423283e6967f4b2c67483e7077e0ff46704a798db61f9c37e86d90fca1b0c0c1809100ee01a402c8005001a01c40a48145042e0b5c0a592bd14f2037459f4bd98cfa18b43128d5f0b524a6c5a34bd381ba06fa1f6c1d5012201dc02c867d017e10cc1f68d3b1a6606148fa84591a6a489465980b30db21b6c3f287e70d9a1ddc57c800517a64db466f4bd38cfe4cb411d8bdd04820ffc0474af9a7220f9c66f83ff265a2f723b7c67d23ea34d404880770d0e1a1419e800d06820514698821b042e052c69e8ca30782158c0299299085a0dea1f6c43303aa024403b806900b219f433f818307da489405986db0dbe1f9c3e187770f4607bc8fa876f17a62f64620846188be1a1c33e868517c213bc23083e715f24b2c996842c97c3359467583e7265a0ffc5f44bd983aa016404883ed086601dc0c19225016607bc03486df0f861e8c3b78bd307421b743ea871901860cf4007839b0ae208421f2c6db0fce1c9437e818300ee488c55183e517b11dbe0c1843319a213bc28285070ede31d25e9c67d01222f4c5ec8b4b15c20e542f68b4697b31b6c3f387770dfa060c21980bb017e024403b922315460f9c16b83fb07fa0ffc0a38d4f17d6052c02680a097a71b6c3f386fd0db21f9436181830176024403b806900b2001400680710292051410b82d702964af453c8b3f865a06f253cc45f0d0e19f434185312696067c5a041ef812219f433f8cc9153e0b5c0f743ed830610cc05f80770cfe115422c8d51199209ec05986d90db61f943f386cd0dfa1c943bb838907ce00141f28ce3265a08ec5f08241011d0e2613d80bb017e01dc1fd83fd07fe35045f0932d009a338c95980a285ff060c03b83e503df338c10b931b19510756048867d0c5a18941c181d50bf216a40f78cc3152a32ca0f7c1d50bf248941d5843700ee01a402c867d030602cc36e87d50ed20bfc1f680dd071202040f743898dba1f543b486db0fce1ddc31283830c5a16a421b809100ee0e246418a79254a15f41f38a97a7220ffc65a932d17a529e636e87d50ed210dc0488625070618b42d4838919061b6c3f38777075601dc33e867f1ace335c55183e70aee0b5c6ba83fd1af629e41e68d4e871319f41c48b4687db016421b83ab070617e436e87d50ed20bfc36d87e70eee1bf436c87e50d86060c312862d0b52024433e8a9707da02041fc833d2536320a1f6c45f0d061a1c29883ab086e0e0c0488077167e320c95285ed07d92a5e22f86830d0e14c4048867d0cfe35dc6488aa30a0e2a5a59fc09100ee016433e8005001a0d0c1c48071028a321c0cf8b3e85ff0e0c1c5838f067a0d0c2bc92a51acd07561c180910cfa18b431281d51a76330c0c282ff179b32cc5e4c5a9152b15f45a342ff886e024403b805908aa34d41a182ff0a7b31cc1ee42ff8ece1da43f387d50eee1b741f380b307fe) (q (ReplayFast.packedGroup 6 0x1bbc2eb80e107c6031c03e88f502e2176c4238c87029e2f8a1f2c06919ce31dc61a80e1025a03ac06392f100fa053c5ea430180ee01641f2830104f202cc36e87d50dde175c2258af88baf016464493791891128e16a813b01564c7c031809100d2128c2fc86b3194a175a359cd37196603841f18a788baf19f467381ef81c207ba251c3e5194a34dc2258d3286030c046b6844b1abd0f96673844b19c50c0622784591aa50b5604880690cfa0b5418085f9242e175c1f285030de10c0616a80ab057a04ec98f809100ee016418092170bae0f94378844d08a6339c6b082790945175e16a80ab00d20af409d931f012201dc02c8c49186a0f8c13c8c47094702cc54b83970db50f9633e938e860301dc33e844f0952339c62488fd01d612ac593822b25690b5609d80ab263e024403b806900b20c042fc8c1701661b6c3f3877709462cfc03b805901564c7c18085f9182e02cc048867d0cfe310416a4301827602ac98f807700b20f942548c1701660c0469b844d1a750c0636d87e70eee04ec25480ab263e024403b83010d6611342298bcf152e3582254c45b089e35aa1f2c13b01564c7c048807700d201641f28c1701661b6c3f387770dd6128e66f8d3719660f8c54b8d3485ab1b7c3e187a3027602ac98f809100d219f433a867f1546339c5b784f307c62a7c5a584a90946339416a85d687cb19f433f844f1a6e3104673413b815601a433e813b07ca060c456923b0a0607521f2c3e501560af4156923b05ee04ec98f8a7b16ed0f9609d80ab00d22c941f285f90e4a34ec9488d328e4b4c7c04880690cfa140c252c67d0cfe356c6758d7723ea0b5c9a68d6487cb01dc02c813b01562c9439380b3263e024433e83e50e4a1292592c13b01564c7c048807700d2016433e8b250bf2305c05986db0fce1ddc59f8cdf196634ec54b84ff045e34d259fc6db0fce1ddc055931f00d219f428186b3812201dc6bb8ceb0d662a5c6b24b25827602ac98f8063012201dc02c867d07ca305c05986db0fce1ddc3928cdf19662a5c69a808127451c9609d80ab00c60244034867d0e4a03740f747258dbe1f0c3d180ab263e024433e867f153e13bc16b850718ed0f962fc813b81564c7c09d82f724760ab445682bd07ca1c9453d921695f331149bc8c8494f701dc02c8cdd04f202cc36e87d50dde30ec986812d18fd1c9622c8d1c87cb04ec05580690cfe0af4186830f05ee48ec45682ad012201dc02c867d07ca485c39286f108a629ec13c80b30db21b6c3f287e70e1a1ddc27c8505152e321c623812d03592a5e1a1939094f702ac1568c0e8e4b0244934867d16550f9609d80ab055a116c694813b01560af422d923b05ee22b498f809100ee016433e83e50e4a02cc47e822b169523f633e867f153d1c9622a813b01560af417b923b115a016436e87d50dde14f46438c47025a03ac255811e8a7b1b743ea87690a790f9622f86830d0e14c433e8c77186a141c2558b2482771c9409d818303aa115c699413b8e4a02ac98f813b012219f41f284a599be34cc65991f517dd0f96055931f0276305c03b805901661b7c3e187a30db61f9c37e872501760244034867d0cfe0f942528c4119d6115c67144a5a63e018c03b867d0cea19fc54f8b4b09de0b5c282850725962dbc2528c77186a049c0df80e525511c960558725030606049b28c3c8e4b02ac98f813b182e024403b8059016623f436d87e70eee1c9469d8cb308a634d41a18af88e4b02ac98f813b182e01dc02c80b30dbe1f0c3a686db0fce1c9437e88fd0176024418082d70292002c9a44301a63e33ac36f87c30e9a0c0455148fd827602ac04886eb26ca19f49c78c3c8dd702ec048867d0cfe310437548f380a20432375cbfb015504ee055931f012219f433f845b08b2075409d8d331882338a0eac183030a34ea09dc07700b20754059813b0dd609dc68b46eb81564c7c09d8cdc83ab1154058413b88aa116c05d80ab263e01dc02c813b016202cc8df8c8104ee31da09dc45f01564c7c048807700b21a1c341819b0a6202c4059813b0a0e34ec13b8cea827719f45a040b198e61b743ea87690db61f9c37e83dd190604ec69a40ab80d202ac058843303aa17e490b934f088a110494e83e325124a446b241d5886610dc93d8460816302ac33f8069061a0c7491e80910cfa02c40ea86eb199a03841f185f9018e332c90b807f11ea176c65a46eb8156024405881d50bf2485c33f8069061a0c7491e867d0dd6347469091f501c2347c063807f11ea176c66e46eb83aa02c4055867f00d20c3418e923d012219f43168625070617e490b85a90afa348447980e1018d075605880ab00d249ec47e845f24761a1c341853103aa1baa47ec0690cfe0c3418e923b18fd0756048867d0a0e2d02058c0ab00d219fc186831d247602c40bc8c7e816302c405592170cfe01a4186831d198201a4055867f061a0c74187923b00ee016413e80b30db2085c3f28c7f193e1c349a0931d034d02c603480ab0cfe0c3418e844f1a4202ac91d845b03aa116433f8069061a0c740588d1c83ab06140bc8c8c816302ac33f8069061a0c7466080ab08aa19fc034830d063a01dc058827518e6347c1a183dd0cfe01a4186831d012201dc3b387e70eee0f9c1ff8cdd265a2f6a058c05901661b743ea87690e3231cc641800f0421) (ReplayFast.packedGroup 6 0x4d8211dc07f0d121a1433f924f047502ce36f80b280d701ac1f2c069173501ae0ea8069174601ac0f7c069175501ae3188625059601ac0c6819503af01a4344868723762ed45c78ca5172e4cb40b883ed16f101ae03581d580d22e2a035c06b00d22e8a035c07703ae19fc035807f047e008411d8241265a4c6c0c181ef07be01a40ea8baa87bf038422580c683ab01a45df8441172a01740ea41ef830601dc0eb9289250219fc035807f047e008411d8241265a4c6c1ef81ef07c7038422680c687bf075c312862d0b5201a433e8b95177e2ea48dd8a9483af01a45c585f908b201a45d1807703ae4b6c035807f0cfe08ec120932d26364a0437181ee8707004461086d083df01a45d581d580d22e545d68b9316f209ec01f83ff019e0296994808e80d718b4312867f00d6075c9c9818303aa34d46618cdf19664a442ed85a91a6602942be813f1551075e0eb8c5f25ae07ba0ebd2d703a901ae318862505960b54035939300d219f431686250cfe2e545d18bab177e0b5c2ed8a9b23764a442d4874f175101ae03580dd0c6218948df82c280d74b6c0eb838318ce314c06a806b0bf10e0e2fc92db05aa075c22d806b07060f8c1ef8c8d01aa12a21f1cd6101aa321a1efc2d7098a23f21c1cd3701aa32021a2c069171e03545d642d580d22e5a117c0c7004a049a0ebc1d704ee09d466141d787d6337a035c4592502116c219925f01661b7436f87d50f861c643a6806b248e0c3c22c9281045e4dac0eb8c56845f11649408cc303af073c639821080d71b6c3f386fd19be339462c8ceb098a0d12034c22f03ae01ac034867f25c20c32169c0590166016493241d783ae08be0358c5a83af01ac62f81d700d21a1c33e8685045e0b4c98f83e305aa117c04083f507f2352c66242d380d619f41c1929f05a50e0e11780690cfa140c31281d70c5a0e0c2d49225045e01ac02c867d03de0f941ed808107f20cf41a48c6118de4a841d38445071a246c3b487d50dba02cc06583df0e3a2f2a1f2c1d7045e0f94312862d070616a4035806918ce31bc62b82d501c215f403f8919018d0f960eb806b03de48940698383251201ac6378c5718ca15f409d42d580d64e4a117c22f05aa075c98f83e380d62fd40348c6718de0f8c96c42d5845e01ac03482d307c6319a169c1d700d62fd46378c5724f24b62117c1d700d608bc16a81ef07ca4c7c61482d287cb01ac11782d503de075c91282d285ab01a494882d485a7034c21980bf00d62fd402c867d0cfe318c63791f525b2319498d932d047601ec62a8bcb048202cc01c83ff251a023a117c1d701a610cc05d806b17ea016433a8b6918de09fc117931f24be316496c85d908a607bc63580b30db21b7436f87e50faa1f0c3c187690e9a1e8c5b8935309e60b4c9b7422f80d631bc1c18bf50cfa18b431285a918ae15f41f292d908a608bc5a343e580d649e2117c06b18de315c2be83830c4a18b42d4827f01a6117c219805903de1174635891b01661b6436e87e50faa1e0c3b484c283af01ac62f85f925b601ac11781d718cd08be22c82d483af115411783e5263e01ac22d81ef08664b6c1ef8c5904ee075a1f2c45507ca08ba1f5c27b19690f96035845b03de10cc96d83df18ae09ec0eb43df80d6034c63343018eca1b0a16ac06b18c508be0358c6483df062c63541d798e604ee02c807b0d760f72052ccc3196619f431686250b5234cc2be8b4481231f3c3ae875b062d01ae04880a50cfa01ac4c840b1a4a61d9a055c3fb08fd029605280ab012201a433e8d07027602c468a9235197207bc67f81d708961adc66d85db043634441e28adf00de263a0f7d23519723454344867d0c5a1894342867f070615f42d48b451532085c64d82250bb608a46818a0f0e3a09ba058c0ab014a4b6c68340a5816210dc21d843508c2029491141d78cfa49d2058c0b1015607bc09d92350d5633fc0eb807700d2016465c822f016606149488d0c845f1b6c3f38777259219f48fa8d03012201dc2ed939107d60d0410d846319f634441e08ade827702ac048813b015601fc9178cb9044a4b220f7c0b1015633fc22c9361197215ec2f940b18156024433e862d0c4a0e0c05881ef246a1aac2d48a95197107be0f7931f012202ac09d41ef815602c404883830c4a18b42d4867d19722a5468a40b18bf202ac04880b1263e48d409dc67d0cfe4c8454f40b1870602ac048867d0c5a189405885a90276060c0c28cb3197234349b3857d08a62d142ed8d02827702ac05881d700ee0164059813b0dba1f5438c81ef0d564b1c65c41ef815602c409d822501220e0c312862d0b5219f433f8cb9264234542be8a9883af48940eb86aa816302ac22d80b1030a3432058c0ab027602c413a8cb8816301a433f80b1061a115469c807700b214f4059413b81564d9a058c455015633dc055807700b20f7c05880b281570244034867d0156018c98f813b08660b5418085f9269e0f94659844103de08ba1f2d34f012201a425292910edd0c0616a8433070610f4221822f07c617e4944422f8cfa35ac6b0822f09fd0b56219867d086e10ec21a8461244613fc9b0822f1aa104ee055813b05aa060c456923b0d8e075216ac13b01564c7c031809100ee01a402c86890d0e19f433f82d5094648ec186830f057a0c042fc921707ca09e405986dd0faa))))) (q (q (q (ReplayFast.packedGroup 6 0x56264ac53b0bc1324e352869e899f122c2674bdf80fa2f7a648c0170401323626f84d899130d1c1df91e6990f01340504c8585fe131c1a481c69907013c1034c81a5461d9a63fc0d301963ba2091c05b09561fc48f2812298ef00f402d80cd18ee047463cd2590d9931de0a9808a98eb19141034c7389ca05d2635c03b074e0e34180c30100e1319e89a83a72259318622785f68a67179c217452d8a661a3c2964bd581162f540d44c5f830e4aea62dc0cf0082100c0474c5580920442629c18d06420712628c5270d3d31360c781c4989303841434c47898213ea2cbc44d0a0116462c885970c7131167ca812b200531060c781bc85570aac15a8c3d86a60d4431c4c3b80f209dc9224c358a4a11ea619c31d184130c6199832b0d3d30a622583989683098c5a04c2181c20a2a60cc3c10731305e21c87749827158c2ea4aa3809e2a8c3e04c0f864e1a7a601c0350762100c0388c01a61e02325fdd259247d2f9618682ef17c90fb603083ec97eb038423f4bef86424be25f5c32105152fa616b818302852f9614a91ee97c7065c8e74be1867e0e2a5eec05306f12f6e093802d23cd2f660d4808d17ab4a8c3874bcf869a0df25e6c45b0bf52f2e22b839e9793115c1ce4bbf832629ea5ded2c303512ed61a38bb388ae479a5d6c02b02212eae0d48711175349ac08e4ba5880602325d1c02f040d2e8622591e697370f048f34b978b0e0e7a59fc563167d2e5608f91e300212e4e2b186690ba92e3e13382650d3d2e2e39f87e897130d1c8f34b818cd212ea5bcc4ab02452dde3ba923e96e3144c2414b6f868e0e7a5b5c02104012da61a38398968b0cfc1c64b418842028a136c459018d09a6136869b04d12cfe1a383c106f92c9e3c1846a964b012c06b826515f3058c04f4adf86de178c8da85669557158c1be4aa9861e4dea551c02b02251abe92c86ae953f1b4493592ba95370d1c1be4a998d021d6c189434d869a0d2c31c4a978096099c21280a2952b037c23e4a7b81de049a53cc3c70739283e34f856104ce080a4c7c12d0d5d246633485d28593012499542c1858218ac16448fd80364722052c075014923d6066928e827710f409d48ad80f24c1a3fbc0d315551fd603d8a96846709ec11947f380be4b1a3f8c43f24f91b9e07486e68fdb01d498947e78c86474a3f2c04f23e104760bd811c87bf01941ef42fd82f60bf23eec43719051f5603a92288f9719ec95847c380d246ea3e0c04f04011ed633e91d48ce7190c339407180b201c22f0c6770bc1177e33b85de8bbb19dc2ee44cd8cf21332264c6790991155631e85548aaf18f42ab414380ee050a047c075011d08c603c8230828b01dc0a2414980ee05221c6c05f0719022e03a808a87d301ec1f4438b80be0e2a1c8c05f07210e3e02f838e828f01dc0a3421180ba0842091c05b0245047e02d811e8243016c09043e780f60f9a046c07501190a8e32082a28543190415042a58c820a92250c63f0941127e31f849e893b18fc24e429f8c820a7a267c679099d0b7633d82dc85b719ec16d465d8c76197224dc63f0935156631e85588aa318f42a845538c7a154a37bc7dd0ded1ebe3ee87b48e5b1fb439646b18faa1ac2374c7d50dd11dd63f293748d531f94354475d8fca1dd23adc75d0eb51cf63ae873c8e631d74398470b8eba1c2a37cc75d0df11eb63d787ac8f3b1ebc3ce47918f5e1e42384c7af0e111ef63e587c08f031f2c3c047738f961dca3dbc7cb0f6d186e3fb861a8f4f1fdc3de47518ea21e9a3c4c7510f111e8e3e187a28e271f0c38946ad8fce1ab23b0c7e70ec11a063fa86808fdf1fcc34047d18fe21a0235ac7ef0d01186e3e8861a80231ad400846b18d620042356c6ad00211aa635480108d5f03ac02d86ae8dbf05e436f48478c824b7a265c67909951f3e32191ca8efb037c8e243f181020fc2053c07d014d028e03e80a28ad319142b443f381020fca1fbc08107ed08560318214847f01fc11f423980fe08e211ec07f04790b8e33f82e28cd7190c33544d58cfa135226bc67d09ad136633e84d889a719f4269439980ca0e62050c07d0141027e03e809e824f018409345678c8a159a2b7c6450add15ae322856a8adb19142b6466d8c8619b2338c6430ce119be321866e85d319fc17442e58cfe0b92170c67f05c1136e33e84da873701941cd439d80ca0e72252c07f09491dde03492be8edf0d3c8eb476980d22efa3a7c06917691d360348bb28e5f01a45d6472780d22ea2392c06917491c760348b948e3301a45c946fd80d22e3a37dc06917111bc60348b808ddf01a45bc46eb80d22ef2371c5e30d3d1b7e03b80e9029a050a36ec41d08fd1b6e39c816d8f961cba0b5c16d0d3a05aa36cc5e704d51b1e363814f029a3a52363cec902a23cc2276c525038112b627684ac8d6f057402481148d67064428a81be873f01941cf46ab8a2a19d60c885008be747a428045d981be11fa2ebc7510ef915ee251806b0cfe0c74634830c8a7b1b3427fc7e50df504760738129023913ce13884c381b20a2a254c02d06fd129633f823e894701a45d0446183ee46ba035c1d507ca0fd403543f981ba0a1a1fac0dd03de0a2a1f6c18d018d07be034832d1741075e0ec820680d70f940348ba300d22eac0eb806b263e01a45df8c19172d075e96b80691746075c0f743eb88b2) (ReplayFast.packedGroup 6 0x384c7e7812d20b54d4e06180b726a5425e402806300260084103882103ee425a9a9c5cd09054d3e10b90aaa2d30b347849169269b030c06085009e13030c06085011e114d2e9a093451b4601849a4c1291b794d160308de726834d04096812f1dfd4d06795933982563eba95fcdc5025236b282ec01f002604427e8c12b1fcd3c2606080b7257e3c247dcc2cd03893c264158f09257e19a47dc92bd1cd93ee6031806120ba3ee47e852bf9e124afa996c12d20e14ca606080b72637071417981bea0bb04b482e4fb980c2086c8054f098182030c28093291be34c6c06080c30a0220ac05b8061003e004c6f88dc9059a07147dc812f02223c226f8c0c101861404415932d059a37c2998c8d7020222126f8c0c10186140405b801f002607146f88129022236c2996c0c1016e007c009812b025a0b340e281111e6d38560318061003e004c70a8fd1025604447ac53298cd20f3c8b253218bf2169a98ec06522b14c6e060806300c20b0432882c724c20a541865315802600842f185e7041133a617a8ce8918f13840b748b3918e204c0d288b2a62704b40978f04a61b4b541be53098d3e4c1e2738378a1f3019403183ad043643e2980c5bf10464b5441052fd816e0a2a844c21b20a54176031905d1be2086c84452f785d60ce240bc83f102d4bd644f887502022022979c4e10d3d4bc60318f391e4a086c6cd52eb9ed6368410d8f4ca5cb040495c92e3a38a4b9a970c06500c23f9471d812d20d94b7e4118813070e206a96ec06321a94b6610b909ea5ab019403192cf8a821692965c0651c76085c85852c980ca4462963c0130042081a95fd165257b030c05b8482a573040490950118d2e404295bc6c90ed60eac1c5800500e14ace11f823925630a54950c2ed05c514f6067818502a213145d2853d25414ab63b18778a3bf477c1cc52ab88b20e62954c0c501760712953c413254b0d241f852a181d205440a251b385de46ca94fc4c502914a761ab8638a53702dc05a834900a200c2948c27504214a3e028837ea51b1e343aa528b995649ea675c2eb19d5291e523928b127204044eb528b81fa040c4bf4a4792a626e407f8a46902f1ff440b8103100920fe4408831020220fa440c0ff01fa2202117c061045d4a260318215004e031a8f5c6a523d54a061b0927f8a76154293ec60b0c1a472a93dc4e50a6149e60c78388a42f17d490b44998c2a12642ab52778f8a181292bc54124ad49d617a85e7013a09ba939c36b06e600c2254c017095149c63208736a4d3383487183a721c9499e86990e70bb643c2932c5ed21e11f1e3d787c6922f16cc48b52638c9e4986351866ca4bf1fac308849ca4af17242b352558102493e27084d69d47493c75383fd1d45493e1ff84011fe9492e13a8774a493345c285524588e614d291fc791093548f60888172a46f139c21652359e563c540a78e8ca45f1f6439a92e6997303ec65c522980fa01fc13782690bca46ba912c7b70e714866179807d2431488e791814f1d091cde39b8846a43718ec64d4ebf8a76154a757c07f1d5e3afc0a781511e4d3afe757807d00fe3a240a68ebea43313940dc8170997318ec3f786b50f2232e28f8c5b90aa5475e1f084c8a3ab122c24e51d3a3a6475440381031031475607f80fd1105474e3ff8835020221028e5c49d23930a848e2c73d0f2546ee03e8025002a04440b551b58afe18e2808cc7504e11f263e487d09e271f443db85509d5f01f403f8eaf2022054c78951b1816a0a2a8d7c015004e081a814c25f050d4026241842ca0070a3c8ec4fa1806a01c498787d48d831b0424e4f95816a0a1a765c48b1987330c35a4ec999aa126a6bdc69d067535de31d86570fb21ecc3f5860f0aa535be0a88eca9adb078410a4d6ba6be48cc95d41e783ce07a431c4cdb99b60bd40504d67817212026b2c0e10901358e02e81cb0d5130661a38c189ac30cb41414d5f80f610fc3ba4d5da05a10048144d5b84f6062c9434d598092354e06c82510145354606e818f018d353e27184110d3d352e19682849a9303746a2c191018d35067b983b11ed934fe29284b69a7b112c23f4d3b849e34e60ed823c9a6f14ec2ab4d3580a62f3a699c3ff07fa3a42698c6bf0fbd0c06180838a988b3114698812b2012176c7ea4d319ec2176c7d04d2982563f7268fc03507fe023268ec4c507cd050e0c080eb0285345e3d687ee89fb13f474a4d1581ce03ac7404d11868e013421280a30bca0dfa5b6c05b16d9343602980309a0f151c681c6530c7133fe2b685e30bca029a67dc4450ae60e32670c45119c133de1318cef81b2028a676c33702c21a7a675c30505c933a6273809d02e9339e2e185b914cd18062d9860099cb14e42a941158d461a7a087c115002e043a671c0db090133861a78398870319043e8437786ee006c1c04cdf8fa21afc3024cdb81b6028a66bc04d08260d241bc4cd58f221fba668c78b0f66154430a849a999f1f443de85e08e831d0490292e6999b06e419b4ccb89c21352664c5450061330e3c6849c99731f6c24e860b0cb532d60d2850c996715142a18030995b0bb434f4313a5ee0c4a655c1b70362031a654c10302b532963de87d099471a04303865a8f371fa4147873f05b91e063c0879a993f0a3c16e4c9580f601e464a4c9ba5de196a202c4650809056603b80750346)) (q (ReplayFast.packedGroup 6 0x36a40308f0303120fec20e8e931e32129e09680d1094d2dfe1d088e703a6030c05b806500c2008c0098b7f06f20fec20e8f8d1fca3bc40c492e109054d8e39e82a4a5c3019471d80cb00c23f9429292e120da129c81c4f8da0ba2dfc1d088e703a6030c05b80611dfe12ac241852511b2206a6ccc4c51e292dfe5bf905d1ee52dfe5bf8013003e0eac0888da296ff019482e8f6e91cf4d8c1d08023003e004c47384e309ca0de40898d9891cf239c9b183a1018602dc23e841916fe36660328daf1f1a0e9c7c24b7fa6c60e8447380c3016e4dd423e44a781d6129a473d36303a60194010938b11ce4e145bf8a9f231a0ec46cc917891cf4e449ca936b00c6008447383a707564db29cac0c1016e05840df5391803e004c272810aa6c74d8c0308fdd03a64e449c9c4ab11dd4e469b1806522694e3e06180230af24e3691c806aa6c741746d7905d27163d0c1d080b7271a0e9c9b18f85257a30847ac91eb050d4e360328f8ca71701946d78f8d07563e5a9c4c0651c82455c1d59162a6d74d949b55193a2f20ecc8c95387874e0eb48c348e780c237bc7358dc70a0e12ac473538580ca396a9b5c06523e639d29b2c3ab075a46627cfc01f00263e7a97ad2250ab1186e1d0861aa2eb096c3e04f59818602dc7ac512f803e004c08950c3803e004c0af810a9f47008c00984e306f10c9e1938c209f3f0bd40894f8f8ee60eea7c3c023002619141be4f59883611fa70fc43700ae3d6470f807904ea1dd436685d5018602dc01180130bc617942b080a307e637f46c58e4d04860ffc0474f59804208e42f285d49e8f02dc1434f438186008c2bc857a9b23398c2008d909e830a5417141d3a0ba074a701c02300260df42f183789b6345d4619912e9b4b11fc2f185d49b334dac10b90c296ff019403190fa953f46341da919283a7074c0328da9153e3e2c1da8f911c2a018c7a883a11556085c7a04b7b87422dc6011801306f12a7e03281d31f1e24342898f8c921b0e8495e41d38742030c05b81d307560eb44868f9f1f362dc47d1490d83a60e8448692bd074e0eac7c18a9f269e3d0a54fc063042e3d52486c3a103a60e9c1d58063121a2a7c7aa93651f052a7e2898f8500c62aac701490d80c63d647c38aab042e3d1a30dc0c3016e11fa253c14f153d074e6d883a103a60a3425e8dae83a7018c6cf80611b2e368c02b93851b3636bc2898dad1c2a4bd421b83a9074603544778387094e12bc0e987b10c3601dc6cc47b180c6367c05b827b1b4a4cbc6d0461b82f61b8435c821083a736bc6d1866916fe018c6cf8b7b0396074c0e88d9d0f621f5c2b185550cae24320e8c1d303a2186a9c2c5151b5d4e0e32985a8a6fb120c6d65379874a393a9bbc5410ad14dd600f801309ce044a9b9c5d50ba615042b65371816e17542f2828691eb01dc47a536f85e60b3a9b6d0fd23024dac10b90c8a6d7158c64145a789063e6a2d1c5a70c4e168a9b3c0c1016e07129b2caab042e3d0a9b1c023002619141be8c10a01f05ec8075361a2ae0eb48b5535d9fc604b4835535ba2aa4d4e1d3914a9557008c0098aaaa5bb4b6496e534f8ac64b1a80cc56304ba081254fc035153e023275aceb5203205447634eb582a6053475a534d80ca01847d9812b1e5d09861308282a697179c04e8430a68b0d0c1f3522f8fb23c2639a829e9be307dc4234dcda45e19726c1c8b31b3635f46c0c14f1b3122ce4598d8302a23732459c153029a3602412c0c1016e071446c47fb80ea01ec3fd8d89082638f2146cf09116620946f88669051a02dc9a2828b25914d1605b83ab051638aa411d2611c750a369a288b31be2197c33485ab00c60184163828d269617342e5880510424d4c411534b90264d164598df10cd2209406080b7003e004c0e2811111b14c760328e3b0752391297ac0651b660ea46d4526580ca01846e583a91b81425e0328df3075237aa463c2ef118d209616688890d462094336864f269a208c98e8063212e43b27bfc03b00e20da43b086c4904b3dfc4448f090186018c97a85cd0b96208c9a288250bee49929a2c0c30182004c01082170a02081c85b52f5a6b2204a7bfc0c3018214047214e1580ca38541d583b11efd38560328da90746369a46cc0612695222603088b3210e19a403182c1060a030c06084b70a02173470a8889003e004c08892f50336236297ac0612682390a46cc01f002604449a2832125e9222600f80130222236444481011eed4bd644980130042081c00f8111269e4bd496c8db0a69f190433d9248a4c30eac1d89146a2df320404650978aee45ba843c651059a49827e7c3ab075239e27abc2071e8b179434f48b3a42222ca701cf57042e3d12459c0c1016e07149ae935b1e12117c0328e0307ae22cc9a690869c0702dc00980211c06204c2e6828b040e4d3c84b4e03818202dc0e2801300423f3c10b8e03040e1734459828b20cd4d769a68e72a6b73c2490880c1016e0714827935900ca01841d58ffd025a41fa9acc467103d4d5e3a9831698d70cfc635535580ca018c86b535383ee416a8b4c2171c65416e6728fc5a44a0a7a784d1691e1202dc7e280b720b6085c10d935526a60a2c89c5353802600846109353040e42aa9aac0b7051644f282dc0b700c60a2c86d504f816e3f161458e329c0701847e28e03025a413a7e7c06300c2) (q (ReplayFast.packedGroup 6 0x2dae0098b6a91d30cbc14148cf8d3a1a5c34d80650e4e3bc46da8ee68b4f019475a44f18a0a046c0e9812f01a206a41dbc1d304c3052c40b411b80ca1c9c0e983a1016e2e9c71d811b1cb6233c6f583b709e2396428e85a7019a36347178d9711d20cbc13045a78a0a01940308dc10252169a278c50500ca01846e0817b01ce04a408f926b0e22035427881a891cf054c4734bd980f2073c35648e7819a0232467c8e726ce019446748e780ca396c29280611b82145472e8189181e239c0dc82ce91cf019406080b7037a233e1968e2e8237019408d8e5a87731ba437f411b80ca0ee41db81d300c2370471d8ba70e4e0e84011801311ce04a408d8deb0a3e149c6078bd90d3e31442f385e506f617544674c51816e01946b08e2e981f019472c85151cba10e4293851f00c6383c5d387270742030405b80570046004c0108669119e380c1bc869f07f60ca40de814b02c60bbc17a8d8d047a01d401e80cf011a38845d5d24b0d99239e5d588e697b30ca41674bab80ca314471d48e780ca0ee472c83b70a0a074c6f580d50b4d205623188148b83380c34f453d808a14f22d3c06500c237040bd805717560194278c14d1bad11a60a98bd887730edc03280611b82074c2348deb02520ee49c280651cbe38ec27888270cc216c498044f180ca170472f43b980ca0edc2348deb1cb616ac0e9806500c23704094845f1c7619a42d383b888d301942928e5a876f01940e98e3b00ca01846e083a1018202dc72d84bd051a4af472c83b71f7237aa1dbc1290a0e207a0e9c3a1018602dc0e98483076e11a403284f11c7638e41d18e3e89e311a41db84f1119f01944328e4b1cb20ebc72f48659e0239541d18e6e89e3239c60781d3876e11a447381d300ca13c44328f1f119e37ac628d1c11c5d233e70a8da5074201844728f651b4e36fc6f481890956149462890c31e02393c35b88cf1caa362c0678e1f007e37f42b085d49ecb3d94292905d1b353d961d18ded238238c278fc865076e11a447380651c7638e46f383a30a4a38fa432c4f1076e11a447381d30742019443284a3173a368c71d8e3907460cfc71f851d1e3e3d946c48d9702ce44ba7b2c6d7018602dc066804108fe0fec046814f1ba53c7e0328e3b00c236f4255844301864ccc1c885710afa17ec7234865876e0194432905d1b51365e291869f11d3030c05b842108fd21960e984e90336239c23483b71c2a3c7c43283a100c241746d38d97074a12ac6d988cf11d1385600f80130a3a13940858e149e3f074c47288e708d20edc4328da50d3e148c9c98f0380c236fc1d18dc49e030ea49bc4e159c2a36b2472c4e901860184011867d0df615e425587c311c9369600f801302222df2474c68d0d32369429848cf803e004c32186690d4236cc72a86eb11ae04341b0835d09ca23a437188ce982b0e8403086fb170a36fc1d183a51b8a372c28e85230cd23052432c0611e0221946cb8dcb225e19a49b74f01874a41746d34865804221947808db322ea38da780c69d0d2e1a2434d8013004219a410091eb059d2196255869b07423c0434d8db31c0a15bc7cf8865110a07e44744db5865e3082278c3b700c641746cf43b780ca018c27883b720ba3d4260acda50d3d0ede278806911ce01946da83b71e0614742918c151ede346c34f912f0026008417a82012595305628e806520ba3c7c60a8069065e3d9278fc06518423d92781c90d076f0edc1d884f100ca41747c54c51a1863142780c66926e536d66da83b7076213c423483a1018602dc032935b08fe179c14391189b6b0edc1d984f11b6a02dc0328217226e40a48624db591ce0edc1d884f10742019433493712266369606180b71b4936ae29292bc876f13c423488e7074201941db9177076a01948a38b8122f50ede1d080c3016e120c032846909e2018c879821b076d2dfe2a08566876f11a4278806500c23fc4473852520f204b422f914722f60edc33485a78ee6209c3ef865c89e301bc0e983a111ce11a41d383ab075a13c42d387518956206a2d3c069018602dc0318061003e004c7f18c3f1fea3c047e58ff90cd2209c241865d09c6148c3ec873502162014973880905de1a7c10b93151f8113c61d583a708d2074c1d080c3016e0184037881b095611fc7fa44698742008c0098379003e004c0888468894f01840bf81891b7111a61fd81d31e062dfc473846909e2169c0c4936b0ea20eb47cd841d0a4a3a7479c84a71e3d1d460c484430186018c02b8dad1b3e1d446d98407083a14942bb8dab1afa366c3f880cd25064a1c13e85f91b694dae0e98f0311ce2dfc23484f10b4e12ac1ac85ab0cd24dac1dd87730fbe1974476536b91ce2dfc27883a11f0e138c334936b074217542b180631e9a4db610b8f3ca6d71bc4782d3710f61169e27186f107423e1c0308f051eb2148c34f83271df913c62348f0316fe0e8447384f1075a169c607c3a123a11ec697e832f865e303a2d3c0c3016e169a278c0c3016e4df2234c1d31e06110c5bf88e7074201841d583a91b2e36cc25584690a0a4742234c75108d213c23a8c07500f635f42098daa89e31ec40308d970312015c0cc875109e13c0e5bf88e700ca3c0c82e8f8b00ca36a41da8f9125c319a47f2c3a109753e3618e92fc9e07239c0e983a1121a417403285250046004c797837900ca) (ReplayFast.packedGroup 6 0xe8425f86690cce425c994869e974f0e84701802300260de422f80c1016e2e9c8e684e7097e06fc334909697531b341a18d62974f008c00983791c0610b2286cd170a192dc628e85230d3d2c967a180c3016e19a4610937109061754143851d0c8a47aa421c17b01ce210c9358711035206b40a9830f18423b92444c50502f6034403480b700261b74421926b0e2206a40d6821702960c3c04f828b19f22e3c85148438236317c6d847fb9f0e350a356c4970c710e0e0e98383025620aa1c2c153029a3ae21c1c0ab07061ab41c2881a8d5b0e0c0e986ad1bde083c05587f902f6018c70980e7074202dc02b811d0dda1fec93680d5019a39ac6c98e330dba394419f804517b2389412882868ff7018c709827b1c663e3472446ad841e17068e08e3288231eb43ac43838156074c1d080c1016e04a46f783831ca20e8c7358411038a146473984ab266110465d392bc8707074c0948def175e1d3410783a1018202dc0118013070606fc0e2932906624c241d08e0287070e847d18e03175e1d3410787b11c65083e0e9820f070610440958e4088230e0c0308fe88707074c07d820f11b202ac1d08061070636f41d58dab1fa10e0e0e980fb041e236405583a1018202dc0958411070612ac7218515038a222425e441183a603ec10788d901560e8471c83a31b5638fa1c1cb25041e074c0958b9d01f6236425180ab0742030405b8dab1c7e10dc1c18825037a3e8c29385151c8606245b883fb0ff617040a580631c1a015c010816305ea0bbc6c4823d019e02345d58e1c8707018c10781d3025638341d080fb11b236ac71f8ba91bf6072c5928023002610441c183788823083c0e980fb11b206e442180fd11090e0e10781d302560fec3fd80e701f6236405580c1016e015c0df814b09ce1ab421284111b1238f4067808d06860e0a5d4c20f03a604ac1d08aab26391ab6031820f03a604ac5ce80fb11b2128c03093290d5a1a7a592c063041e074c0958b9d01f6236425183a1018202dc030803d008a010c6c48e391bf6169c5928a970d3e149c0e286ad864a0b02107c0ab03a6004c010820f17d638fc1d1931d1c7238ac356803d0086362480c8dfa8d5b31441fd8c43041e0e840e980611b7a039c5f58e3f01560e8c71c8e2b181e1bb49518ba9263a018c7068b9d094602dc02b8e03155637ec0e586ad068638f42078413186236240679347011d314610783a117d638fc05583a316e238e2621c20f01562fac71f83a31c720e843fd83fb16e1303e5d4820f01562fac71f938903a601846de80e70236390c28a846712092ea61078beb1c7e074c0308dbd00ae379c06a8467175201846de817b0e2206a40a68dd297d70e8406180b7090601841078dbd0156206c72084ab0a26390a36ec0c3016e1b72107c06d041d169e011801308460de2107c0ab075a0eac0328063041e4d6c8749167042e4d3c859420f81560e9c25183a1018602dc031820f229a34648718217215e445c1438c2104be120c28e91ea841f128c1d0820f09e24d3c96e44f19eb23e1c06180b7184211fc2418287083247aa107c3a101560eb406180b7041e4584203847e841f02ac1d681d300c643bc8918217217201847f680e700ca4d8401b83a100ae01ec21e8343041e1bb46d5811d20e5083e0308fed00c643bc05b80570d5a2f64107911524da093c0bd8187050641cc190914482370624255811e8157046c964811b015613c405b8bea89e3018403182c084c30bdc160411b8156019427891350742169c08d80ab09e236ac607934f04c130ce06080b7002606f40df809f0142147c21291ea981f13c40329137076a43e22d3c0ab023601941d085a7232636ac55445a7823601940558c0f25c2169a607c4f100ca0e846d58c66974f06e440b4aa995520ec41d99190955345dc1da917a919f096c5b545a7a2f20ec48c644f1865a4bf21dbc0c1016e4d9c0de851f0a4e09960b1869e8157046c0e9806500c602ac836905720c609947a3825d076d0996032806320ae00dc76380cb0b4e0994368808b04822dac1dbc2172095099603280611f66039c031905701f64d341d0926b042e317c10d904b20ee42045558c3320f20ec483e40ab81560994032913302360e841d883b504c201948948aab226d0996132811b03a6019439380fb016e018c2788ba7076e346c87288cf24c2139463992cb152e324c97d43b78742074c08d83b7174e0ec41da84f11552019439380610046004c6218ff11ffa3ffc33493071e092e9e1db80ab0236074c03280611ff62aa60738aa925f913c61db811b03a604bc3fe42658236074c0328727016e004c34d86970d3a13c40a5814d1d6a027c13290390f620982278c11b03a604bc3fe82f305ea02dc27848cf8156046c0e9812f00ca4d648aa44f185062dac13040ab80ca0184055817b02f23e9a055c3a1018602dc055848284c301945d340ab8236074c09780fb016e004c27880ab04c2233c66d87fd016e0194009802119d20a1c1008ba6919f019439383a100c6233c6638c0f21f5233e130812f00ca1c9c07d83a1018602dc10b88cf181e1ff423f80b700ca33a420e828718cd303e28e8d96919f0194009802118ea329a055c11b03a604bc07d80ab18e60edc3fe40ab8236074c06880370e1e4a8c1d080c3016e169c46780ab01192e9e9aa82172149)))) (q (q (ReplayFast.packedGroup 6 0x305629d8cce981f192c64d4c038cee29ba3d8c8e50f612fee2d6905a97d7060c61d420f81a2083a5ecc69320212f5606992b6977742248344bb780ba356a091c189024504ee069813a8dbb117c36e4bab81ba314a5d4c12f26712e9e1d68f00974b4e1c8c94b87830a4a7a5c1c0cf17492dee0708d3c9683033c60148ad84ee22b23fac43d0fe91fce13c87f28fe3017c3f846e7825e1b9a3f6c0350fd912f602984bc881f10d420748e7807a239a592c4e726952be62d68ce495cb036c66d4aab81b62d0208ec05b02391f5606587d48f6b01a43da46738d4219ca480c0770cfa01ec63291f518c601e462c931f18ae30b4637862d0c4a2402472c0c100ca1c9c33e80c311ca140c3a74a9f882e0964486c90d014626e600c82389357135431b91ee923701dc03c8c9e921b02ec11c802f07e524062be85a9123523a622b8c88911b2254446892091b706e493d488d911a236c64a88710bca244a46dc6770c823292446c6770c82222603a807910cb46ac124484383ee47c241fc02b002e081a40fc0d715f1205631a85a4901f1814698865c8ff718dc16347f9a46601c23a8c1cf25211bee8b091730bb644521c2c3851ade407236ec3ab1551186e57385ed15d1169e32985410b3d13c627891f28a4747bc12791f88a1f39d4278d365153d12fe2e285c315c912f6127856303b60812253c0cf08760292234c5490061103e1a083fd07cd0ede2c392aa8707078411c420f830204b45fd898e83a7074c4d181f71355074e0f981f5137102ae0408061057e0aec0f1863906ae00c202bd2430291010e0df91eb037900460308043002202ac02b83a10df60eac80283a71fee13c47ee405780c2371a021c0610022083c05583a100ae010c0e98db91b5637148e8926483a70e8406180b70046004c25383a1074e0eac0e980c1016e01842738383037e3ed21c1c0611b5610647d841d38742030c05b848307420e9c1db83ad0756018437d840e8087015c03080110df6083c05581d307420e0c01b83a707560eb41db84bd097e010c95e840fa00e19a47828fda80870e840308043083211a2021c3fb0742018c03080431f9a401c7538fa9081e2aac03a88e701d240045d48fc2897f12f41d084bf0b4e107c02144bf8742030c05b848307420e9c1db83ab00c21bec02184250f623f6a25ec3a1018602dc0118013094f11f41bc8042870700440308b83170e015c10780ab121a37141d4926508ce19a44808331a5de197202bc011041e02ac0e9805707060cc21dbc0611f0e30fa1c1c3ad0a2614941d0806107060edc0bf900b164a3f7a1dbc061076d0e0e1d6852500c20e841c183b79f762c947d64383875a0e9c1d0806107060edc234cff9164a3f621dbc0610dba3aa45928ea0870704bc06880370a0a11a41fd861a8663015c289852500c2004437d820f0156074c1d08b851b723724253833116e20edc1c18d7e876f110c03080b700261b7466d8dbf07f610346db833f1b8603a40a684c507ce49040a2438380c2004437d8057170a02ac107833116e214942898dc9094e36e428e850503a600f406681530706090417a883f17a90e0e0088061170a1bec10780b711d236ea198c3a10d363d6460a405780c2004402b8dc50742083c37d80ab00863e1c7d192650cd23c146dd4057874202ac008804300c2018c1d583ad200e3f3455582171f85010e0308f03074e0eac7fa401180ae0e0c10780ab00860e9c1d583ad00220cc48c2866907421fec03483b72256460c9b8850f174d015e1c180ab0086074c09583a100ad0cc61c183a11b56074c021812b01560e0c1d0805703a6010c09580ab075a0e9c008838301ce083c1d080630a0a148c289851d066203441db90f71112210a1dbc1d3008604ac3a880aa866341ec5929060808700441c181d3041e02ac02181291fca0e84334886508be36ac1db83a51bd1010e1c180ab0742010c02bc3310979010e0088383041e02ac02188270cd2219440d85130956394c1d28e7880870e0c1d08655097500461c1820f25c200441d08383041e02ac0e98057008604ac011801306fa12fc96a8661097512fe03183b7097e15dc7088dab1bc512fe46d810111190ede7378dab1be50cc63a8828c80af074c09480438706083c05583a10046004c0218661261a4b7a021c3a109760e0a008c1d3066204a440a83a103a60cc40948467103e3e8c06a817b01560ea41d58f87041e0fec25f83b70dd6365420984251cd238dc008832f00864bec702401181560d0c1d583a917762edc0318e1703a604a40bd80d508ce12fc6ca86eb0ff2039c10780571c6e0cbc97d880f1c0a072c00891e318be46e225fc03d08d10ede1c192e1041d0cc605583ab07420e0c10784bf076e0cc48e890968663030405b802300264d9c0df932906620de4196938f1f0e139c34f84251b0d0ede25f80ab07520eac1d08f870706083c7d18bab271e149c5bd8bd91b2a30cc21281b9076d2f667c3866917b2157c2ea4bd98cd24e3c34f8ba706520edc6c34bab87560e845c09096897f02ac1c181d3097e083a198c33126cd2e9e19782ce897f00f41d08b8107423e1c1d58e030046030c0418ba70af2004c1bc840f097e0fec0678075075210dc06080b700c6015c01090971c2e149c28a8d4f1f9e0ca40c481bd02960bd4177808d047a1b349258e28897f) (ReplayFast.packedGroup 6 0x203a577c63f0f91183608891ba890b1214664860c8f9b1eb43e647a989c20bbc3d44a6d809a05ca324c46519bd183630682ef090a138489982950c923f62531d2730acd298624e8ffb24911836306848494b30e0c15682e0949f43cc26c49b986b23b224d5c3730ad51f6e0808f008f5318dc324c4951fca0064897460d85de0a543288fe5005e412a284c5f5227d121687d860d090a31643248a3f14c629b423286770a11192632482ef0c1a121462c84e10fb613a46018a4d0f52300c924490d81761402324c48514c219dc62c8648890b3ae424247a9833632e40b744858c82121452789b88a131fac3d484e105de1434284819b09d205c44d5890d09ad293e87d860d149e1f6a528c67716cd293e59182ef09d2138414a8fe5003246ec07d8b0708ca14243d4878b24bd26e62428b589213114c1f9465b86ba47f2242c2ef0c1a44cc27090fb0fb613a432d890905ee12143208b2120ee2ae2484c2ef05ca01fc904465b85de19044848ac116ae19dc8dc82f72411121632090630cb6328c07d873d237605cc0b7804d0336121478247db89c226e426b479d8cee1faa306c60d18b21e7452d8a59181e293a3cec29521f6183462c8a4d14b21fbc3c891c88c93303c528460da1f618345a686490c822d243f787910916127407d8ff906b20a548e24649969219043f7879d16262c7c57783e1161518367e68b110c822d2c306860b193518363208b4b0d6a1f6c9028ec906b247643068649168e150478251d99696383a7e6d0fb23b23f32782c65d1e0a0a7a8edc5410ad5476614a848b0cf219043f78ff90f220d6424e80fb238b0bbc8e24fcd95e22c5433c864116420f847e651d1834a0c5a782c1ed1e094726177848b1ff212741ac80fb238b44cc8fc8fe50ada006434c91bb82de05cc06b80a2a367006401783789a0719142a08d02969719dc5a5519f99461cf414f86130c1a326a8c9c613053d315e27385e30132315a1bac4e70bc6006c04c83751bc544ce31a85451fc944be08890c4a02302f4808500980fa020405a80bf201144ae0088812803b0074851504b8056125c825512985360b8287dceb90d4e402a87cc0271fc943de09382c094b319e433b8a58a1e7114c28050c585de41a417190c3831e05ba198c63b0661428e17182e500fe0a6a84bc07f05c9422605a80bd038a46ea14dc29b053a00c2840c07d02e541f62a281eaa0f707140b850798c82476283bc677237141a60b7817301ae07125a4c6790cee2d22651c7e31945418e309860d1c1d378e6f1842ea0c310bc82dc0db0905415e1a483f2a097191433f829b0a8a18e2814c1f3053d40762d285a1203311648f35011832e48226b0c5e31ac1402e32285e31f45401614a8fff85de0b8a18ac2f703360c525a5c67916953ff6123816d0eae0c427fdc0fb1aef066c0b74d4f9a9e35da7fcc6791f3d3fde3f593569e0b16ac2b549b989c23b944dc85e31e093fd61a483f69fe3192c70744c9891a13227f2c23923dd196631d86589fbf08dc1384d4f8c1a353a7ecc6430cfe0a5432886389fa3049c1654b0ba33e2c2a7e7c29505d13f363f7879d233e2c327e5c48d16153f0693f8fb9a47e1ee27d9c48916513ec631f87ea9f53476c93f4fa7820212727d1c67f23653e7e2458ec899a30d946684f8d8202196a7c3c0d7013d3d9607f89589eb3187430f859e9e8f47242504cc9852a33ac1828651059a0e0c161456f8ade15a41ba8cc89e87117c2864f3ba44a0a92782c2ef09be38741f78ee509aa18cc31b91f905c615b42098375047205c4782802124f13c8614a8f1f8ca60b1a3aac1ed0ad11bde3aa86f702693b2631f8ec89e0718fc78187ee9e0b025491e4f038f224ae2780d1c925713bc63c986f9026916ee2dd928092a3068c0ce89509dcb138417789aa9d8f0d5494e4ea9a6c61a024dccea913722434177923c9d730bac14a830505c53aa601582389d4f040c32d4e738096028254cc1a3153138a63dc87bb0e7a1e4471482a28cb749f432d4e298c32127a70fcf211e76053c74f4e1d892a135270bc44907e5385639d873d0f221a04308849e9c1f190464d4e0399aa1282683c67f052a341a6fec34f08a20fca656c67f195937ae22484829bc7131c22484309b730bc408a48cd802223326dac02b047d36c6016801b022136ae1b78b2488eb11d40634da58c861a8434f4d978c962cda6cac67b0c82400a6c9c7910f71358e22a8d629adf0d5c1a4856683d307a40ed85689ac708fc01784c69ac30dbc92b465b8cb630b63ec87350f1630b26adc0df0905353e917865c9a871f6c32e4d418b6a0cc269ec7d90cb914e629c85ad1e2534c6621849c9a37040c1524b7f8b8e2dfa68cccd5093d345e3348de699cb14ec4214cdb86160b12667cd411b45331e90282a4994f447482f85072241143e0818101127d13c6278850e925f040c080892e88c316f42304ca58036081a64ac021047d0456321811483cb327c0f28846992717b458e4c6f8206484a633c5a90b42172c8f34c6586e210c2631d28d2425317e1ba81ff0ad9316631d863f14950b7630b82dc98af0dd421849378202040c49b487f802221fa629c6070fd531462508c43a38a0a92461c011118530fe31e8c149257069449541e183c208fa61dc3c5186716a42e74c158cee3052616c49d0c320a823cdc67b0f35)) (q (ReplayFast.packedGroup 6 0x68c49f52efa48e17ea94ec3491211482602982089de3194433643578c66135426c83571211128677884a09e03114c1f84ce3881a338a77ec6a1096619aa171c2ef05c6188c172807f1f46179c904426582ca099263cc5e705092de601b80e9029a0344482c145253a01c247cc2a905663c02470c43d06860e2a46cc0e902f2051218dc32506361a7a427c18916f104764738c7902391fe6097812d1df912c6068811d006e1fe2146c84f051a195425c428d91264174415884f0962248c06180c10a02241405b828d11f223640e288bf104a069433492f10202238246cc0c1016e0b3446c81bf09c2018c03082c70c6e13527f5c43719d9213e82e884f00c23dd4415484fa0ba224c47780c1016e01844158dc7038a0b3497a89228c8f3fac9968e428963213c48292ef0c8e23bc4708489096220aa16dc28f05b5213e47792ef23421f643c588f909d2224c3148ccb109e4bec90988e0a5f7040c47052f5a3421f643c592b911c14b0e06881a7258601c2977c65112454b861d39184a5bf04ac0948df2a5bb018c03086350c4e0b1a360c6c10cad3d1e2a0806500c63d1a96cc1e725654b562cd821497ab10dc5ea528183064dfa664c09d19911f5e27187d691b71a9446d4c5f8bce317a5bdc3c516f538762708e1ca4db17949404ced80b649b2215c2f319d910a6215869908510c061d8803b00e10bf60968bd50756478c17e800d00060c02701c63f1c054b2e14080c6a59347ec84052bd82064b9a90ac05106f1481e90a8fe9a40e4b9a7bacf751c8204ac7f452b7847e09c283dc07d20f53df603e8081085d2e965d28e511efa39d2506c07d016a02f4506529f8c5218ac07c401d85de01fc05e8be5003936ee09781291b7548ee91d806aa53b494c36245998b3218e2948c2f3037231ca946c6530b494a062a281fd0ad149fe079817283d307a411f42b5856a18e2123c229048d499685c8ef70486445292fd3411bce4d246d1524f8cf619dc556524d831e47640e2524180fe47ba83dc0b5017a41ea887c08124813bae8878eeb048642aa925c59709ad491605a8282a487014c2b34b8380822e0a648c02b192149061a480309e0f0fdc2a183490ad9371e6e38f351b5e04b47834fb781ce047a6e3d2411b8e04bc7db5241825204ac6f7523f8bb608c2919c57900d5316692682c697d3190462c470381d22fa4381937e9f67115c1cc4f7d874a396a396c72d1f662c3a724ce491ef948be32990dd0c71480601b807083cb07cc0f251ff83e6211a8f9c2c723e303dc31c51d981720c3286ec29721b91eb603187aca1bb0a640184e35a1ba086c71a4d379a6e41a285ad0eb216a085c72051c983260c3247cc90511f213ac4775133813a48da7f7c63705851e6e320879a9c933fbc0958e48a25f264487dc4eb131943e686a92d91c55420602881109f9719447074fc589ca36927d4c0f101e618e27a3c5c70c9e1692707c2990585365e0c7830c9a83435410d8e2a9a6f06440b74cc989ce14ca506c1c502d5217e334914a8f5b0184060830d05810c5697a829e8497004442f41fb852a0bbc242831523de08943d680830496052c28281fa8f5f194c2d041fb83f618f43d741fb8b6a19dc0fd8a0d1973192c32c424b964216d4526824b1411305633b8b20862b0a5418a4b4d802a044484047ada25e121427282ef1fca05cc00c8110862b0c54306c2ef1fca1214272860c862b1eb475c8b67167a2c8c2448acd14a218f424284e5169a1fac3c88753093a03ec18a4abd872e1e123f0c64f15791eb63d686510fc12af635084b314c3172c33547e18982190c1778cb88f5b33243d647d78d4212cc92247ada00a0bdc18587ad169643ec55e47ad85de43e42428fe52402008406383ef09ea493a18ac2ef05c60c540b7472d89163f2a2d6c5ad0bda44ca2efc47708de031a242c4850e5a177c5b044b1896246822efc5df0cee1cb4242879594d2365c707472d852a1cb2234c54708d11cb639687950bbe18f48e48a148f2b1cb453244b18fb21f5c3f0878b0f2a1eb425848659f8a34da3e2c4e924911cb62ef863b0e5a2d2c6a0472d8bbe18ec39687af943e4724537472d8bbe1cb417791ef044a138431d86770d6a30543c683db09b2493c24384e914c11cb617791ef044a28245908a4d03f23d1a2efc5df0f5212145b145df8f52288414a87a914a20bbc8f782250c7a29c40fc91ac8b771cb43a941fb987e14ec31e87e90f4e177c22086b50f5e16ec3f587c50b6a3d1c4328fa90c0a07ec0678b8306ca4c2c2354f478b6a3d1c12351c983f2467a8e2c75d0d9944ce31e87c8a25f0bbc0158fe4a1f718f48dc4af98f5e2be23d4ccc90f5143ce8ff8286a0ef07dc4fb506388ca1432825c1011d5140463208a688f531ea41778643052a194465c4ffb8c7a1faa125c1f904963d1e7a38ebe8f531ea427082ef1996136480890f29f9b19dc7644fa98cee3ea27a3c7310f753c162d5819b01212eb67e28ebe8123024430247c78f8e181223ac019175911b6236847484db01941364cb98cfe3f948f7802b19713c0661e839e997300bc24b81e68c1b0064015860c994705bc62a817098a304046284c0f82023d1a5a6c6770fdd2d262328cb4968f116c27d450b81be071406284808963484c25881290a152c7e0d28ff69627114c17f4b0b88920bfa407c4650b86) (q (ReplayFast.packedGroup 6 0x3c9479482b10ff10bee05e80b5037a0054012810b043a01f417d887d107a204407e8845a4463c3a17dc015004a042c10e807d05f6201c41a819d10833af480681511e450bee10e88470e761e4417d881d8ffe211495c884085f70054012810b05f6206640e91d32426206217dc19d01fa3c8a113c21d017a02d40128015044e361c17a889b10f2203408581bd1072067407e8f2904b63c8a113c21d00b202d4040807d00e6005403f80270506080409c9021214a3b3484d90a705620ab421e8343019600d47de8fcf2142229c0c080eb10b209dc11387a4827302d400a80270506080408c41378b56421a08cc21b043a4232047c08f02320bcc09b8d9f115504de48f867706f608749388890823322f4047891f06f6086c02c80b5010201f4039807f004e04dc7e788ab02320a0c437822921a2442c8848edf220e08541d6843d0686032c17d82f90ae24a1208cc0b505160bd408c4137811e02f403f8be4823301f403f826f0bca4e52047c37b043a086c05a801500fe009c04788ab1d723f3c6c3828304024234156909e811f247c1bd821d0436009c2d5808f042a242c9ca408f909a046409b808f00fa009403f90251da6422c0a88c5d1e9504de040807d004a424c76e902d02a231747a9411980fa009476d902b2122054462e8f50811f0dec434807d0b560eb40478ed51d5a2f4416b8ed9063a4d9c45e408f868610f42ed822d045208ac02c80bd00e600940658035026e40c480f8139014a023c36892c10d624c3408c81271f4904e604083fb07fe3574817938b0aba4a346304137826e04e43d2486980b2020403e807300fe439c76b902721ca434c0658035026e04e421e8343045608b43d2437b9b02009c10a8d8506f602fc2d585f7122e19444348efd1b1a171446548698b56421c05f85f7004e085405e80b500fa009400a807f11a223fc95684e70386080408988eb116621a247fc5e31b8523460138215017e02d42408d8d11fe23442328e309b1b366c6c68e189b8740241b78f7c9b3f0a549204d9b8aea15cc86b4d8d8aee39826c2cd811b09361e03f829505cd361605a85ab0516421c48b4d8186f616ac485d38f0b4d22ce03e807f121636042bb8e211bfe22cc6d44d8180fa01fc7048df51b3e22ce12188b3105d24766c08d9a922b3ad478c490b9b1a15dc6c248eb80fa01fc458ce1b1b0e090c6fc48158c56205244bc07d1d1516be26e84d886f70dec48e85af12290dee44b939306f615c47178081271e242c4588e67095616e447548b19b86176c73d88b11bbd370e03f8e271ba1242e2dc890a912f225c04085ab1b86135c26d868f0c5218cc2d282ad0cda249a6e1cdcf010216ac26e84d90c5218cc9c7859e86f702fc05e80810b560dec9c9850109ba136431486331b6f4b5c2cf4d7f829e06a21bdc37b112e02fc2d58653057a4c821bdc5711c5e020401480150b5636dc6e48dc3098a110c1a1837b07ce1de4941838d07420e941be8dbe86f737240408dc31b6e131403e8d7f005200541fd83ff080237146df8df706f64e4447b4df78102370c03e8d7f017e02d4014801507f610046df837b0fc2120244bc8972729373e05f80bd0a0122c60758122912f01fc7e785ab210e37dc00a8027040e01fc48a88b1112e07dc6e74df7816a0a2c7164dcf9b9e0b5c6fb42eb80fe0b9617582e481631fc40588b869c4f03ac0918e26a72b16e448753918102135c05f80b50052005426e84df09020dfc1e94e2f9c5e4e4448f5393817e02f4281539180fe38840408e570bb639849c7c0bf0bf138be03e80b5002a01fc01385ab210e081c7179245851609a2717d2451c5d4e2e014801506fd15be2f1856ea713178c2b34c9584e232541c453858c8a4e127d8ca4b06ca28fa784cf090c2e155252fcfb126ad27ce52f81f513e52e8e0298ba306f9284e0fb81f314254e1e0fb91dca70b0974101537f8c2e0a7a9bec6450c8617528eec5590f761cf48c991dca6f306e4297537588260dfa9b9c41d190d4dc60698300a6df191454d49db93b604044de512fa25e265a9b5c653059535be6b783f2a6cf19ec8dc4d4f86aa134426345b58b6a353a9b2c2c3058e064c8f9812690bf217c8c04d4f83ee353a9b1c6790d694d862f28568a6b7118c302535988b635223e3c7c70ab1437e71b90df042e42b26e0c05900b6017c6e053558a0e06aa9a7c6990d3605c29a6c1d919054ab634c869d04dd27e61a083e9255a0da24f6c9f903ee27b280bc25305094056919834900d5253631f864112993ac680b90151d61405e0a98eb09fdf18a47f74f2f82fa03540cc4f2d88960e72762c52b01be14ba759ceb302a205347624eb39d66054c80b4f199e323a4a792cf111d0d3c7674c8f1d029e3cd278bcf17029e3cb278ccf2f029e3c62788cf11029e3c92758cec3029a3ac280ac15120292d762e18b5ca69707cc0fa8a6696bb16e42d98b5ca69300e403853479c6604b47ee5341842a0acc0f1411f81d6047a99cc0eb02894cc61798170a65b130422992a4a65305ec09692c2a63f158c904531d877a4c0a98ac343087a0e32986c03500e14c2e05c80c508fd36ee3fc8dbb1b414c262f2856693c3278449d81a513914c1e3508534a60315042e38568a5f741a40c6816ea5eb11441a7839ea5e34bc45608969033e272a978d2f113c606744cb52f1834a) (ReplayFast.packedGroup 6 0x63474180d118d63a4406080bd178e2f0c109890b0576049447b8e8480130b4c74e85891d3e163c74984451afa002474d8197032201b2090ce8d1d160cb418e806d89fa3a0a004ce9309563a7c2b8817702421bcc9998d0d072201b4004800d19da23e613f8bf285a702e47468e8b056239fc16991bf1d0522f6742821d26a23a7245dce9911f204b473f8e8d1206031469188bb1d3a04b473f8e8d0cd234ec74980d102ee01640c98e8f04fe3a0403b9287250629e425d83a1079a22f41c64d3b878e12ea53cc5710afa29e474948bb91763a32691cd3b1d3122ee10d8e871a4622ea69dc445087611047498e971d2a34ce1e1876e9a4704b447cce8311f23a32686c4ab071d33561e780ec91f302e48df8e8a89fb0b4c74e8d7d01a23a3c0628bc717863a349a88e9f09fa3a4c2c788f889fb05dc13f84451d02345403b8cec85a735f40688177018202f45e38bc305a63a7c10e8e851d1a07649108cd505660aa42b885931d2618e41d68e811a2a263c6b586f323c63a4499986c911ee01c424a80050fba0e3474b843d09f90b4e6be80d105a63a0266ac59b24410ef6127828685a733546be83bd1d26111416943bd81d633546be82d30876110474b8e95069e05dc0628d7d1ad63a441de91e685a703ac03b817705a533566be827904fe3a247478e8b19aa08747424cd5861634ea5f9c8ab1d1d2f962298e9a97a30eac069843700be3a0403b8bbb0ae216241c68e9f25060af4747827f03064a1a5ddd22112163a125a6c0dd07d92aa621a834107d127e60bd89f8947b03d48f849f99cfe05f415e8e8e93e317fc74e49d981c23a5c4dd8d7d042e3a1c4f88e9313b208524f8c0dd1d0635f4096817b00f201640708e9701920eac17e84ab26923a6c361877504f2277e5e68e9e93b300bc05d839e937710d421b89a79d2a4bd474949a3855e3a324a2ce9707863a62493c24f0509247e03c8277250d245e13a8e8b13be3a22487c44f0a261402485c2171d1a240e1588e8691ef0d3468648eb91763a3246fc31d1d19234697c88cb865a3a3245ec33f1d2122ee1588e7e916f0ac474648b388a6353a455c2ad1d1922963b78e94914735b474442db8e820b6a2c2c58523690ede1e083b691370bd40498174912f225c72883ab2301225e1d183a71cd52246758923491173ef41218ea0910f143c4c3488388620154273810e90fb21f444189a70202268a441c0fd01fe27c243ec9451252040c4a0487989ce109a435d35d1c7121a66998f8290cf219c7c984011d2d219e20183fd1d29218e1fe89f890bb25d40808a3c83af19140eb42d980f20b6242cc4b91a450dfe029837e90ab032c7d0484d8092044a41ec04d0c8a0d249ba48398c860b3c603483588b20e7a417cd6d244209c2414c643059e2e7240ec04d26dd20661a4837c902300341c5480d900e42e487782171c89201e403821b043237ea403d08f043a38323ffc93b13b204044dd47f99a82448a3f3cbbb1bc9143e2878f65137d1d5610c821b1c0d046686f8755023237e23aad0df043a0864705473787560e8c72a46c786fa00bc90444fb803200bc1be438580a24caa1bdc10320f1070e1c28f1c811f170c05e80b5004a0dec0478903038623dc25c86c709f606fc27082f3169913ee41488df00fa1cdc0b584fb033e213239bc025002a0442363c8291206237c05e80b5004a005445e81c5034a044427dc07d02d63cd407f884c8387023c0e184fb1156224432086790d8e1cdc43787d102da07cc12347378c82023c33c85ab122e16e448787370a8217943aa46c7811e247a27dc84d05de367a0e1c08f10520dec481819f017a02d40a581bf0386052c4148025002a224408580fd1e19070e4148903033e02f405a814b037e070c26080bf004a00542628891021603f427d8f368387052c040807d004a005480d810b0d8d023e04780bf0052070c1cf47a98d1e1a4483d42fb876a0ecc7c142d984ee33b20e1c0bf0052023c8f385ab210e070c1bd87a9017a02d40e28015004a044403e816b23a61f9c17d87f9051e222c41a81a31d5e0b6478647f990f222944518f0310191f9e03e816b0cf62fcc5e28bf9029e20e23d4c87d1176204445b92e511350bee05e80b5038a01f400a8025022205ac8e99079110e220c104d2130c7e33520e1c37b04124e3c6c380bd016a020403e8025002a215442e88670f5221ac0e18113105e218c0d181031d5e3cc42ed8e1e841309041bd808f017a02d42d587a903860a246cf8241017e02f40148025002a009c34d86910fce3224089812723a6495c10488eb112e0bec35dc2431e790dee04780bf0052249c8f387e1073d089e2f391b6827318ac31a859e826f16ac1d68aa8811f0dec05a808f026e089c09c828b24510bee03f8eaf1e4e3bec09687fe827304dc05a8283043a0164040807d00e6005403f8027040204e484f90a720424294766909b042a0ac4156843d06860eb406585711f7a42841c6818104ee1aea113c21d0ca204dc05a801500fe009c2d586910cda089c17d8283040204e4810909b055a0b5c85042fb8ca216ac348866d043602f405a807d004a005417a810b037a0bec12d87f91032201c41a819d1e523b040a8901290330874423873b0f22207400a8025021620640ce80fd1e511fe605e80b5037a0054012810b00fa21f441e881101fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263c74e459d815a39fc00680e5003e009400480c7019203746be8e83025a05ec4818cec8b0b0fac96a8e9e83430cb49578e98815b02b44d18e8e815b3a0407a80e500560bdc056859d0e02161422d845503423a6a2c2c0ad116e3a1c07b80f5178e2f0c2fe85851d3a1e8e10d8d7c8bfb17f405641a19d2a2e1c16b81a08ef7131c1f984df09a9167605681491d02060c45b8e8700ba01dc07b80f5001a2f1c5e180b30b3a10dc21a8e931d2a164497a459d805a03d407b80ad1d02060c03b800d116e3a1c02e81490166009400f80090b3a3a6c74b872987c63a2a2cecbc7178610e42218e930b2225149554149803e009400480c91376031c2278e96815b3a040c182f701ea039400f80250056002474f8149019226ec0638e97089611342248e931d363a5426280ad0ef61fd40d0c59d1d1102b64dd8e97089a3a6c2248e95098a02b438087a3028a13bc0a58505034247a474141499d3e05247408077001a060c45b8e8700ba1ca40cc85d70dc21ae401688f91d36269c2be85751d263a7497a839b11463a541e08e97098a103c74849a785ee22dc74380f5005616743a88e8891f31ca40168bcb1d2622dc743857d00ba3a0403b800d03061b8435c82f700561d449598e888e53111422089a68293194c74f8e8103060bdc45b8e8700ba03dc07a801700562f1c5e186390a82167474482e9039e0b5c0a488ad0482081474281f5154d052603b800d01ca1ca494a8701264a0524222844109823a4c8fa8e948b3b08fc950823885bf16542ce8638857f3a5c0708e8a816300ac10a400d85be003447c8e9e801b0394058844f08b2116c22a8e971d263a6c74a8bbb001a39fc255884f23ca2382006c2df178e2f0c07b82bf057a3a3c96c800c97770eac6be40b185be00ac058823f1d1209dc5f940b1804a007c16f802d002e00ac5e38bc3053602c410a85998b261662058c02d05a20b7c072800901ee125473f84c71d023a542fe85710b363a4c05885031d352e4e950838305d10b7e0168017003e0094743827b04ea3a3c7458e891afa2e4c14d82df0a46085c7424b9b9d26322474c4b939d0e09d46da8e88922f09f474f8009089e245a53cc18b055e3a3a4efc495245d2766017883507363a7c4f8898f878e3a62451c3c517411f762e78b5d1d390fae21d844508823a5c7498e9501020f7a006c2771d1100060c3805b137604b400089d90d864b043b292592576001c006898f1d3e0fac74984370fba247c2b888a293b326ec5e38bc306023a441a6807107420eac1da8e931d3a163c1cd4001830e016c4dd8001000a000c01c92bb1d0a1bcc9359221266615c43ee8e930b363a7c4c7c43b04fe4a1a48cce8f03063a022bfc009024d02ae04084530afe3a7c48c8e831d263a441d0845f00122f1c5e18d7d07a6263c2b8857d1d0e48846628e8500aa35b410a8e89005627646a780ab1cfd263e19f843700be26ec635838d025a4ccc7468e7f17a23a1c1578e8104fa3a3c03b8f2e9233117c00480dd07a2145446581c48aff3a4c748845f07a615fc485c8d11d0515fe6be843713762f1c5e18bcd0ae231ac0968e7f00c24cec00b802d01ee15fc91742b5853203dc15a48bb9176062c0bf8e8f1d06237c97c48bb875626ec222805f04f201e4059819923c64ccc45d890b0afa3a1c5dd8e7f09562044427490b80f209e422288bb00be26ec37086b903324ccc1d58d0d1cfe2eec3f98e869177017c4dd819926660eac0048bc70ae2343473f8127053203dc4858d03107e3a121dbc279247d0b4e2b882d31d0e0a2c14382f1105e17942e782cd1d190b4e2b8857d13bd08ce35c875080130b4c74b89bb04663a4c0048e87117610ec21c84351d3e3a6c74a819503220d3c73f8e811d0635f4096898f0436478c74e86c9076e0c0474848bb9afa22ec481c0771d0122ee0048e87120608cc74988bb1d3e161c7468e99078e246245dc2d31d2e26ec1198e9300123a1c02e8177018a22ec13e928725820c047488347173526ee0698d7c9207086c74e423385a63a5c0048e8700ba05dc0628437046639fc0c9818d1d1e3a04741827b00ee035494392831afa0eac4818e9913763a7c9a1838d04360cfc74e83cd1d2126ee1698e971afa0eac0048e8700ba08cc73f818d1d06035421b8e8100ee05dc0c98e8f04f64a1c9609283117615f403880050719240e0048e87046639fc0c98e8f04f605dc740807705a63a5c0c68e8301aa01746be83ab086e4a1c9418e99137615f44818e9e93770e3410b821b067e3a147468e9d17263a42481c0c5268522f61d18be084670b4c74b843700123a1c0bb82331d06035445e84ab1d36065c7478e811a2a09ec03b8ced025a35f245ec2d31d2e08cc74180d5086e0bf46be44fd8bf23a7a119c2d31d2e10dc0048e870322063c6be8e811d363a3c06984ab04650b4e1698d7c864f0f3c74c42d385a63a745e38bc31d323a3474583cf2616031405c8483064e0a1c2f38b70871f079c11f42d380120aee10d8e8682430f0c796406d8b1e0852004c8eb1afa002445d812d00de3a7c74188bd032207649108d151d364b542b88e93109e12ac22186f326660e3a004c1771afa00249108d6d1d0a22f4744890b1d3e01e413c8e8b1cfe04846108e971376034c68a8cec80130b4c74e8d7d0ae216242c7858d1d3e3a4c22280091cfe) (ReplayFast.packedGroup 6 0x39fc74781870002032405d8d7d00b2003410b821b1d0a3a7474580e11d2e001c3ba928719da1b0c962800300160c0403882111d220eac2b88c191d25001e00080e11d2e072c73f80c91afa01e40038e89257612f48f18e910d920c02006c1cb1cfe00046be812d1d06037474540098a26470a000cd7d1d16068474e8001001a3a5c0048e870b1e01b2004c00d1d2e3a2c0008065001206640078435184e3a52007c1d101563a2413a80791afa003474b89bb1d16062c02c800e83a33a34745932f123106660558e89039e09d46be8e8d001a3a5c4dd8e8b00020164219845708a2116474d8e951d3e066453c81891cfd066603c86e10e5617f2055cd7d042e1ec2006ce8b0012068474e8001089602ac743800d00ca0e2474481cf078a12bc74f818b050a09043a88717252a0edc45240ab8b1e4a22006c1a11d3a000422583c5095e3a7c004806507123a240e88b7b07f6062c15d840b08363a5474884410bb60d041f480ab0ef100060d08e9d178e2f0c000832700023a4c0c580091d2e003474a832f1d1201fc1c48cc51d0e06640308e7f1afa0acc09d827b07bd0ace0bd818705650cbe749818b1afa3a5c0068e9507ba1db435c832f0ea23a1a197c28b044a3a4c0c58d7d1d2e003474a83dd0ece0e5c00081a11d3a00242bf8cc519d63a7c13c85db0fea3a0409d813f114d003674b800d0515066600492fd071100360008009010233147438e93001a13f2055d2c50ea1003621b8d7d1376016410b8e851d1a0cb418e8e831d1e05f41de8e89123e4b143f940019d26000414582870866062c0d08d7d065e3a1c4658e8301a2003474b81991d3e116c22a80ab1d363a54941807b176e0f7e46f8e8e833335f413e82171d0a3a34127831d1d12246445d813b07d500366be88cb1d06034421980c3017e0164006800907c6112448b8e9b1d2a05fc03d928725061fc40cc40ab9afa12bc22a80ab1d2d0cbe143869d0d3206840c584331d3a20bc1698e97121635f4068869d0d32084c38f8c6b1d220f2c20c8eb906ee158c95b42d39afa23442c28e8280030a1c6be82d30516094c12f8e891d0a085c7438e8d23820c7474180011d1d0b4e14582bb978e2f0c1978e8c8567213c747418b8516068474e818b0566263c74942b385663a1c2b882ba83170acc743857103163a4c15dc57d0bea3a7a0c5c1a10ae20acc74382d31d2e002467082bb08ae062c22c8e9e83173a6c74a843500f626ec1878d7d00b209f446f8e8f03164cf215dc0650576031a169c5711d3a00242578e9f0afa3a4c22583df078a0aee0148398856715c40d08e9d244235b41598e9718420a1c17882710bca17443ee83cf24210ace2b881a11d3a35b474480090bea3a7c94482b31d2635f445d82d31d3506860d0857111450ace6be806d0b3906866be81a100c60aea0d0c08f1afa00340048bc71786086c10e88a31d0e3a147468cc503b20acc21982a9034223dc74883b3116e3a4c635871f23823a0a45bce9108a2112c1ca842910ce2b420f1c1e30429228e6be821b043a3a1c9108e84909f0c8474147b19d160ef474247298ca6167a2fec28704820eda1f5cbe51d290b6621b83a3168901b616c84591d3e27c44ec806c85b317f40049288815b002422b8e8b0bfa4a22000ce8d1d161c7c4fc80d10562000473f8e97015a345416c40ad81c2002421983eb198a02b474f471f825a23aa2fec0dd1d06038474b85859d1a000615882ad05660aa473f80011d1d12be2578e8a8aff1624944451181be113c66a44af9d3a113c5e38bc301c20c9e193847f03a23a340708c21065e082e2f3828683a311fc2718482839700342bf41a181a23a0c74589bb1d2e00240d08e8c8333049c73f4149875a33ea091c17f1abd02ce070926e816335f40588e8b00ca3a4c21e8e9500c63a1c74680b708662f1c5e182171d0a0a1c467825f0f6214442048480816302b40048728815b00340138015005202040478e951d3a10f47498587078a477a006c00d1d01003e1058750801b3a2c0078e9f015a39fc0c080770b0a3a4c00680e5003e009400481490162031c06e80e11afa3a0c74b812d1fd502c60078e9f015a39fc0c080770b0a3a4c02d800d0866115422d844f03323a5474d8e9726660d0c2558bbb071502ae1ee8e94801f1614749844501563a1c2be80ad1cfe060403b805b001a039400f802500122f045e2829901f2121c05886e1033233b495a86b9266612ac25782111d363a2c00781cb03a20f8c1c6871f1d2e01bc1d482228163161474980ad1cfe039400f8025001203244dd80c71d2e11342248e9b02463a52055c0b1115602b494f80ab13763a5c7458c2105320b146be832d01a23a0a055c57101663a742c485851d263a7c22280ad253e39fc0c0807700b60034072801f004a00240cc92b5266612ac74d8e991d160f8c74b8299058a35f433483dd09763a541e680aa81671614749801f004a00240598433086e0afc06340b3815a16142d585fd0292164c73f818100ee3a4c02d800d01ca00b400b801f004a00245e38bc30166478c4278e9b08b6277c28145fda53e04e42cf863301f116762258e968b0b00b42c2844b08b23a5c74f8e990b3a0e6c1e389f08b3b16142258e971d32116474f83951d1a17fc5c08e9c8b0b00b48f385fd1d0e3a2c01580090b0a16722fecd7d0436)) (q (ReplayFast.packedGroup 6 0x20ac47280c300c2008c0098021059e3d1c7e285e301460fcc11c85f7119a311445847e78042004c3f38063016e0a0c10081188fcf018c05b828b1056098403088bf059e23743f3905d1b75237647280c1016e071418981bc917f018c05b828b258e0462442c4c107e120963288efc903705bc572816a8fc71ecc39a937f10851eb617a809d0bce09ca189c2f50bca3f12054c0a900e1098618987ad117e209c40d91a10fc61d6c188806300c20982189c7ad117e0194030801f00260c4c0888f7524be209428a8885111e23b408088d79dfe3dbc2558f76910b3e340308013003e044492f819b00c62212189c8bf00c6018400f801311ba044492f819b0626235a442c88506270b048d082f7062523763d688dc8ff7018492f912a8f5b018c03087fb25ba3f643d64ce389660a3266dc20721f129b603190f88e6f014453645398c7a14e236ec6dd1cde4b848c846dd8dba1cdc72f4cd5a13e19a48554a1386de4e224c7c98f0542184c30c8d1893e715140ec85688fab0ffc3ea4845942627ca420c84110893336348816e908321040a9814d1d551cc63988246897f16e425f4cc386fa0de42f19376990301d403d8eb68247141c0914c67867e30ee02f844525091d260c1928105ae1d249298146984f19f431c8c17892a305a60cc4e5076d305e24980308d3b3a8c34e8ea5080640025f9c5ff227d2f9629a81910a552f4662e88f30ad909d60258206846319ec55741cf839e09d41184bc7978e05e40c08faa978f403c7d24bc58c82040c7544bc388aa0fca5e0c8bd1902316a593c07f239d048e21a80d502462c9a5ddc0b9018a120a5dbc4eb15b92eb60fa90768d771aec0004b9b850a44725cbc0e109052e1e9768222970307dc2dc83148eab16e43aa460588ca181259fc5c926ed221e03e82688a1f143c44389dd01fa2932531c52f031a276a4e0d26d14c525ee4e08a28929f014c59f4327864e25ec081894e82af04f407e8fe902ad276e76281bd0a5d261606b81bc92af4b8c8ea493d927a276c07f80fd149524f64c2893d0206255a5bdcfed1f7e153c7f14b7981fa0cbc30c907896df3ce496f8fba968b18d43f84aa9851e07dc5d649c195522704080892c9553040c07e895a952b08fc1344a7984f609dc869438f8c56188c3188637071d225e0bc88968dc305e4370490f832e243a524c4431a191cde1d48736948b10f49a249f987fa2aa248cc61f123122ae35288aa917b10dc45e49f184aa48324efc18d255d1b3e03e86ce93b3032c98649d58892338a46cc14d11b10076014801c938f036c9b949bb987617524dac2ef214526ae14c91f2934f0bc495b49a38c82467a4c7c63f1c2926063278c668e07060c38149558d1205c22d6c6770b59007600a801c928b1dbc981842c924f013c9074897819a35fa08fc181023d0c8e17782f504790c6618c83230d3d1fee31487fa83a3225c0e891789047208c8aa49198c4e18d431684ae922f1214485c5e71f45240e2a685ce91f318ec3f548f7842a48842a2856891d7024c07148df87b22dbc1eb48d18b96498a467d0850cd241ba2f9c1910be5232e2a08db683d7084c0f548bb8c7e3b2a45bc2f5013a05c2197c63f065d1b0607f86c0915713949bc48a78bce32b2452c6451e8907460e8918c91472d942f68b66911702248d5824c8653152411f415f82be0ca40e0484f8a4a2a52417c05106f91ffe06e81c48feb42042b547f383ee3cec42147f183c60b1a3eed0551f9204b470647b18abe17423d1c63f19851d560fb85528e57181435f87388aa719043e886810f6e1cf49bf85528e3f1904825411d9e9241447688fc7218e432c1ff811c85fb10dc17e471782f606a2370c12f16f11b4e07e8101138d0c5614783148d73393c1ff8e4c8d3b3a8c7f945fd80a236c41be459d91163f4a1eec0cf006a45bc1ee4585987a479a2bfc7ff0afe03fc08189548aff260407e8a488aab10fc68e4551818a359a27ec04f009605ca25ec049014112be61e839a888313dc665433983ee0ce4152440ba08e379410b905287d70fac88190cf042e39f21f5c7551c32087484c43e3852a336a1efc3650aa10f162a085c913550ede17a816e867348942aa43358c0e0cc2197c0ff19850c9e19389d501fa2912193c0ff020226d2180c449081a0bfa169c08108a63512003c0071dd90afe346869b0669071e23981c6857717fc8a042b38c5218dc16242118d4a0bcc66641d1912e0ec472d41cb81c2470a0d0c2450db60a7a0ccc5e50ad9062e2448365093502c60cb8500815b179c24240ab8bce44ca036c6350c4e0b0a007c10f24bd00362098ff480170bcc19c40058872033c1ff84c5028a1c1438085d70da60f9c002808c800f444412190ac8007035460b4001800235f40068e8704f609d410b8e8b1d1e3a247428e8d063a249a000c003000e3a4c00080bb00163a1c007843b086a3a7c74a834f0f462e5c74e400b80020afc0038e931afa10e421d8e9b1d3e166c0564007886e11142218e971d3e02c474d400380063a1c455800a8007072c73f8001019235f402c87a3042e3a2c74e8e8501c2037474b8e83025a05ec00387750d8601b40018cec800f072c73f800101ba3a0c0bd8d7d025a001a036c001019202ec6be830100e23a441d58b9a8017002c743800d801a003e15f8000801b0b4c745400b8396) (q (ReplayFast.packedGroup 6 0x150c5694be380ee32025efc161021d12963448685094a09c24dbc6411fed0f761ff83dc800705fc0014005830a00124b9c17f26a920c684b8830925724ac4db435f86c20d7c4b949e981320152360c6110cee30544f486c1133d2f569278330974f2fcc89c4b6b8d321a147d491ba85c30e24170426b8d1a1a441354b5584ba33ba051d07120de3b0c835906d01463eba593c48b23ad13de0d984f695cb0d9455b48138cee27a2049c2f5104e05cc173816f0126149c19292a9102504de09b8ba71c960ebc72c4adb87c208a40448ee08bef17dc308849a95ab0bd44524ad386da4e22567c0f705891eae27286a50f5529b62f291ea8feb4bfc3fa4a3d81e64202465d3770d321a348ed8535119614c2425c5e5109501b631386350c5a18cc32287f101de049c0c9806c919723a446547d39aca1f4c2404a37986214c227bc4f70a6122a607788a89383023c2d58817106e159a036c545042a01b24dac9e1033a068c4ca49278c6a189c493496b89d62d52493c8f7058d248e15981e2921b02e4486491d8af60f92488d28f07a523be18580c691db124c1f984d691cb0d1c80c48dd9fce04b471f48d784d609d413748cd84264a32464c67716c1231618480c6903302ac5928053103105060a08ace85770aec8cd48c389c614d245fc2f5115b0274273817080171a940dc800a847b079c11e48a997260b2a44fc63d1e25224e05d80c50379223e0268cf69093212444783ff07fa3bba447d14908063bca009c0131b220ff42018d8e90933bd48af8401229513ce279826a8d7302f4062818f0d722124210934e865f1224197401180222c9a440c011184d21fe0088c1690eb0044493484b80222702169c01105a52126008928a88d3004423440b3802202ca420c011245d20de0088cb290630044894482d80224b2a415c01126b1209e00889b49043004488745df8022177a40fc01121b911b6008846c8537004414d456f802215ba40bc01124e5204e0089278901300446a4438980220e22402c0111aa120060088bde8ffb004465547e780222f8a063c011018d1f2e00891a28063004401847af83460c5a398c19d062d1b561b2896a83f7229c0fd46b980220314985928a8c972b5418f8adb12de3c0c51b460b83363d0a2fbcec90c16486a2d4c5e71b71154e18f87548a6f07e42a944619d7e1cc43dd414188ca2b4a09fc13f02821e921efccd11a790d56178833a869746248bf84c520810c7e33b8ae8860b0bbc0b9428d87be364c0c54261846e139c04e826106960d54299426180220bbc93f8030849700447728ccb046e305a05bc03f0486073404586d51159028e2558bc080cb084c3d7406381c23312011ca3d024d004e35c8d8a8023004c01182cd0022004c9088022802300440098ce30146204a030d15721d615f48b640218d4a0bcc949401fa3c62f52009c28d00461a9428280b700c6018400980210496098403282870402007c40088050ffa07cc0dc800b1f7a37e420582f7060a083c3e58808803f092c1308065003e205c07d802305070bcc0dc816e803f00840098201016e0a1c00f82830222018c01181b908c2102a141c0210026080400f882d021620c40f98f3c84c3008c2728eb9109620c441b88170b863732032c02304c21a94472806300c20a0c03291eb0c46187482e82cb063e0c74205882b08c301846dd40c3825a04a45be40658046092c00f80130bca019413180c302224a42061c84b109216d441840658186179401186a50506019403181190b9e194c2fc85a90a6e248c47788931222192c230428380460bc44728013004231d47ab426180461a944728063002600842fb881f05e20a0c34f85e504c2336a141c81f049613943fe87e70505207e05b806300260084143820121f117de03180610c4618741634261a5ba030c032806304be17e440693830b9d092e2fb824b103e09844208821104e16d44024841849617dc011881f0026007c0a5810b00c222044208f3d1df23674196812d1e4521060098023003e052c08588e5016e018c43a88410142179c8f58b7d042e2ffa420c0130046007c0a5810b0002018c0108eb9047e2104134487580460bc40a580b700c6004c34c84e3014209cc0008841865a2102130c013003e052c085802305e2239405b80630c8a17948f5881709c602841398001065a0982420cf25042e247240fc02303da3ae440f88a9113e3a9c43a481f8cf61fec44785c306611fee33d92708bef20ac2fb824b02961f9e010801318ea008c4728061003e042c103925f1eea179428f91ea8bef052c141ca6d00c6008c030801f00260b04190810b24be20aa130c91d1e22085c420424b8296205c0a580b7050e018c00f8013004208040858f4d26da3682102c4b32421028e4618011118a008c05b806500c2007c009811110fe0a343fd8f75020206e435988d6804709843f393110046028a060cd291ed1028e82792fd0181008e01080230026081c3f382610b9a0b3a011c28d25fa38cc011882b04c2239400f8021014604ac0608f6918ba320c18982ce814701847ee4023905602dc0308283268e419c05180b70506008401187c11c66030603190ab042e436a051c24b016e0a0c00880130042081446481f52155008e06080b7037a092c141801300422dac01182ef103e08f4775402396d6098412580b70506) (ReplayFast.packedGroup 6 0xa3c4324abd9b722af42074529880614a416c4db9886a0ff43fb48118eba103a221d2590eca12ac2218811023536ae01d807126e2034482c4d9f971e13f212fc25f050936767b08e2502563f526c6cec71c2d03060608e329a53005c6944d8ba552356a6bdc5e32351359e7998ded02563ed26afc6511abd32b65c49156994b25c44ce83871319320e6fd854f1c7121fe2708a4e8c5318a443f4c658d1e35ea62cd0e5088643b2629c5cf16ba1baa613c5c70cd92fce96d83d297cf0bd40b84801900209ca5ead26d006207fc2b74b4b8b9a421a2a2c5e50a8a07f42b64b458cfa137c2d44acf959e18e2585c6510d4219b243cd2f51e5a487c43c4b0584864422371c4e70dc525be351896f066d2a36410842c940f281c08189ac913f3b2430a889e893318f424c4a37a44231624dacd6708f5248e328864312460b0235dc6bb1eb925be6cf8886928307d40fb8940928b29ec97d49358046480c09349279d8e0fda454c68d0d360cea443cfcb21ed21fe319863726c91f363b78945085d126624c860f0c223ee42ab47cb865207849464795802a00a41be8f7c8dab01fc443409989ce026463246b99b6242046f14659a6d202cc65780aa8cab0f341e78b248c1b2ebc3f68be68c0f03bc65145f7805e329204dc09b06f9174e1b2849e8b6b16d42dec5c317e514b64ba897f06ba25ba1afc35f0da907ae2a481ea89ef1a9427b449ba4760f9222ec6830d0e19f427c853508e62c2c0358471259904fe03b813e87bf1a9451b43b7853a22a2198c30f1369098634686b8846f01fc1304199833216d400e88c90f29066600e8a690b7a29041ef8a4c80db0bcc3db401d803a150411b819906b2170c198806c86af0bd46414331803a150411b81990b8619fc14a8d03090e0d6432e87d90f16126c60a8330846f007411b85c91b5619542e18285059e448a11bc5c30c0e08da036c5f700d908de32e87d90fbe1e2c35f8d8b0a5901b632b8330803b0cd46d5806d05ea195400e86a719062d2a036c01d066a170c3e6401d8b862f5419a84e51b56191432a85d30bca32b400e81990a8a0b3c10a806d076e149c85a401d866a0a546d5801d0b860d5c2e982370bca3c1c32284e5195a17d46c6830b0f961834293851b08ba0f0473a916b219a0ab410b91008c1b0cd414a8dab06ae174c1778d8d05ce0c2c32a84e502e20edc1288a7b0bca0b3c49383cd223d174e14a860c86af36ac2e186550976174a11bc2f509ca0d5c1738199046e367439b887e8ba7174c167916a8caf19ec33b8a8c8bef19743ec878b0bed0c9e19389348c0f0cc430386570fb219645828c2718291f36242865d0fb218ec62987cd24351b06319862d16890cd62e183350d812d2e2e18b4a8d831b041984db780d60c742514dab8b863ae45ea41418282118c5784b4b96960cc25e8cfa917a1367e0c682c09b3b16bc94e84d483d70a5c0f54d9b8c8a15a4316869e9b233c1c0354d8f9c1e4cec160405580aa00c2493c9270ad10f2e1e683ca9b1b0dcc1b58826985b040c93e8c2d0cad362e308833097e72fcc5374d878b92476a6abca3908c62902582c63b0fd619dc5824bb1863e2ec46ab83ab1ad1129e13e84a68a5b126c6c344f39ada13ca22ec52d08ba1ff26c3caf126b62b626c2c8ab079e236a6c0c4dd09a935fe10d90da9afb11b42184b5580fe01f405a9244839f4a5c0e745bb89720f5a122c5bb048913f627e91ba954316e458c4a8380962d52407c5b915491f3633d86771542203c54146038f9a180a57ccaf90d69027e00c809e9a473acc78b800093534c4c95f496d9b763ca46f2812b1f5904a60948dbe8d5b0d343564867834a06744d4469d90ce004c095869c85770aec8ce459d8b3a04ac458486990d2348c6d946d592da1b544b743cb879614d25f2cbe5037a14d26b3cdeb085d359695486aa8f6f19f497944998fa2380c76487b70931324e05d85fa9643324c5904d5f8d4219ba6aec9b512c92d0e9828b429aa3228c90b4d4f8bda2d7a527ca4f09a922ee33c88ba9a933914839812d1fd9351633d8aa69a8313ac57a458b8d0e19f4342806b202a162a69ec5d51a792e5e11a8b969a7b12fc37543eb8c3617d41f54d3b842e43f25b7c4c51cd121a65b7812f025a3c2a433c86710d23e02694c02d06f91ae60cb86b880db15040364d199a3234a41d783b11ce934a673583b32331348e96f8dca9a3b347470645778b5217522bacd230aea15dc8ae4d23a1ca15cc8784d1da1ca0eac8744d19a30e46041da8e509a2f436c8b490aa9a2b0ddc41146c78ac61b1a686d08f1dae090c869458b88620bfa2c2c58b0b0933ee12791f699df112c5cb4ae395c22edc5714ced806e00d400046dd9c4a39dc2ed8e64826f04dc36e4ce39ce2398c2ed8e22996732cc67183b5075e38e2671ce4507624542411c82319c64d4c71f4ba7974e44f2675c5c724c5338e93083a31c71336e06f848099a347a46ad4cb3a2ce38fc1d9914a995737cc68b8dee990719f427088a4930b2f944c24c8188e636aa622c615093d309e1ae831e93fb067c4fe4c178ac62c925ffcce9125f4be43d646d3925e1b4c4b04bf38cee0cc24a8c1f703ea27ba495c951125513de26e84f68497495412541fb89ce07ea4b9c0d512e50bf606882fc8adf2b4c2b740658a920192182c4e106092556343895495a7)))) (q (q (ReplayFast.packedGroup 6 0x1d22001c71d000643b423090550a3643a428384390d4e032407a846b0f0a4a8c0a3808d006a38320a3c461094d03d628d90e9080615ec87140b581ea4cda001c6a70a3643a405a814721c638341fa8dab0d8a4a8c0018b830e39000e2778ed7016a4154813814d1e9e000c0788435109913be05a84a78a2e415221ac14b028e438c28d90e91c1a0fd45a0871c828f43ac05a905511d24394371814687eb02d400186350c5602e465e8cc100461f7205ac0bb016a202486a40af886a439a001d0eb0dc602bc87280030176051c3559054828f3b5c70686a703360fd41ba86ff0e2227643618147112e409a0a3c0750a3643a421b805f019232ec28291ed0982409c0a78179034e051c3ba82f926cd0dd682a84a71c1902be38e8cc1197a02ec00180af21de23a4871851b21d2100c86a80dd1c1a0dd42ff90f10bf6438c28d90e90806000c35380c9197a33042c888b321ce10d4235850512190dd682a87870f0a4b04951878306e902be1e385851791000e28d90e921da000c28384ee800743b405790e50dc63b5c00184efa0aa118606e90d488b34cd47e440039c1a000c28d90e908721a9c06483f50f0e11ac1fd83ff0806439c871834917850fd60cd86a701721162091d08121c5000e02f851b21d210e435380c921e2435406e90551c1a000c873834307fe11ac09187870f0a0fd41cb8de4800743c486a80dd00be11840014459a5821162230d0d501ba41540bf8e0d0a3643a421c86a7019202ec2f7852921c60fd43c387a108d613bc1fd84c125490fd635380b925064b0452489d907ea3f22001d05500ea146c87486a70172000c3618460815f1c7487686d91c1a02bc35380c921aa037482a86b91e9e04bc0a98bbd13b11ae628d90e908721a9c06480bb0f061b2c3c486b88f071a9c05c89d914f61f7236cc6d90e3b3b5c371c0d921a91b6628d90e921da10e435380c9017601d43718fc900b606243ba86d88dc702ec05a86e320aa2d3486a46e380ea146c87490ed08721b8c00186ef80b23832371c6a70a3643a406480bb0db31e0c35cc46b0806438c64490ea8d4f43ac35380bb0d72322487146b98a3643a41d88e0c8d4f146c68e465987d64c922bdc51b21d202ec1fd83ff20ae439a299c5631745146e07090d48a2f053c81344a78fba04bc99f8f4e88c3383482a845993b211163ee83f5825e29ec7a743eb82f2409a1bac8e71e9d0dbe4be81a312610cc66128c230d3d08961778295200a47bc17b82251ff909c632286e284df07d42dc846084971a8c2e68ade847717d48b942378cd244d20ffc5a10b4a11642fc41fd8c9e19aa0f4c0ab0a1e02ac08785e526ee49b410a83eb0b8a3d246d982171eb501761988d5c807f18b42f2803f15a6159c1b7867d0c5a1894375891d07b647d420384c70eee1cbc22a83a90b3e186c3b4403f83d200fc12783e4807f19fc0f481e10d1219f4318862d0c4a18bc1fd85e5048237fc1b681d50e321c7402e81fd04e61bbc2bd803f080e358c3da872f0ed2061425341fd84a20f920f4c62d18be1a2433e80ab0bca07a41388cff0db200342bd41e9815607a494c83e483d3158c344868707f61794137853308624b6c1ed87690dde1ddc39281d505aa017c222804104f223d41fa86fc81570bd4456809d09ce0bd4055802d003648f2055c0ab013a0bd42f2864503d211bc28b9251246507a604e85e5246e02ac62b84e71b8607a4228845519022c9432282f5017e07f40ff85630aba491c93a823b1b6a1b8c18982370a4e0b3c42084f10c3644920ffc0bf125d07f604e85e5246e02ac62b84e71b8607a41f782f50d7205ca0f4c1b703620bd42f28645190a1edc28d8e1d049607f464a40ab817e4aa405584e7013a0bd432281e90d4e089c1ab857906ea00b491e41e9817e4aa4055865915a607a2055c0ab01be381a0f4c4e711fe07fc05f92a903d2131a32cc0bf0b9a356c60b892e83ff02fc0fe892e83d302fc95486751c3902fe05f81e903fe158c6648b25089222fc0da81af018d07fe273809d0f5a22fc17a85e50c8a30c431786250c5a18c42528dff005642040b941e9817e027427382f50bca49b45698bd503d2005c4d38d9b104e0c9445f40bf810202d405f92191c0d07a617a88ad09ce19142f281af03d249d46188333065a20b432c86250c5a1bac3b4923b0cda11442cf8dea83d3027456981ff09ce179412781e89c0f02ac664836f090507a6322823b03d20c6c41346118c22184c8e5498f8c7e263a151c2a31c521cec2ab8c458f223112701c1f30ff537fe322856d0d0a18e26fbc83f194535be6b08d6e9beb25e423289969bdf0d042008555238a023207cc6330c6a03e235dc63d202116762ce86ba9bd7170c4514de58be20fa26f1c4c109f1377e059845b0a61374e50389f4942f285c9a581f713e9285e9a58a16984f193c6134dd18e6a1e2c15086191f4d1b6e0f98247848e1b6c8ff4dcb8756372a0fec1ff03fa00c26e7c651059d37362878c089b9733b40384abfa4be0ba6448893e85370a6c17449ff8806240e1d186d10ec64a0c19f82d906d215c448149e1908a06944a8c951145a07cc4ff433193c20cc40cf8abe9b93171c9b04dc5890a48b26e1c07d010210b2614ce3d1c8613146e94b4396862cda5d2cd1918522e926dfc5c526b535ee3228d7a9b771904754486583f2) (ReplayFast.packedGroup 6 0xf0c87290ef074206bc3618765262a15c46308574835f383400289d90ff2203494c8ed6829f007c0a383c921d5007e00f90ea8293383400292c1035d007e874801f021e053c8719055028e0e840a5902702f205220a7d055029e06cc1c28fc88367051c1df90e51c1a0f341d0800505fa12ac87681b309f213040bd814b0e024ce4813414f828e0efc8728e0d079a014482a83a10006043407280f301de409c5e38fc905fa12ac87684f9098206f43808145029e3b5c6438413191906f6706800503671b240d7c9d91dae1fe4636880c803f43a40a383a1000a000c0d790e300a20efc70690e503661acc08691c721da03947e484ab003e046a0d9d0e91c1a034c87280050296057476b9027006a276436186c509fe4a8c0468d1f07f6439c840838501ca3f240c08443028a4cb487641af9c1a043c002814b02ba2d0476b4149800a000c706803b25860c3c14590d4828f12dc875411f8006051a05fc003017d032600284f9225e43b205fc449090102f622684808087047c8134005a1d6010c76b8e0d0196016403a800521d202f482a80030a4a02fc0df86b302ee063c0c690ed21c23f2406483a1079e0f0c1e490ef21ca316487184ab067e0e2c941928714f243541de8806819302f482a8003000a43a429280bf177606fa05fc0bd20aa0014874852500863b5c70680350196000c660814b0192362c241847b0866112c224844f07f6139c87290e721e202341a186d10d9a4a0c3ae814907d243bc9338dc5017e15da064c00521d20f2487183c321ca0cfc1e790ef07424354813808f21ca010c76b8e0d019601d400290e9017a415497c8bef035e4384059818321e215d413f8c3a8087383400290e90192108405e9055008605747a78165197a33040958fc921d6277c61890d48193032400290e908f643ac00290e9079e06cc541880c8367001487490eb079e1fe2064c0bd20aa001405a90e88087001487480bd20aa000c02181bf016b1494875404381923832002ce0d008602d405e9055000600140df851f21d5001600280c9817a41540c680c91f91010e00180b5017a41540d98043037906ce05e81c520a9010e17580b5000a02f482a81b31c1a010c92d8f871e9e005c09581271f91010e6608cbd000602f482a8005016a0bac0d986a5171e010c13190f885d702f482a8003016a06fc0e2c18d1f92001470680c98256032205ac0b521ca10dc02f800508be02f482a8003197a33040a5815d02ca058c7a7902701d2383468e812b1f9243ac0c682eb038a0c6c19990ed064a25bc25c432582ca0ccc0c6816308be2eac19281271c3a2b8c1e98a0f21f10cce0c6933b01ee293c27c431b9c1a034c65e8cc106660c6c61890e117d6434c3fc90f90ac627c2199c04d00060cca175c005017a4154875816302ca000c65e8cc10a4e1a7c17590e3009a0cce54b842519ee43e2175c0bd20aa409c70690eb0a2a43b4293850505d6439c2628abc85d7330405e9055000a059465e81630d3e3834069815d1e9e409c074814b016a439421b805f082e2a7c6cf90d321f22fac5f790e085871154129c5ef21e102d600280bd20aa02d4064c6b71e9d02d670680c921c602f482a812b1f9243ac0c69337005a094c1e390ef016a20d419540b5817a4154706812b1f92063487580c921c602d412983c721de32f466086290b220caa129d027197a330431483b10ede2f6c873845721da136c2628ae08193001405e9055197a33041a386b71e9e04ac7e490eb016a0efc3149019243e43c48f085ff21dd001600290d5017a41545f782c0800b032487180bd20aa32f46608e0d05d643ac00284bb031a049c01680170cbe26ac2ad837c800b383400290e5017a415499a8f4f1dae409c0a8818d024e009400190ef0586439c129832b8bfe43c2175c00521ca02f482a93351e9e3b5c813815121aa063409380250192438c00190eb079a43bc2e182c321ce094c2ba85a316ca19cc5d58886858716cc1ee4005817a415499a8f4f1dae409c0a8818d024e039406490e3000a0ae61df90ea800b2ed43b790ed000a439a129c45507d9032676b840306b2117c05e905521aa03245f782b925f1032605e90550192383402c8403019e01d465e8cc117de4384161824118b61b5c95187890fee141497c833306560bac5e98177031a4c947e48a790256094c7a78bdf0d3d0bae05e90550666090462d86cd21c2032465e8cc1035e20b41758a7904fe094c878842b105611547a790ed21ce14f481342eba1c2033c03a87750306409a161c003050d0ae6870807f01020bac81390d308520b5c44e4123a66e3f2207ac6f50269032621d843921e220ac87640bd9c1a02f40cd90eb06ea04bc7a787dd0192043c0c9814b018a409c87680ef01a2066c84090e300763fbc1618ccb0ca236c462a84b909763b5c9a781c71bde0fc487340c98336111205ec19b06ea43b40978f4f0fba03bc06886370c5603d476b803505720a5414b90e12102438c16480bd21ca316481390ed02fe03440a790e121da0164091823f21a629e406440bd81de32f46608127017a409c0a78def21ce0d3c43a908f047e02dc86942c981de42048718035074249a41d8876f21d22e8487388fd204e052c6f74123824600d40018be10ece4a8c0458241028f0a1c86a40f5833604bc7a782c90fb9032616b8077095a)) (q (ReplayFast.packedGroup 6 0x4a0c083836905b207c457c40b581421034874805920aa035400f8f4f000a02d20bbc0a1081a43a402c905501aa007c7a78005037d028602c9055003e3d3c002817721d2035405081bf88a602d687680b502fe141c08f41bd829a409a050c17721d2016482a801f1e9e06f405090e50a42130481381458dc23832050ce0d02ee43a421b81af21c60cfc02f81bd014213a402c905501aa007c7a7804507b6001465d8cbf26e231ac361876509fe22f4326902700ee03a40bc814d0dce051436f86a909921234147853f0f31028602c905502ee43a406a8005000643b40bf8507016a06a40a580a0816b06bc8718005016906f60d790e307420e8c3b790e482ef016482a814f21d501668758003037e3b5c02c8449081a06f202cc1af21c643ac0408005000643a470680d30246016487284510ede0f1c87783ed1f92031c0bb8d6a838b13042634059800a06bc8718e0d26e21b0c3b292c101a6016487582d9038a3f240c6902700ee082c0c290ed08a61aaa105c4370102000c94382c3018d07160918005035e438c70693710d864964001811b05a643b2091c01f1e9e03940738122837f06bc0df83a10ede49a20dfc01f035e3d3c81381511c1a438c022800502860fec0df41b3823612ac379933317c106be00f8f4f035e3b5c0d9803d02a2409a0d9d0eb08920f240e241af835e43ac66b83cd079243a48778455065506be209905680831464240403d803e3d3c01e80e9204d00f687582b921d2033c00f8f4f007a0014706804121ce0ffc68f81430da20e8468e83b50dd20d1c47490ef020e43b401a894f0736479c25a908f21f2171c0fb8235248e2d0c5a283768083383415c90e9019e007c7a7803d0106001410590e51a3a372c0a187ed0d861b141fd824124b213fc918810905924154232804121da046c7e4933701ee06bc6c08ff48083007c00280cf0106082c8728dcb0d961e2421b8349010206cc02042c9803e3d3c15c83591ff2236481342b9a1d2438c0028b411c1909b601a84b6836713040d9902684170efc3b741c5880e053c42790548367007c7a7815101d21b0c27f81b3028906fe00f8f4f204e054470680050006438c5a090e921d611240dec525090106ce0c2818321da4384229880521a906be0c6801f0006049c98d81bf002e46ec27080c8829f3834224801f1e9e000c068814f0d921c4c0d7814b02a63b5c050c0a100360fca0d7c4490006120400285050a2606a40bf90ec829f034400f8f4f006e1124002800300e20e8423f410d91ce3b5a01ac035068e43a415c91e7018a053c08690ee829f00d44a790e9068e0ae43b790e7029e487c8f38457000632f466090d5035e06cc1bb801d0b8e2c1a0d9c4e304161f320d7c347009a34441bc84e307be0a2a0a7c3fb07fe0de40268ed6821b023c00185ff04da43c201ac50521d2007c7a7800521c643ac08681771c1a4dc406986c90e2600d421c90ed0a2a415408fd027029a06a201ac00521d238349b886cb0f12141402490e70fee0fec86a80350a410436871850521d200140018e0d0092439c0408451018d01269b893811b7101062298f01254e0fec76b80cf08d500d627b8c68803f043c00f8505000a052c01a8ed702ba415481381790082438c02490e901aa06a405ac71125824dc470640498082438c01a8ed702ba4154813817902ce007c0a58505000a000c65e8cc11c1a00ec06881a90e224b0403883a124d243ac225847f08422dc2020c0351dae059c024801f008232f466090d521d62aac5b84041806a3b5c0ae9055204e05e40a5801f0a0a001487480d503521c4438a92c10f1201047068d1d269202bc8478a8321a9010670680351dae057482a902702f2007c2828005029643a406a81a90e2a1e2438892c102ce13940018cc100824d248478a971b4a02bc54187f90782304a057c3fb082602bc2354041868e00d476b815d02ce0e8490a88ad023d00d681380b520aa383401a80cb0082438c00f814b0a0a001444b87110e1e4b0495189d9011a0e841fd92c8816b052c00f902708b202d402190e91c1a032c00286cd0d86347c4ec90e707421dbc68e4043800a1aba020c04101963832020c01f21d6010c7e4804106b2052c2828005000638345a090e90a4a415438b87110e1e4b0495189d926be023493490ef07f602fe22592e8808743ac00f814b0a0a0014077933b21da38345a090e90a4a41540bf81a90e224b0416489d8803f00140a383a1003e053c8718043021a052c05f83fb081a3b5c0208e0d028727640658c00817f007c05f8042821b010c00f8003021a103425e410d9c1a051c76b801f0086112408681470742001400f80430892000c24083fb10aa0904551410d87423b5c002800309020fec42a82411a1a43549d083888087007c0a3804301de43ac1e78143021a013c4064143829e438c706803b21ce051c1d080050296050c76b89d9019610046004143a1d6439c00f81470786439421e83cf21de38340a790e3000a057482a80d10b6631aa021c01f028e010c1e790ea80873f2487390eb003e051c1d08005078643940a188e10ed6478c0214143803e051c1e190e5087a3834877807b029e438c1d084ab21da11340d7814b00b619d482a405b8076439402d800501a205ec994935f18d61b0c2ba84ff0eea243c87082f90286409a0d7c01f028e) (q (ReplayFast.packedGroup 6 0x122469841479ee619a47cb41458bda1f220a1ce2b0cd238da091c5bf00de047e0fb82230fc61c8208dcc43093d04362e381fc8213138c4534107804e0054914820081db040c4c740e9820624ca073c4e515aa0802064d2430ad102f665c8adc816b096c01f88a4815f150c2b640a9860e4bda050cbad143207cc534403d928200f204fc3af1b4d02063228a6c80b70bdc95840598b861972024c4e705ea02740b9404589c63692021c1f70eaa184c5fd40418782487a01ec94903e6254a01ac5b913c9007e7df8dfb025a4122008c183123d0026047807d00fe3e54003886e800b0a1c4544003a1d6000c1d08e0d00220164873800507860f1c1df90e921de438c06983fd06820282001c01f21d200d40049055000603b4875401f80b2439c00f90e31c1a00141d8937100921b0c36285050eba016c2078bb721d900d600f90e31c1a004402c90e7000a112c22b90e921da0ec49b8804915ba1b0c2758810803f051c00f80350021007e98e8011a1d600f4004905500220164873801f1e9e0014001933701ee1acc81390ed09b61314193403d80124154008818d00b2439c00f8f4f000a052c706803721d64cdc09180f7204e00f428a852521da43a468e8185098a034c482403d90fe0322008cfc921ca0164873801f1e9e00147068037007a004402188e0802300f400f8f4f1c1a00dc0088fc901ce016487390e5068610f402f800920aa01ec00283a11a3a0eb487590ef0a2243c402090ed0312046c5ca86ed0de607241cb933307d20e4493385f116da032c86a809f1dad0106004877d20a900f60228e0d00223f24872800920aa12ac87690eb007a0e843be8d1c807b002482a85150322007c7a7803700b2439c8728343087a001401e90e901a601c436187650eba4c54522804107d100f6872800920aa01648738005237a00f4260841d148a3b5c3bc92c113b1011600f8f4f1c1a3f24073805921ce439421e800920aa00148719269036643b40c890eb0a2a01142cb90e8808b002482a819100b2439c21e800526e2034c3618c6b0eba27e420780418bda13045a390f0807b002482a8515000602f2008c01f1e9e3f24073805921ce439421e800920aa001400183fb002243a401e90e324d206cc876844d0081010e3b5933323c61b2c0548fb6807b3f2400890e907f6002482a90eb079230d2008d0270022034c706401188be007c7a780051c1a347401b807100861b0a004c6ef00120114874850701aa0164873843f02fe01ec00f8f4f000a00440de8b76802302048718011015e02d447290f1007a435205ac0451a3a4b0402290e901aa007c7a7800524023832057c045001243a428380d502fe007c7a780050e22047a01ec045007a3b5c04090e3009a000c65e8cc104fe09e487090d31aa60944212842306320a22008c08121c60044875408180b2439c004804521d2141c002810680230e84022803d1dae0024874850701aa05fc0028003079a05243888787002206a2022c04500b2439c04090e30682002400f8f4f204e131446c87050bae15541ae8144808b007c7a7808121c60114004805921ce001481380e9029a131408483b911b102068138e0d01a2007c7a7808100b2439c004817f000a131446c84ff0e1a069c1878c2121a9020600f8f4f0296054c4e38ed68023052c0578c86801343ac8768081016a347487680110006002205ad0ed0022007c7a78005000602d4706803701a201c436292a302861134289847d07f610740864143800a007c7a78e0d006e034403886c324b2050c7e480e702f64aea0a1d0ed007a3b5c04090e5000a007c7a78e0d006e034403886c3032a0fac03e805921ce10f41a18765071a017c03d80030eea031c22d8252807b007c7a78153007902d600180b5089a00440a18482816b0164873808121ca10f41a1801121c6050c05a814f071a017c03d90e901aa19642b885ef179a43c20a7c01100b2439c04090e5068610f43b392830f0e02d4282851321d203541fe846a816b0e5c02c90e70006016c874844d08fa0fec6f183e680b70e5c05a40118022016c0088143a1c6016487380050a0a144c874810780923832008c3a100b2439c04090e5068610f402f801f1e9e001400183c9079a43a470690ef01aa00dc038808f02921b0c3b29259071a15d43f390e102fa247c8698011032a409c7e480e92575016e1d0805921ce0204872843d00f6007c7a7800321c6041c22683cf1c1a43bc04780c7032a409c7e4814d00b5041e871805921ce00148748e0d26e21b0c3ae80b59bc6103a04fc2510471020602c90e7000a000c47490e30682020487480d507fa027c1d083c71c1a43bc050c5b91efd027e001826d0103115c289871a80b3007c7a790eb00b241540408ed702a600f469980811dae016482a801f1e9e054c01e81af21c601148758005029e0fec70692690285020604090e500b2415400f8f4f0ede0e848138e0d0dc213048fa408180b24154050840d21d20fec00f8f4f035e438c0028cbb197e409c03b80e902f2053408381bf016a05dc0408003018e065c8708a7921aa094404f8238837f007c7a7805920aa409c0a6817901d201dc05a817701421034874841507f606bc8718081000a000c65d8cbf164a05bc1778107018e065c870922d14f1041e1d18437067e017c06a80450eea4a1c3d286e50ebe) (ReplayFast.packedGroup 6 0x4600485c3011e17242a086450ca60f7c6c38b3f078a0dac342884100220efc0448817042607fa008c0730012023c6c38b3f0d0a0dac3228541078a207c34d85c926c20f7c2e18d610ca607e4946881711020e0c7d481c9124e3f940538079002221b45018a1d135a374c508808513f5004649e81f31e7d00262e48d610a8219143298d2d07ea0d0c0fc928d00220f7c6c38b3f078a4d841b5869b0706002440b881f10823ea40e484951fca3de4053892700f2499450340118b920d0c1f98011089e15041f840118a8217241a1928d22b607e41f983d700220f4a1a1c3f3019f0e542fc408981ee3ea47ba89a08023172472283c90aca459c008916108aa35ba008c0d3086e172402f83a10ae24c541a187670ed64a0c1cb92a323c6022414a838f056e44548a28011207902262e48d2d0a8219143298d0307fa205c356807d09823bdc1f387d50112033a1fecd2d01ca03dc7d48fed207a3de40c0812b25750fd61f985eb0d7a19721f9c5410b9235841d0854d0ca645cc2d085a7072a0e4c1fa8e4522ce10ec8b583bf261245441c183f300761bec431916087eb0f0c8b543f18ca617e42cf43efa68e419a151c36503ee0a8c30b86190aae364c2e943ed8eaa07dc8c943eb958a2b9455c403f8bca00fc6c843df984e1a3498043078cd2208a11bc237226d08ae03785bf077608ac3b8430594b62ca454e8b0f25ca268216dc1f705b50b965958b1114ba05344c84143828638ca171c1011ba1090e8828243213d0b76651810e849335fc89e4245a24a17fc88e41e5834a2c520d0c67b0ea902a61798307015205bc0b882e31ab20b920c5c1b909ca4cc20acc84712bd055631f868080f71e440c5407994de28fc4de8a5b144e2b6c4fa4077884a4d3a039c92100e6170c03b8d430f7d01de33b80730c7601ec03c85e10c12326a03ac2a914b101ce03a807307be01d41f687070f1a21ec45a8c6f117101d60ac81a110a606841f6815900ee01d4401819d01fa09140aa41a187da01d403c824902da1d5c18b819d03ca06844ac41e583e625620d0c64100ea01e40d08613111101ce03983df00ee01d441d830510f505660ac807300ee01ec03a88fb10a2238c267879f0e160faa0acc89507be23041f681e5120e056438388e30f1a040c90988f083cb079445782ed124a240416e43ed80e621420f2c0730cf60fb4419864103c90fb603b807511c60fb43a2870907d732a444a43e18c7a1a02182cca911690b7626e888d1b4909163848759062d01ce039892483cb2e2c48d407387be0f8403940ad82022c52039c0ad00e61212056c0ad00e6091403b807903ca21c2122c07302a6215c03a807912be21dc0d281f3048a0c5a056c07310b6226403b8079015907960f28894815b079443d4073815a01cc1f5807700ea3aec478890709d623ea056c4f900e70fac17a84e105ba05c4954807317c602b4039830517c622346d8890907e102b627082f502e202b41f7867507e3138417a8171060a387426a92ff0c6e09cc40292a085bb0b74055807b00f2244c61f892085bb0b7448343ed923622521f5c09d07da0fac48343ed813a138448383ed013a0fc423288d487e301dc03c903304a240d21f6c9d50aa2492a16ec2dd11a90fae46a807700f601d447d88f1080a1e0426542dd924201ec03a84050efe1e9c39f807700f2178416e88ae87c30f8448082f507d50f86480889507d60bbc1f082ef07d90f861f0885310ee19ec31f888887c30fc408083e1115d0fc603a80791006202c48d874302da09221f6c07700f221840f288a087d722347e243e9896e48421f0c74112350f7e75c88af112a01dc03c879a87bb3d8c7eb812b1c550f6e4ac92e712bd0f064d48d66877b41ac839854f20910ee615e8bef24bd055e0ab89d0821700c4844810a872329944ac892b033e26c21c6c217217d07d652381f510f90e2e98b833a8713301c605869e86fb27fc62d427583b209d21bcc5b30b7226621bac7fb12bd099e08792ff192220fc01f822684cb099c132436f92b207dc4ba434985ae257a151c1f706ca0a8a192c1f706490d06278921f1a310ce641f92fe8667106c23d432ba16e085c721432793ce040c58e415792ee28fc57b815715090c960f98a0a863705bc40d86910a690c6633d906285fb0bf449489430346251a17ec86713fa2692094c9a9076a0ebc0948da685f30dbc4b042eb9f1e1e3a170c36118a10b6e1b291dc85a7172c84342c98c9e2982161c5c512e10ae600e81ed134509b64a584e30c861a8445389710b6e0ae411385b7023e09b45c08df107621caa136c5b704d90ae6034811e85130b34251426d92b624b41b0810304a707dc1528339188a1cea123c6410f9108b60fb8958817b170c18f80bc84571ecc0fb8f088417139456a41fd825612c2067c0cf1a3d06f631381bc83f3152446641f18a8237220e4c69b16d506fe7be8d7c837b187c36041b380a61b1a0d7c5c723b5056e32086b503e6331a043c36b24ad02161f0813d240e0b6c973817d0e721ccc39d87bd0f2e1cfc38491a7099a327c0ad8615091e1244115822d010e02142ee84470f4906a60fc8246834f3e6c1d88f8883133f8471b812b1ed5061647782e08307491c5fa4179970e211a0bbc1f3170e40a20a9ca23162a25740a68a92829f1fcc3078754829b1f6c3098f028293))))) (q (q (q (ReplayFast.packedGroup 6 0x2f647ca40378d2a1a5c3458693006e00e408792f9065a143c1c44039806e4be4321832d027900de01c80a90166052c2d583a10c3a188c3218125059e0c3c18e819518e22e44650817d0186087c961820d006e0b2c0fe8bfc818731c4061840e832b02a401c8643016619140da8a17032a06b40548643037e16ac0fb8a4b14aa28fc146853b14dd06fe322864316c506d60598199032a191405081ad8caa33a46458baf03fa04b4625419582960e8432286431342256401e819903e6195404e860c824b19143218b75037e26844ac8c9d03ee3fc44c540b38d2a1a5c9c28170807300e4087850f16f900e608780a90b560e8432286430166083409289590072291c0fb821e8073256432189a1041a1a5432286970d161a4c5fb838910720ac4187821f17da07dc01c9329185a25fa092c10f0d2a1a5c3458693024a2fdc1c4812d05622fb2092c12b025e06d463d40b3821e02a41d086950d2e1a2c32186930166049428283cb0a1e2fdc1c48c1101a200ec03882cf0d920c3c18e8713035a05f460641258c86043c25c850f183902ce0878643024a02cc25c8c8b025e3072092c61d0c46190c92f9319059d02ce05486950d16043c0598535078e14c41e586450c861a4c0ca933b024a00ac00b8c75059e095422d822f105a03640e38199127a0c7a12ac6450c3e18743218c32816702a434a86450c3e18743458643079e14bc6e38195016626ea0fec6950d2e181a0dfcb9d18f61a5434b868b0d260f14097838901de0b72092cc7b0d2a1a5c3458693173a0f140978a7b071102a63218125264606fc054413d83722162092c0a9037e0494054864307421a5c167831d0b86016464787d90fbe1cd4391813d189e07f41f38f4107b504f632282b1024e334c41f8cb1042e2ee2092c0a90d2a1a5c345869318d204f42e18125021e143c19841fd8c3a188c62782cb03fa083411041258d2a1a5c65185c3191e191412a883f024a22fc6588c4f07ce00f20dfc5c31a5504f6062861d0c4604f2054c61d0c4606fc0628c69015204f61968321169a0b12061cc710d2a1a5c09783ed17fa049416e40a9837e0a04634864313421a5c34580a9066e064c1e240a98c8a190c55089a119ce2d7463486950c461a2c18e813d26d6030c08783f301520c1410e8b8c860b0ffc182821d17090c1632189a1020218840968957175e12e42208304818719143218aa11342339c0808bf701862fb209ec6430c8a2a844d08ce702021a5434b8621032a04947a08ca309aa203c087803517e204f418242818c86268434a86970d161a4c64783e7189e0494651810f127a0cc20dfc643037e1914063828b05020f7c34a868b0c860e547ac844f1bbe16ea140c64313421a54322861d0c461a5c3458693065a0c846958ce7154204041c49335058906fe3218645017202ec06e80d908020a041fa81bf1342285c6388b91081f0fb40978a7b17f906fe34a86450d2606640df840f007a170c34a86970d161a4c5dc8c8f025e04b41988385189d103e2e18cb08803037405c8643059e34ac20084058b862682200c643059e31ec414812f078a29ec41c43ff8c8a190c55281f7144d00d6322864300690ff61b2849887bf2d741ef43f58c8a46bc416820287e719141f98b85171a2e449a680c287e719141f68c2b18e204ac9a68bf687db1914097812d17da0ce461743c5878a30e210fc9a1043e01621f3c12d17710f7e32185f5114635e21e2cb9d025a31ea1dcc5ed16c10d0e6a78b5a863f285c5fe41b5856230aa05ec4e5036901ee18f8ae715ba28e41a180bd12e228e403d930116fe07b41ac8ad90202122408d4397834a0e3e171935687070c5c7fd875286d71cc41718752863f28e42b885b30c820c7c30d87c8836b19fc0da407b947201ec55886990d361a142a9864b0d1a229450085e315a2190418f81f306d6222c11289cc80f70e0c2f2864b017a179c84385ab1d722b744b8838f0a760e5c6728aa90f7229dc03d8a74872f28cc1468a34871f29bc53e92e515ad0e0e75c836b95d228e453f86db140102f605e8aea8687154c32543098206053a183c7530f3a2c5a174c1f702910afe271879508e6370a15cc307026d090e1218ee284ab20fc0cc4249889e17620e7c1cf0ea107262e68efc837730543f541b585de36920abc843244a0fb2067d0790c321e8a053c2491c65022615c85bc810b47642c540798c8a2f42039c07318cd004603986b0801300442a085c900f24c240428d390ace1a3461386990d0a00242e1808f1ac2022410980cf072a37f42cd925d014e072415b82bd0612340c06392d3037606d40ab41bba4be26820abc19b037619d466d88ed1092055a0e4c69b0d1a0afc19b93a101ba3312067c5c917e6169a053c25f222e441488d91251dc610042ed8b02811317242a08653259e033c2d040858a82172403c856700224c2434d829523f101e60088009011e17246b085410c8a194c1b583730aca207c2518d0300f207e44e080f7159e3ea404290871dfa19b434786911922022417390c504aa070455f4089a3b20c346cb90c324be39cc174408586d600240478373103e194c32285410b9201e40fc85c30022128c9468d030aca270407b8acf1f5226841dc83dc80f30e54004808f0b92194c32285410b860efc3e784a306d60dcc40f8d030112205c032c5f900c9) (ReplayFast.packedGroup 6 0x1b417240818c5e0f1202fc4d305c900fe0c788051001006e908807b0d0a06e490c8187042209842ef801a803b0d7403d400d87ca0bcc00681ef007d003600e800b013a094416a81ef03da1c6437e874f039a19f4172867f03aa1f0c26282ff0602003465783f70eee10cc39783450e4a1da419e805f0a0e011c13c813f02a500fe3438170803b128c1f2868705e60cb412e81708017139400580810316046c272800b010218b42f2856d0156007417981b9259205ba00ec6a500160d5c05584e5010217941028129167e00746a8803e8253002c272808103722f9c08dc25d07c903965478d951495002e09e800b04560662005c177026604dc0dc82050016008415789a107de144c10681b9026e05dc00584e500420abc099820513420fbc28988eb045625b408d813d2432052c18785ab055a231420584f50e5a4cc41108c55025203946fc937b1f7908ae0dc84e505e637da110cb231f822d9a106c13302ee06e409e84e505e6083422b83d30952328a106c1b9026e23ac0059219118905de09981370016486446d847908e2231209bc133040a04f409b86250c5a314c0bb81ed11b636141e192db0b3d07b633e8b131b6d05de0dc845d115504de27281b905e608bc13181708267062c09982cd09ca0bcc0c581b90d4a04dc1c58d3d041a175408c41378316098c69e83208267139401084a304c608ba094c1ed0332046c0fb8fb082372cd44d08a67029a2c62073d22d19b9027e46382e480d7160c2c681c6806f060c90885d4802312cc03d803706ba0d6c1b18af512f21714037810111a61f6c17192e505260a4437a87210ea62a1c75c8011026a04cc55b874b02f60c44181827b044100de259807b006e25e44c6865b0f1e1afc6df403780d6040430c828f093e046c3c78773020212cc03d85c500de07cc1dd84a1006e118c0ce8a871d722ada035c09f096601ec3508a4d15e21714037846302ee0eec1158a090ee22c6c39a85e5053e0a840f6850f03e20bd47e2835716423c1c90b806a813f12cc607809e806f12cc03d85c500de00dc1dd846315fe28144e98a870bca02f204fc07b1482295c6ab85c500de0bac32d4029a29e4524262903680371a8400d927b005219a4087850f199d00a6350801b24f6043c04f401b87420bec15c8cb3026e2ecc6d8812912b2006c014802f06a6115c3b78bc90cc20f4418f806b130e039c2fb899b03ee16fc1b090c081cf1a8407388ca863f0a9c0cb831f0a050f461d08137176636c404fc50f013d0bee1d0933b005a0fca15cc65f0cd20e8415c8bc90ede2ecc22b858f06a2363c0cb85af0a0504a643483c102520ed41d78de883a337542628e4c834f07441e8807a80a70ddc0298d2909c6179c546409f834e0bec04f8dac834f069c6d943f397660ae2136c959096609b452343ed930a14d21f3c26d12910f7e3f08b3884cf19dc0674015802a099a132c01504c90f2e00a8ace878b00543144395802a36321c4c0151a690df600a893483c700540f1406d802a01b21a6c015095d0cc600a91e0856b005415a4321802a1eaa11ec0150479008e00a802283f700540fd431f802a220218ec015122d0c1600a88a685c300543f842df802a242a155c01505550b7600a82de85b300542cc42cf802a2102146c0152681089e00a8226850300545e7427f802a26aa139c0151f51095600a8d06846700547d1422f802a47aa0f3c01503cd087e00a8c3c841b00545c741fd802a0d320efc01503bd075e00a869e838f005431c41bf8c7a2c7a0dac2a9102900ee01d80471bc106b63e6844b20b5065626f82e4830f00543d581b900ed04f60dc88be8277208c03d41258966357a091c5b9007249da08fc5b100f5042633486ea81a716e408f40c3824601ea059c46300f502a61b0807a810717344124073802a042201cc1f70fc500de0fb82e0806b2c5449b8a64802b01cc00a8645006a00dc01c86431a0a336465b80b31a1e175404180a919f1020e2b88015010633f416c82330ed9020e00a808280e700d401c80150c8a190c039820303b64c9c1208c750066014c6828b99196e2f5c67c80b318b6100c1d88d0f120601ec67e8083878e3422039c035002a2e6464b8217196d00de00a86450c8600da01ac0150c8a190c01a80378b9e2d746874035806a15c401c80151a1e34145cc858f0b12034c67e8d13075600dc5eb8cf1055a0ac467a8c3704fe061c039813b018633e201bc0151a1e341401b8c97075601ec34a86450d2e190c349808304e6285c0cc843101530f346844037802a191432180a903ae09d41018cf900662f5c120837c806b00545cc80391a0a0ed403d85ab0bfe344c2cd83d7006a00da061c83d1a0100d6321864519ce00545b980c3059e12e42e182ad00162a845bc80348187190c20240a980a6075a01cc0390152191432184bf25b60f0c05485ab0c8a187c30e86430b3e2d72054c0c300720f3c05440c3802a191432185d51a1d02ce00a821b173102a600a8d0e80730054684403799e2005601b8039002a191432184bf177100e6059801500724df498e80a880730054059876f0d2a1a4c06180390f99030e01b80150c8a0ddc05440b3802a4df400a8643016612ec6b840b3802a01ec32183ad09763552054c01500f6190c25d8d47076635c201cc81d084d00de9be8015806e005403f802700fa)) (q (ReplayFast.packedGroup 6 0x3fe02c82051bc648441e685cd061e03fc323886b0a0e03544b98439162a2d4438a83650745092e6f181d50655084610180a1003d065e02c82f30d460cec1e890f280db395c2628dd680430164351806c8037006c0108a4081ff16ac1e783028043016407f832f004103fe5268a6f01fe0d942448fcc81ff0164521801b1476008407f83651696294a07fc05900420814532801b14761194908908700b20f341e7885e80ef01bc17c402180b20b3402c8021021e484425b828312b201160378da2804301644ac9211096e006c35182f3001606e427283af004208442518da5189249ec0cb804502764b2403b404588ae2ecc5ed8db124bd006e02c921101fe092c25b82cd00b20bcc251801b0089092e07f83d113ee016407f824b14d2016410286a301fe0c7453785ad04de0b4c51243d180b21a8c0068226865f2d2c534410989c6042207fc959021e29341d789bf01fe30241978a56875f0b3402c43a581522932084c059021e04242d4434b9b460eac7b7431180a2330a181c059119e23743348e6f025a401a17ec06f077639ba056c0ad14c90be61dd8db28213042437842e3a0c211ea148c76f03a109e68658e01076642fa126c3b3074a396203dc07b076a0ebc1d48e4a80f7093472a807b1cbd09de8c883a71cdd09861e886ea83a3098413b81d104f20ecc13dc4171bb109e68be84c5207d07461da83af03a109de13b83b5075e394a13bce6d0766460a130c3ef06960ec4213424d87620eac8bd4231873a04ea0c3c187005108ae03781d4839b08ac71d822b039a456a03bc17500ee223a117c2ed05de0bf207ac10105c603d20f6c5b303da08bc53585b31592069418b875305c62c72117c3bb0b72002453485b9158a08860d283170ea60b8c58d41ed94ca16cc2dc83bb162a04040f68009041b099c5a741ed962a04041338b5283cb09cc84041d5a1f6265a0e6c3b522a9062e55c81e505f1061e61483a7087d05f602c80bd046611ea0b6c0b319bd055632083c519bd04161cf81a680b7378c8b24059830e0554082805b03da0162082ceb90209055602d827b1b29016e02d820d02020a4202dc15500b6016602c8231019d0556082816d0622103c13c828303e60a9439e8155041905b60c58e03045d033632086810e7a211c0664105820a08340b681870c7e073433b86810e7a075495e822e82db073433b810500b6062c2158186820b0984106863f04f246e417b8105200a08ba082c10500b608bc0c38d9501f6098417a8221046205543ad8d77062d04160c581cd0db6061a066c17d0fa205b46dd91ad049a041413b80cd011a0c0c3a386cc86b70d6c018444d80de36ba223c02f071511160db889a888737ec7df812b1e7d026e1bb876f263a0d1c04d444187ca30a41d5843fa2b240e42629152887b19e428682d488772f749808376835b06b423d443592d62ce2115c22b075a0ea471f422b84563912219c4331c720eac8a3443380f60ec471d43f587ea3db21d1c789074510ae13d815a884f41148cd84c5232d10966d68f9b075a3e2a0a8cef5207605447b941918322311a20bce63098a39b20f7c75b23a107b60f6810303dd094640f81c684430d4c33c8be90fd21e5c1108251041a2c9c0e6425189ce094220ac01d1ff10886272822106a50db61b6890906a60b92057d21d015d103e02d818a8623121402dc1cd1d7219dc0c386410d021d6c130805b062110160378e6a87cb0f948af44019276265454c896487ff0b94484836087ef0cf429643f59b460e9c7b742838506143a1f9ce0312bd042613d8a472422128c18f8108850703ec2728282800b0cec0eb80d904c600121f7ce7916de37721f2d165098a40ea1e8c72707521cba196c8b1075a0cb21e5c2ef23dd0e862d5882516b908ae1d5916684430884275822a86d30e841b4436787420d9a1d1c3a108d501c61d0807080f70e8c03d43a9875201ea1d3c3a700f50eae1d5807a87630ec403d43b5876a01ea1d6c3ad00f501be037807a875f0ebc03d43a5874a01ea1d9c3b300f50f16233807a870f0e1c03d43bb8b8a01ea1dcc4c10a050e2e260849685ff130417f436d89820fda172c4d505c90d8e26b82e486c31364172435f89b60b921aec4d105c90d6e24982e486af1254172435389c20b921a2c4dd05c9061614a818482530aa409440e78cfe039a150c2ef0541024e00b8092859f0b3c0f14185a48206121a1c10f1b990d0614c83ca867b15341af43358a82194c09b432da14a2c14773431f8b6e01ea180ca2f158629cc5548ac685f741b4334907e85d72c7c51641bf837e2ae216aca6502a621143fd42b9868201ea150c29d23dd0a4e68a807a81cb068c4db405980b20392148c059134108c602c823084f7016449e427980b22942130c0591599094602c8b06845f0164557422b80b22cf2110c05916b1083602c8b2283df016454741ed80b2270a0eac05913d5073602c8b66833304046ca418b80b228820c3c05914e102be2f1836d015d05de6c082e482df3874172413f87720d0a09bc67f052a071a044c4030001021605d867f01090166044863b00b21f6439a87eb0c2619dc50f902918050226044813701560cd2044c089026d04f65d2807a826f01643ec85b5119223e2099cb6114322a9c36d8a6882530ab45c981e08137179c216809b084d046e8d78b5480db) (q (ReplayFast.packedGroup 6 0x24e02c8169053a00b401581211a421944092805b02a60d5c17081c70a9603bc2e68f731de219c4287868f012505a681d816d12be05a40cc911c833f016400082990056194410a82c723923f2a0ccc00100b2194414c8d2118d20c348a182c506823f2c16b80f722260ca40f141698242049402d8001024204940a9816920de065c9784125824a01620cbc2f506a6328a090d163096e05b4090405b82da075402d417fa10217f402c865f0ab609ca0b6c0011c7e05a4837812f11ba3dcc53d8c69223905a600092f9223905066af8058824301640a981411ee604846af415380022e6a0a0c059021e13946d886a11a42082c113928f22960fdc25987e10a562f2c0d3412180b212cc090413399d2143a090c00100b22564397812107760a148b38663096e143c4c38227002104c60d28dec8243016488e8669077644ea08bc133063e381403789591296257c432899e822b000410180a1050a3262084c0010406028414290aa81ff0eec04840fda0c625e2073c0e701fa2c54532864101fe2bec08480ae81ff03fc084c67716ad03fe0008ac1015628541fd814b0c821a048dc875b062e07cc06640fd962a29945a880e981520c7c9c340e794ca278c046810304ce2d5a072c2a9043d03465c4876f23ce0d44148805e811b00045268ab9021e023458a81c10316034407e8bf901c90346000864115721ebc3a9879d130502360468986815f0eec0b6408d8002293455c819d01fa00e402c8001149a03f455c819d010600043208ab9062e053c183406780022ae45a48b14807301bc37b83168037016403780771b4619a46d7400580022ae4526803926ad000602c82cd015e01640008005021e006c0338489011a0114102849d25ca1e4c37c80d102623ae40a9819f1389034602c8005021e03447b7808d008a0814000811709563ddc2f9800e81a301649088005021e023402283c7210d02360008067091212743c9873d1d720f6a020c04102423db41d88f7280cf261c02c908700b2001408780450b9a006c0a78b1a80032c34002801b000204040744001931a016404680d11672001408780010b9a16cc7bc400180b2006c0688205000a0d0c08786412422039c12090870b560f3c1e383cd1ee6368c7b78f6d00ce22f45e0833f0ece00043b080ff1e7e07dc697864906d103fe002810f25323d8a073c005021e006c10183251e7d034602c80050686006c90884b70506033a051c0a904a502360468eb9000a25ec33d80a2815f0014287408d80b202bc4688eb9011a33ac00280d101ce20fc5d18c5d1eda0ec46d140e7800a043c79f40d180b2498c675800521661f940a340af80b2234475c808d19d6001400d81f303ee351405780d101ce0f1407f80b3022a04245408af325ca25d208ac01b1292282c97289ec81ff083400d40e780b2498c002810f028d034600d864120062a2a057c059003607dc6758005148d028e02c8ceb000a006c3aa8a46811b023402c92110a4a0014668408d80b2001490880a30506144c28e810f015e0fd402c8005021e0a0c9088da3138e33b40008f2b01a2144c7bb817f0a0a0c3c78a8891041e06ac77f870f254602341fd91fb2616049a057cf770ede2e847b883511b32017a051c05908f6028c20c82890b52421c328841d066648b45cb8005015e158c2ad824300f222444d740af800a34a427d88f3263e224412189ae8147016423d80a3172e33bc17885e701fe0a2408a40a380b2028c67586a306aa080c05780a1001902be4548c650359028e051844b19de338463288a905c5028e02c865100b203fc0518bbb08f61a8c33685d10bc610bc4da844901c2324c1aa80af038a039c2b686330b2e0b92073c059000a1a8c1aa8aa307ea3ac407340ff88f610240ca8c650396061a073d2272249028e23d841f0842275406d82e32386112c036c18706c500866918915074e360a006d0b1215e0e9c6fd40059d720164036800503360bcc00d86410d4600344af867b20c625e41e8899f129608a40d480e704e2266a006c01b001a2a4408082671559003602c806d000a066c17986a30042028c5a5828904e201bc006402180b219ec84385ab0036190401081990035028e00d8199163501b600281b900362c540a9828f132e1f6c59840218a6e418c50483d115e1003600680050372066c00d8e3f01ea0502006c059242200341e79086801b016400281b907d1002e1f7800b075209ea005c06d1cb9001602c80052422003400584b6801b01640028197001a0ddc17986a30676312411a922b242204ec25b91e71b6231ca006c0590d460bcc19d922b001a016417986a306760014624828719d608d45b48059000a065c8fd91b312aa421c0b587b125360c84010890d0881003602c8ceb00b20bcc351833b046a00146248230800b016400282f311a208140cb86a3066e0cec0a59211274208d414387d301b24cc40b583531b6211d45df8c47110a1f0410a8c2907ca000c0068217003d0036001880d042e0f347678b41215d001602c82f30d46003405180052661028e02c835305e61a8c19d90870b9a484432f800d11a2081419b801b014605ac12e80ff24be064c1be40ff8bea378c0ea90b722e207dc09f40a380b208141a98de324220bcc3519087079e0f341e385cd0482234419b814b08ea2efc0b482150146000c07f83390495) (ReplayFast.packedGroup 6 0x3241e08012819306b496a82d9147a0f4a009c29100260d4c2738dd91bc6105c1db888480270bd401982ad055206b4737934d1c021cbc0648e4f07b20f4c2a780b7002504c61fc8845007a04c418640138e5e0bd411381d71bfa0be40098ce315f90006000822e83db00040f6418b8002062a02cc3e700b10bee17d8058883f10ec02c441d995601620dfc001037d100600084008603000418042eb80020baa042c0010109020e041805884db09b402c411b8002046a1f6c00107d90046008805888333bc402c440f800227820e4c1c900b102f605e805880bb000402e4143828601621f5c00107d51026000920a87f7000462043ef800246c21f4c00109d908de11b8058821b043402c42c9859201621c8c001072106be0d78058830700040c143e58002373a1efc00124990f6e000850a87a300046c543c18002130a12fc00104bd0ede0009246875f000463443a380022ffa1b4cb0b00b10d96613805886c300044a24355924601621a4c0010ffd0cee0008a0c866f0004497433380024bea197c00117c90cae00086d28653000444943258002365a191ccd500b10c4e1898058864300044ed431f8002298a187c00113bd0c360008950860f00043d4430380024bba17cc001202d0bce980805885e3000497842e7a60e0162172cefd00b10b8e0008c7885a7000483d42d180024762166c00125510af67e58058856b1f5c02c42a1800234da14ecfc500b10a463f08058851b0004862428b80024222144c00120d10a1e4c08058850b2dfc02c428380024aba13dc001184109c63e7805884df12cc02c425d8cd6016212dc66500b1094e3508058849f193c02c424b80022ada11ac001139108c600089ca8453000455c421b80022aca10cc0011455083e0008ab4841b0004186420780020a2a0e0c00103810816000896283ff00044b341f1800225a20e5c001146106e62e38058835b172c02c41ab80020a120d4c5cd00b106663348058830319c402c41758cde01620b6c00113dd051e000894282530004562410b80022b2a079c001159102de333805881170004539404f80b2173404580b7009e076496985e50e5e39bc4e080f301e2340c91040b780020164718828524da07c410a408b80b2173404580b11c01022e000808b050a38c2045c10f028e38c203cc087011601e405b810b0252043c0a3c24f006600046348a7b25fe373c07882a1061a0b2a094c0b1212a086c865410b80020a1405bc07921b2022c10d913a80f301640458069010e00cc03c810b0ca20ac41568efd1fb644e4893812d0cce41940878bdf02ba057c0a581d718fe3ba481a8129221a02dc854934d0bca4b4a085c0590002022c0348087006619441548107021628f40fe8d0305ba0f5c4888667021e089c142410b80b200cc0438069011601e4083865105620f641e9859504e6000404392ff05160374181821d1f8604b48264079810e01e4083c475042901e60198087011601e41568213020e1a6c8ba8b3f021e0bd41778323007a257c81190bb05ae4272083c08b010e01e401980690002016432882ad05524be426180c907a60e4c2ca82dd021e09cc1c5835302e1032602c800109860a1410986511dfa014451e81fd0216340c16e883f076e244463c92b680f344ec034821d21524d340ec92d30bca01e492b82148117016404380330cd2172c04580c9227200040349247051a085451e802f0209032602c80330cd243f2045c087042e01642e680330cd20ce4864407980b207649a692d30bca1574910864f00f209cc17a8107102d021e02c81470002021c1428f66810f000402c808b03521f840cc80c91f36306c019816d1ece021c63485011f32023c7cb866703020d4c17a822702ea075c04b8cf6835306647cd8c1b006606a47ce8f67010e06ac0d68f8b0ae616e45af41ad85560e7a0d5cf9b1ece021c0b683c106f106a62fd81998002491c7b34181800207049788f32819300047cd808b1ece021c064816d1e662aec0d285b9131505b600092f91ecd03262dc8b2d0b660f7c02c408f89d616e45a8408b81160162043c001010e05b42a08285248e10945c49308810f00040b685411f36023c60d8033050a17949b0884b010e032412d8cfb25f236b47af821b1eaa0ab47bd8831056a0f041a48f1a82db00046d68f9b050a179447b821b1ea903fe00092f88127000402c80331b9e13943508ab9012603fc3358f05260d03fe02c897f006619a425982fc8127000402c84e50066020c1dd80ff02d2066c1428093260d05a602c86a10e5e082a0a9c0590b563bf418f4151811a275a092c08d126104860008d6481d7000455d40cb80023132058c0b121fe087470840b18432085c73740938cd244ea038c05900e200ca045c3bb028e3e6a038ce6f0cd239aa02dc08d1365015e00084f28097194402c403380b204840b6895902d2054c12082ed00ae173402d81f72166077410380330096013c71f8ef502a2032c045930f00e1016e0b6899a80af024c02b805b22ce05a417682e71ada000c10c911d0a4642ca02dd167011e05b4090863502a6212c1bc405782d20a5402c864f0242172c336868f0fc240ec02d816d02a605a416892a1016218cc0ff82bd1fce03ac0c080572575024e02c816902420a74049864f0fc2172c336815300b61a3c950835701630b941b084530161)))) (q (q (ReplayFast.packedGroup 6 0x176058802102220d641e684190d1e1a44078838506660d0c29c81c10afe0172078c02101620f3420c86910d1e0d6408880f1147a0acc17b816721860a220b3c63d03820d0c0078539080103c60788359022207041a1800f02d103c60788167004202c41e684190d221a3c14440f18946012c84080f105c1059e0588021079a059a0b4c5391339059e251804b075e078c3fc413d8a9a103c4a04113824e061c06281c48223008425b8111022626740d4899f0bda16cc11d4113822206a409e811302ce29ac53785ed03da08ea0b3c641029a08a40a0c1bb0ea6474209ec11314ca265c0a68b148227044c4c48a65162a02b41338b2e822703ac4c68a57034a0e3c58641118222262c5848a530202099c599411193362d440948b1b01b629a2086c00b07560ed48c59195098a410a083c1d106c504162e8855b0865038e1ba895880bb017479540e18356080c422909e81bb206410140dba57207bc3c940d7840600f484f40bb81524772058c4b70041029e2fb853307ea368c7b68ba1076200ca04ace2b22320e9c88b406b8bce10c2030c99b00af010c4ac402f94ca010c5a84021a23e008413881ad076e09ec019806b195a0252010c021223e0edc017805704f600ca02bc45f00ae06a446f40579a4a00d6535875516bd00be1db827b005e00ca010c5f5014e455c030916d004245ac01a80570d1a02c202bc0570163012c0ba403583520e1c01a40578d2204249108056814f00848b5804b02ea1a3434880b1073a0e7c05381a90bee015c08440b1876e447a053c39d073e06a42fb90b4804316ac0104095a29a0ec4720406b8756390201ac5ed167500be72083b1075645345b49156804f0b1c1608295064900860258180803344b408281428003029c06b85d1017600bc06b839900d600ac0138019106e00040d380db006a15b49a78001003200ac06b80a7017600bc1cc81a701b6117c2d5806b02260254010881319bd025631f864100b500d602580bb005e00ac00c80dd01ae029c0008399034e00d42b0817d0226076c06d845f0b5601ac01381750536008415788131b8e253466f40358032009c01588370d1a1a440ee856c800300d406b80a70ac600046b68110806b038405385631a2d0006053855f0ac646cc07080dd0cfe02ec01780d7073201ac01580e3012a213421182e7020e096c0eb85ab000235a40099083006a05541c8400181620e4400081f3078a00d479e410780660d2c1e2803481c3029c06e80bb005e035c1cc80e101b2069c27d85630abe06ac1768fde814f041c93681ab01ae00bc09e91b30056041c013856f03b2029a083c0d7005e13ec09e40dd81ae0374017813d05a202e4015812709f600bc01380190096207c12e82cb0d1a27ca06ec019004e00ac06b85d1106e0374017881f009602ec1cc806b01720b4491981c7020e04341c585010282069c3d891b3012a065408983630826038c0e181ab00ae1a440ba82b11b8e24fa0a0c0d7021a35b4083811181b60384134806b017200ac00c8111024e371c775894a821b00640178027103e012c01582d101723f42083c019005e009c40f804b00560b4405c81d91fa1037600c802f004e207c02580bb01ae0b4491980dd03c6079c0ef907d0ba103760158447005e02ec00c802b022205042d580d7073201ac05c834505ce037406d91b30ba2049c2a28dc712b2041c0f9831b004224a2083c1ab12b2257c8968179020b0e9c11b40dd88ee0b9a04ac0ab012a06ac07140d7842600bc05d80270056006423492d1050d02c62d5841d07560bea035c02f0176479c0354085878a039a035c0df00d60ae40fc806b81be035c04280dd00d6069c27d85630032009c015883723660d64017804b103e071c24381c1015637145d88eeb1d922822035c0bb01be069c27d855f0032009c01588372366035c04280b9005e094c0db91cd09c60c840e2802f004e00641ae804b04a1013e154806a8027004c08384b7009d01e610e81e480a30aa416e404f810e00cc009872f07ca02c4083804f04ba04342fe81a70b0209cc2c783390b56101402883f700f238c417181048163004c043816702d202c40d34169810e00cc00983e5020e013c0b3825d0e5e04c20b3c107002612da083c03300260f94043872f04a6041c0cc810f1b6205a41cd821d03ca4b242fe8a3d1af60054055900b02ce06ac11e913b0356047c1968a1a843b093413b41e59c9e46141d6917682d300cc00981070332021c1298169035f36c49648015062105a60438475021e07940d781690f8107960198013020e0664043810f067209e40f28e4f043a46120f2c2fd07ee2c9401e41078026021c08380330e5e0f940f281a704a6043c6d884e51f6614aa0f2c25304ba04c62fe855b03c9041e129810d0bfa069c08386990a5636c45d9410784a6043419c824f04ba16ac39781a70b1e01e471881ab021e0bd414e41058672044462a805111060fda058cdb1073501e669d810680a3393c1c690f4809f00cc12d80b70d221a3c346808700261cbc0878db105a639ac8cc83ad076646348c08051147a20bc90a881f1a0621e2009c013010e01e4397804f00660ce40878db11c0202c412d8e310356089c9478033076e06b40cc8104820f00cc86581992191004e0438079009e38c4019810705224d34700872f0552084c0878db10262) (q (ReplayFast.packedGroup 6 0xe42011c9590482143c08781ab180a056a010c50f04520084011402582a6028a011c95903e6052407540218452143c0e581f3054a1cec3c892b901d5007e4dc8284802f2c7c056400f8bda1802006c003034e066403d8078801306a45094003801a000c07d8009004209bc00b801f004a008c1db802708de00cc0078e2a804b00841379337024e064c1d780250056035a012c0fb004209bc12092b1183225ec0158021148e09bc4ac826d067a2e02011c017000603ec00483690b560084137802301720ebc0128029048200b41928c1924be291c4bd895904da08b419e8314805b090400f8017000603ec004802104de0b040168ba304ea04ec69f851d08fe497c5f3826c805b002401080170482007c00180fb004e0e8c1ee826c80530ebc07d80d70406497c22181b103e9009602583e28047007c010800904de0da400b85d1000603ec12980231e420094013807307ba035a013c02104de0ddc09d91171a7e497c1fb4025804209bc12983ef0356018c03982928047007c010800904de005c00180fb0046009c01283ef0356018c07f813b02660dda013c02104de46bc1018ba304ea090409d8d3f0bbe497c1fb802e804b009403f807d0daa090c4394025802e000c07d8009018e009427287fd088a497c06b4023841a0b0200fc021001209bc1b480170ba2128c025858f0b02161c040813700460a1c2fb90f9075e083400f40238096020409b80c50812007a00bc4a3001a0024010826f04a6012c1b2801700520e741a680c5052a008c01340298012094c25180030052082c28740298012094c1b2802104de06ac014802b80de38aa014c1ab001200841378ca5223100962878002802f094c1b28369004209bc3198919037a150c2ad933b022605da006c00301f600241b4802104de094c00b802d094600341b2839b004a04142ad80330a1e144c69f851d02d601b4206881a804b00ac025821504fd0036010826f09460a641b485d1107e34a4006808121f20cc413d813a801b00841378d29107e0da42e88017094600b401280fb0096160c2c782cf0276003407b8d3f04f6445c92f803507ed000e00480410052046c00183390012008402080290236000c6d8826f06d21744022858f23ce0edc87c40458042002402080290236000c13785fd027609ec04a4003804209bc1b485d1014e3cfc1b4802104de368c7b18217076e0ebc001858f00c60d2c0194041805200241b4802104de094c1b284a30416043c6d18045008232947b7402980520022023c22706ed00ee04689dc80530da4010826f035633cc7b1817f1b6238ac88b83b1074e00cc5d09118801f0eac88c400981e202c4004800f035a106402b80ff0052011c01d40578d221a3c0258ca301de0a641624047835a008402583c302720b14187804680534b6c007803300521a4417a841906ca06b41e280e08053002401482bd0582003c0109337096e011e0d680ef083100a600784a30012012c2c482130b36164c20c81cd07a60d0434787372102328c99b8821054203fc159835f07ba023a00fc02305810026251800f016206b420c868f0d22007c0148361041a0a547908213001203241464009801e02c40d6801f001203fc01dc2452245002600780b1035a1064348868f00520d841068f21003e00242518167194636c48d2803b008e2442014c00f016206b420c86910d1e00240c7819321860c2c651817108ea20fc1e0823f04d6015a00fc00f016206b420c86910d1e002400f840905a20f7c240820d032605c445f83c100ad007e01080b10792003c0d68419060e1a443478009052a0c2c236828306c2165c78f827b00ba18cc2a38e17090a017c5f382750052007c047c1d52241007e00781ad00123524323801f011e153c59b405d801e00841e181ad25b61ca202bc21101ad011e27388b7090900ee15b82dc806b08b401e83a3148d00be7f18f6d1dde31dc835402788120d52007c04b022215340178027001e20fc51b92ff052a497c4ac81a112bd003e01781bd004e017402580b10042044401a83cf078e128c019804718fa41ac6f3904920da00ec116833f1752003c92f814b04e63154761840317061b449418763117a08241b34047822200bc01380471b7a3efc116925f08ea085410b8002808f0084058811100ba00bc0138035079e00cc06a83c70a9a011c4ac81f7216242bc6fd843700c231aa023c17b0042012c01a83cf006603541e38dc1094616ac0de863d025a497c435801f173e38ec23a8273008e04f421b8c55048208546c480030806029413e87c8806b2dec1de8057025a00d202bc54d12b207dc1bc90b8806b320c7224027809600bc01381c1042a35b414b82c507960f7a017c0f100ae00bc6f1933b267e027c0cf402f804202c4078805701de10641e7802f0222153401a843502de049c0cb83af194e038201ac02f02221534693803481df1a3c348860702cd015e01780f10042048499b818d02de0d2421a9120805f012c088854d01de00bc0c684a306f900be2fa8111016203c407d816b02ce106401790751c8e04bc02b402f80420f1c01782fb20be15f41d783b70d9e000a0b3c68f199903be0b381691e5611d453d80ef075e4bfc10a840a82d34cd40c683491ec5059e088802f8a9a00bc03081a501d608a40a681ca81e3043c0e083430a1e3cac0c580cf0721) (ReplayFast.packedGroup 6 0xd64027800b085a1aec3bd87c505a9002e1b683ff004a0114115800a809f045404c802f1f3e0ffa026c005059a17e201fc24f264100a60038009005200fc00140298006013400280350382009c0af833b000e352c0b182ef0012080c166819b0562084c644802900a9013600180270d12093c072804c804f000c01a8005059a02dc01381d70c5a48e49c69233069e0fc2013c003049e1a14013804d0552087c0fe800d87a60032026c547006a001412785a5072612da013c0270006001c004803f8406352c08c4031800e001424281c0804f001c00281c1090a000c10982b1000a070416980071a9600240cd8027006200a635d8203022a0b5402686b524924814274816f117602846fc8fbd0256013a013c003000e00a43428035000a0704004819b0d760454026802700a200fc25b402785aa04542868203090e3b241ac89e91fee0c34013871f01c501367fb8228807f0f4c1b885e88053000c15482ad006a001400381c10012066c7ff8029210212dc00186bb01f61a141e98051090e04543f587a30ea60c5c114402981f61aec92782d5249213a40b78029117613ac6ca8a88800f000c01a80b7000a0704003867f05ea0a5401f816103ae4ac48f780ff055a095c08c403f800600d400281c1000e0a5402682f5051602dc16f82cd0012015c34c8353004a4ac415682af100a23bc01f82ff25a217dc1bf805325d5015e00281c1000e0a54146405380a60754056869d1a81014e71a82ba809b05740b2828c800f000c01a8005059a070405b83df000e2c9480a8226800f0014004819b000e00be1148657005e0e0c576402f8cae013458a4007800a00240cd802f000d013635d9062805f1aec026802f14ca0c64514404d92be265c33d80fc805f04041518b51044204a2003cafb14822bd44bc80db049500160048035049e0b9428a851f005e1dbc002809b020d00160018035049e0b940178009016e066c1018053035e0ddc27d8d29153606ac99b804d04720014003859d05850016101800500ae0c3402f8f3c80af015c02e895880af019402c4053806a093c172802f0ede147c28a8106805f000c127803505ca002405b800d00ae014c0d58261036a0e2412782e506b2046401780a1022d017e0b68101028d015e001824f05ca00d405b800d035e002413081b50712015c140804d06ee07e428f802110fa0c1411f80ff04d1015e043805707520ed46d440579b660eac7c8405389f60ddc113809d00a61292022c00b021a466c1d6918e801300d402b82cd0a82017c00483bf07e100262a0805f0012011492b856b26121a6434d8c910fea13f202fc035096e015e00180450a8200d405b824f03361394172852500be015c1778075066a4a341a8901c80af000c05b824f09ca0b9402f924f00ae19047fb806280cb040401c4063845203ac031806f020204d437a878b2571018e4af81470db607fa02fc54115aa179498480ab04c20d1c20f4057a49e015c526405d83560eec0c440578c7e1fbc34087910eb6015c24491fd003e00742f18a4080af0c5c075404f82b22562022c541006a093c0e083e906520b9428a851f01a20fc2020c0ab06720cda01ac035049e097412986910d1e070402083370156027419c81728083093c12e8253059a03fc1ed85f9174d00d6127825d04a606ac01a83d11c6644e41da913c806b000c127825d04a60704166868f0d061a340cd8675008206d40fc83d707aa00d422f83db01be101c0fe86bb06e2032c413843d06c50106127825d04a60b340e0804500ca0102022c24f04ba094c0e0819b07b2037c065824f04ba1a3492b86bb04a60f6422f80450c6e3ffc16a924f0a19011600182030356093c12e868300890106001824f04ba06ac341868d006a080c020804580a20462020c24f04ba1a3401a82030356010401e90aa8083093c12e86910d1e094c51e83330356030201ac37304020bca019c87d089900b60dc802d021100be00182ef00e900b600181ad04b606e4017802d065217641bb80ff0a1e44e46d783b11f0900be3a682270a1e1132016c003005a139417a8241035a06e42b8804b06ee00bc02b80350cfe0a5405e804f066200341ca803304b205ca019c06f006500d601681ad03720ddc02b802f05ea09040258041008a00d431a85810596003420485d880af06b42c382490019011600181b90426013c07f868511ad00d69c18dfd006901060d882f5009603fc10681e1059618c414e82571a2d00d60d6806f0ae200ca002c005163500ce6ce86dd039e384a017c2f5005a13940b98003005a0bd4317829d0c6e06e412d81b109ca052c08d81ad04ca025c12c91ef03d600bc1ab835a805f0ddc01785d9081239240378d9d1b5e1c0c6ed402f8a56003422b83b8805b06b41e880ff010a44e2015c03d064500a64ac86bb0cf24d8c175878d23aa06fa013c46504310096166819080470234087802301fe00940ce8bf9062e1d4c3ad878b24260f841b58a52804b000c1d783b703560f944ac802501da36544af814f05da09ec0c28975010e03640444023811a043c602802312b22f14116899a804b256415a80251335008e0878c0500510086001810f07ca090428780210046009c0d58c05005a00ac014c029011900b60e4806f1b4100ae10181d31e7900a60ce8a5e804f143c0878241035607046028f2902b6))) (q (ReplayFast.packedGroup 6 0x273c00e898e8033054400b800b004e266a004c0090032291c49c810f0035006600b800b0012054401780270206000400c81a30046264a00cc01702a2040c0068005021e3cd2004c02f000600640068005002e0004461845f001207dc00685ab01521f1a00cc00d0b56005c0fb80bb162a0f14091400f807603a400b400b800600342d58129001608a4003800f015206b400c81fb0601006600681290452003c05481ad000e005c1848234801f000c00b812903ee00342d5800b0452001c5c085590f761cf400781ad011607ec68d8234801f005c094800b001a16ac0fb85590f761cf40178001001e07dc15280fb19d20caa007c1290032005a005c129001a16ac114800b01524e1c00b400b801a16ac1148007002e06b416d820e800f007c11480070042005c10281010015001e0068005001e00940558013003e1d34189800708f610140f84025804a008400f8128804b009400b801f0452040c009810f003607c2012c231003f005c010801f004a00ac58d8b5101b62cda015c01f002e00842b888c9005e0e8409f8246804b018400fc00d000a003c009801f004a01bc015874d0626043c2878dae8057005c007801f004a00a6009806f001a001407381a501ea00ec1e280ab08f61012012c003001a0014009893f130e02ac3a68ad512f210541a9401f802e19040a5808d020600342d5810f003e0094009801b133d00960a5808d002e040c0108023004a266a013c06f0055003e01081ab001e28644a580130051003e0d5800d002e07cc00782030645003e00b81f3001e005c39c829f0c260e02007c013001a16ac39186bf044601bc007899e8007000c00640218086005e010800d002e06e45354021801a005c0d48021001a00142b885d10a12008400680050b66009c532857103560c0c6b98d7506262bbc02d40278042009c08f81cb12b20f143018cb4805f174400640278026005e534800d002e15340028108804317b45374017801a005c0d68a6b0b5618f4537801f8cee051200bc3a512b2003400180050b56153403780170e9a011c7284017949a043c2878c1f113d00560d6800c802706a40064011800a00360098959001a005c1298987003e012c041825d0776004405584e303d2005428780b51ed5007e4a5898704a62564025825d004200442f1823307e5005e0068013002e009c2f28997130e253401787d11fee1afc17880ab12f218142d9898d133a122400f402f802619dc4cf402792b2252c0108e0303e608944af4017802607c2006c027001a005c0248041117d009e00989591336006608a8754801b004c4ac800d133637d4091400d8026012c00b82e507760ddc1fb8d4d22620edc1d781ab03060bd40069185053a0e748f3834f17b602cc12f8263000236c41b7811c802f004c0928959002e040c0a7899a802f24fc009c0170026040411486410032050405640178026006452681cb0c7e300c00b40198032012c17280308033004c07d850f0096139422282e500de0eec1038e3680270064025802f002601bc1dd802901fe37ca009c019033600a40138d570306004a018c1ab005100be17281cb14ca06945268a5718c60c5a016c313021d00ae0ce80f4805301bc1dd814280330064015802915e200b458a806708224742016caf1009600ec172806f0776030c0598093030638da014c6410052050458a402980960b94014803880570064012825300960b9412e8039002200a60cd8027877601bc71b8077035622fc0874025829a0e5c59840198452099c085400b8c22033a003c3c50166086a001c25b000500160cc80028003000c0038005033206b40dc800106ee03fc8964007800600140cc81ad000e0ec42e04007800a06e40d68001000e16ac038806f07ed0006001800503321d340018019001600140d68199021e0084000803312b100660018025001600140d681b90332043c010800110fa113402c4001800600140cc81ad00160094271825b000e0cbc00083ed01fe00640dc806b17462a52012c00b038100660018005035a06e412d81990382043c0108073040621f422680188017000c00281ad0372002c694825b044e06cc0cc824f0262006499b802c803306ac015400b800600140cc81ad000e069c12d822709ce06e43b780dd0852057400180050332001c0d381ab0372093c00583510556087c12a802d054e48b401e895f2042426c16b90bc8017000c0038005035a096c0cc8bb323ce14ac1664007800600140dc81ad000e16ac0cc80df017e00dc1bb80188013016c0918150800f002c22580250012001a012c003000a352c22f81b9033216ac0cd820321560244186400b800600140d683d108de001c0048d4b033216ac00c8005035a0f4423780070372106c15f87fc8013000c00281b904b6089c19b849b0bee15e2003c003000a06b41e884e301be1df422f81b904b6066418f8021021e0fec0168959024a0164958895f249e0a3c1bd812312710016001800b00121aec01a80050a4a02dc1f48007063a493c305400b800600d40028525016e0fa4003831d001212dc1e187cb01fe49d416a4007806a001429283da800b00140e0800706a619e400484e703361aec018802f09163b247fb83ea800f000c0028007059a0704004819b004e1a6c0af82ef02c60cec08a8029007e0ac402687290c66151c07c8469001a) (q (ReplayFast.packedGroup 3 0x7dc00783fd1601002e0048b5e8007004400b80d3000200240018e33060604fc73b400980260006000800d0372001c4ce8009000200340dc800716390026018801702020024000800d000a1d34016801a8013039c000800d0372001c0798001001a06e4003899d0002005c014800d000a16ac00b81ab1a160552000c0170002183c0ab88c88003007c00e802f00320004004814b002e002c32080af0042080c0d580a11432411c06691b8804303ec674885c803f007401780010012005c32080af02b6286445f8afe803b1d5400b4019802e2c6c06189868007000c164400f8006089a004c00f0012005c0a88a470032) (ReplayFast.packedGroup 1 0x400a8007002e002c58e8003064e0ba459c40038012005c0058b1d000601a400680050212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36619 : (runProg 6 (evenMask 217) (s36619,get4 s36619 0) p36619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h54 h56 h63 h64 h68 h76 h77 h84 h87 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36619 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u76 76),Z7278,(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5257 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z6801 u68 68),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4274 u90 90) u106 106),Z7472,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,Z5536,Z1222,Z1222⟩,⟨(R Z2080 u120 120),Z6316,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z6885 u77 77),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z456,Z4666,(R Z7628 u44 44),Z456⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R Z5746 u63 63) u127 127),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6510 u24 24),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3446,Z7045,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4863 u76 76) u106 106),(R Z7808 u44 44),(R u7 Z716 7)⟩,⟨(R Z1764 u106 106),(R Z5960 u68 68),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2642,(R (R Z6715 u68 68) u77 77),Z2642,Z2642⟩,⟨Z3675,Z7146,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4026 u76 76),(R (R Z7309 u24 24) u77 77),(R u65 Z26 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R (R Z5312 u63 63) u127 127),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z1966,Z6160,Z1966,Z1966⟩,⟨(R u121 Z2952 121),(R Z6822 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z295,(R Z4383 u106 106),(R Z7513 u24 24),Z295⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5568 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6366,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3302 126),(R Z6906 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z7694 u24 24) u28 28),(R Z518 u27 27)⟩,⟨Z1640,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1640,Z1640⟩,⟨Z2495,(R Z6552 u28 28),Z2495,Z2495⟩,⟨Z3509,(R Z7067 u77 77),Z3509,Z3509⟩⟩,⟨⟨Z773,(R (R (R Z4903 u63 63) u76 76) u127 127),Z773,Z773⟩,⟨Z1818,(R (R Z5992 u28 28) u68 68),Z1818,Z1818⟩,⟨Z2661,(R (R Z6737 u24 24) u68 68),Z2661,Z2661⟩,⟨Z3753,(R Z7169 u44 44),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4084 u106 106),(R Z7375 u77 77),(R u1 Z42 1)⟩,⟨Z1076,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6204,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4467 u63 63) u127 127),Z7544,(R u71 Z327 71)⟩,⟨(R u91 Z1388 91),(R (R Z5637 u63 63) u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2295,(R Z6412 u28 28),Z2295,Z2295⟩,⟨Z3337,(R Z6935 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z618,(R (R Z4768 u76 76) u90 90),(R Z7730 u24 24),Z618⟩,⟨(R u1 Z1666 1),(R (R Z5822 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6604,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z7088,Z3593,Z3593⟩⟩,⟨⟨(R Z807 u76 76),(R Z4969 u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1847,Z6029,Z1847,Z1847⟩,⟨(R u56 Z2683 56),(R Z6757 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3806,Z7207,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4215 u106 106),(R Z7436 u24 24),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,(R (R Z5399 u90 90) u117 117),Z1116,Z1116⟩,⟨Z2041,(R Z6264 u77 77),Z2041,Z2041⟩,⟨Z3107,(R Z6868 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z7588 u28 28),(R u71 Z370 71)⟩,⟨Z1495,(R (R Z5686 u63 63) u127 127),Z1495,Z1495⟩,⟨(R u126 Z2384 126),Z6464,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z6976,Z3388,Z3388⟩⟩,⟨⟨Z691,(R (R Z4828 u76 76) u106 106),(R Z7757 u28 28),Z691⟩,⟨Z1726,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1726,Z1726⟩,⟨Z2599,Z6656,Z2599,Z2599⟩,⟨Z3633,(R Z7114 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z6076,Z1879,Z1879⟩,⟨(R Z2744 u54 54),(R Z6779 u68 68),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3863,(R Z7246 u24 24),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3994 u76 76),(R Z7289 u44 44),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5276 u63 63) u106 106) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1952,(R Z6131 u28 28),Z1952,Z1952⟩,⟨(R u57 Z2939 57),(R Z6806 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,(R Z4286 u90 90),Z7486,Z267⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5542 u106 106) u107 107),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u57 Z2086 57),Z6332,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3199 126),Z6889,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z462,(R (R Z4672 u63 63) u127 127),(R Z7636 u24 24),Z462⟩,⟨(R u91 Z1585 91),(R (R Z5755 u106 106) u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6518 u24 24) u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3456,Z7050,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4869 u76 76) u107 107),Z7815,(R u7 Z723 7)⟩,⟨Z1779,(R Z5964 u68 68),Z1779,Z1779⟩,⟨Z2646,(R (R Z6721 u28 28) u68 68),Z2646,Z2646⟩,⟨Z3696,Z7150,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4044 u76 76),(R Z7324 u77 77),(R u65 Z30 65)⟩,⟨Z1032,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1032,Z1032⟩,⟨Z1972,(R Z6172 u77 77),Z1972,Z1972⟩,⟨(R u121 Z2956 121),(R Z6827 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4414,(R Z7517 u24 24),(R u7 Z304 7)⟩,⟨(R u91 Z1369 91),(R Z5577 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2206,Z6376,Z2206,Z2206⟩,⟨Z3317,Z6915,Z3317,Z3317⟩⟩,⟨⟨Z547,(R Z4734 u76 76),(R Z7705 u24 24),Z547⟩,⟨Z1644,(R Z5794 u107 107),Z1644,Z1644⟩,⟨Z2500,(R Z6560 u28 28),Z2500,Z2500⟩,⟨Z3522,(R Z7071 u24 24),Z3522,Z3522⟩⟩,⟨⟨Z780,Z4930,Z780,Z780⟩,⟨Z1824,(R Z6004 u68 68),Z1824,Z1824⟩,⟨Z2665,(R Z6741 u68 68),Z2665,Z2665⟩,⟨Z3759,(R Z7183 u77 77),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4098,(R Z7401 u28 28),(R u65 Z66 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5377 u90 90) u106 106),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6216,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R (R Z6852 u44 44) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,Z4490,(R Z7557 u44 44),Z334⟩,⟨(R u91 Z1392 91),(R (R Z5646 u63 63) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2316 u46 46),Z6424,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3355,Z6940,Z3355,Z3355⟩⟩,⟨⟨Z625,(R Z4778 u76 76),(R Z7742 u28 28),Z625⟩,⟨(R u65 Z1692 65),(R Z5833 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6616 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,Z7093,Z3608,Z3608⟩⟩,⟨⟨Z811,Z4986,Z811,Z811⟩,⟨Z1855,Z6036,Z1855,Z1855⟩,⟨Z2695,(R Z6761 u68 68),Z2695,Z2695⟩,⟨Z3829,(R Z7217 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4236,(R Z7442 u24 24),(R u20 Z157 20)⟩,⟨Z1123,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1123,Z1123⟩,⟨(R u56 Z2049 56),(R (R Z6280 u44 44) u77 77),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3117,(R Z6872 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z392 1),(R Z4598 u107 107),(R Z7592 u28 28),(R u1 Z392 1)⟩,⟨(R Z1499 u77 77),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2401,(R Z6480 u44 44),Z2401,Z2401⟩,⟨Z3415,(R Z6987 u24 24),Z3415,Z3415⟩⟩,⟨⟨Z696,(R (R (R Z4837 u63 63) u76 76) u127 127),(R (R Z7763 u28 28) u44 44),Z696⟩,⟨Z1735,(R Z5890 u77 77),Z1735,Z1735⟩,⟨Z2608,(R Z6675 u44 44),Z2608,Z2608⟩,⟨Z3645,(R (R Z7124 u24 24) u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z6092,Z1894,Z1894⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6785 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3873,(R (R Z7253 u28 28) u44 44),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4000 u76 76),(R Z7295 u77 77),(R u1 Z18 1)⟩,⟨(R Z943 u27 27),Z5290,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1956,Z6138,Z1956,Z1956⟩,⟨(R u57 Z2943 57),(R Z6813 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z271,(R Z4308 u90 90),Z7494,Z271⟩,⟨(R u57 Z1244 57),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),Z6348,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3203 126),Z6893,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4690 u63 63) u127 127),(R Z7641 u24 24),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5767 u63 63) u106 106) u127 127),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2482,(R Z6528 u24 24),Z2482,Z2482⟩,⟨Z3471,(R Z7055 u77 77),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4882 u63 63) u76 76) u127 127),Z7825,(R u71 Z740 71)⟩,⟨Z1791,(R Z5974 u68 68),Z1791,Z1791⟩,⟨Z2651,(R Z6726 u68 68),Z2651,Z2651⟩,⟨Z3713,Z7156,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u90 90),(R Z7331 u77 77),(R u65 Z34 65)⟩,⟨Z1046,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1046,Z1046⟩,⟨Z1976,Z6180,Z1976,Z1976⟩,⟨(R u121 Z2960 121),(R (R Z6834 u24 24) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4420 u63 63) u127 127),(R Z7524 u28 28),(R u7 Z316 7)⟩,⟨(R u91 Z1375 91),(R (R Z5597 u63 63) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2212 u44 44),Z6394,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,(R (R Z6922 u28 28) u77 77),Z3321,Z3321⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4741 u76 76) u106 106),(R Z7710 u24 24),(R (R Z569 u28 28) u44 44)⟩,⟨Z1651,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1651,Z1651⟩,⟨Z2504,Z6572,Z2504,Z2504⟩,⟨Z3534,Z7076,Z3534,Z3534⟩⟩,⟨⟨Z788,(R Z4939 u90 90),Z788,Z788⟩,⟨Z1831,(R (R Z6015 u44 44) u68 68),Z1831,Z1831⟩,⟨(R u56 Z2672 56),(R Z6745 u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3775,Z7194,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4119 u63 63) u127 127),Z7409,(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5383 u90 90) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6232,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6859 u44 44) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4536,(R Z7567 u24 24),(R u7 Z339 7)⟩,⟨Z1447,(R (R Z5662 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2332,Z6440,Z2332,Z2332⟩,⟨Z3375,Z6957,Z3375,Z3375⟩⟩,⟨⟨Z657,(R (R Z4792 u76 76) u90 90),(R Z7746 u28 28),Z657⟩,⟨(R u65 Z1700 65),(R (R Z5842 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u54 54),Z6632,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3613,Z7100,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z825 1),Z5010,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1866 u68 68),Z6049,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6767 u68 68) u77 77),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3833,Z7224,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4251 u63 63) u127 127),(R Z7450 u28 28),Z163⟩,⟨Z1127,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1127,Z1127⟩,⟨Z2061,Z6294,Z2061,Z2061⟩,⟨Z3121,(R Z6877 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7596 u28 28),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2426 u63 63),(R (R Z6494 u24 24) u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3427,(R Z6994 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z702 u77 77),(R (R (R Z4848 u63 63) u76 76) u127 127),(R Z7767 u28 28),(R Z702 u77 77)⟩,⟨Z1751,(R Z5910 u24 24),Z1751,Z1751⟩,⟨Z2613,(R Z6694 u44 44),Z2613,Z2613⟩,⟨Z3653,(R Z7131 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z873,(R (R Z5198 u90 90) u106 106),Z873,Z873⟩,⟨Z1919,(R Z6106 u77 77),Z1919,Z1919⟩,⟨Z2838,(R Z6790 u68 68),Z2838,Z2838⟩,⟨Z3877,Z7265,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4012 u76 76) u106 106),(R Z7300 u77 77),(R u65 Z22 65)⟩,⟨(R u20 Z974 20),(R (R Z5302 u63 63) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1961,Z6148,Z1961,Z1961⟩,⟨(R u57 Z2947 57),(R Z6817 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,Z4371,Z7500,Z291⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5561,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2145,(R Z6359 u24 24),Z2145,Z2145⟩,⟨(R u126 Z3207 126),(R Z6897 u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z494,(R (R Z4706 u63 63) u127 127),(R (R Z7690 u24 24) u28 28),Z494⟩,⟨Z1634,(R Z5777 u106 106),Z1634,Z1634⟩,⟨Z2489,(R Z6538 u28 28),Z2489,Z2489⟩,⟨Z3501,(R Z7061 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R Z754 u77 77),(R Z4889 u76 76),(R Z7844 u44 44),(R Z754 u77 77)⟩,⟨Z1814,(R (R Z5986 u24 24) u68 68),Z1814,Z1814⟩,⟨Z2657,(R (R Z6732 u68 68) u77 77),Z2657,Z2657⟩,⟨Z3737,Z7164,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4068,(R (R Z7355 u28 28) u77 77),(R u1 Z38 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1986 7),(R Z6194 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4435 u107 107),(R Z7529 u28 28),(R u71 Z320 71)⟩,⟨(R u91 Z1379 91),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6408 u24 24),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3326,(R (R Z6928 u44 44) u77 77),Z3326,Z3326⟩⟩,⟨⟨Z605,(R Z4745 u76 76),(R (R Z7723 u24 24) u44 44),Z605⟩,⟨Z1656,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1656,Z1656⟩,⟨(R u57 Z2509 57),(R Z6588 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7080,Z3568,Z3568⟩⟩,⟨⟨Z800,(R Z4946 u90 90),Z800,Z800⟩,⟨(R Z1843 u44 44),(R Z6022 u68 68),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6749 u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3782,Z7199,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4200,Z7418,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R Z5393 u90 90) u117 117),Z1112,Z1112⟩,⟨(R u71 Z2022 71),(R Z6248 u77 77),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6864 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4562 u106 106),(R Z7583 u24 24),(R u71 Z363 71)⟩,⟨Z1464,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1464,Z1464⟩,⟨(R Z2346 u77 77),(R Z6450 u24 24),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3382,Z6962,Z3382,Z3382⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R Z7751 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,(R (R Z5852 u63 63) u127 127),Z1712,Z1712⟩,⟨(R Z2586 u54 54),(R Z6640 u44 44),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3618,Z7104,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z840 65),(R Z5016 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u68 68),(R Z6060 u24 24),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2732,(R (R Z6774 u68 68) u77 77),Z2732,Z2732⟩,⟨Z3859,(R Z7240 u24 24),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4260 u90 90),Z7461,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5524,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R Z6308 u24 24),Z2074,Z2074⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6881 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4646 u63 63) u127 127),Z7613,(R Z436 u77 77)⟩,⟨Z1555,(R (R Z5731 u63 63) u127 127),Z1555,Z1555⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6502 u24 24),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3439,Z7039,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4858 u63 63) u76 76) u127 127),(R Z7799 u44 44),(R u7 Z707 7)⟩,⟨(R Z1760 u106 106),(R Z5956 u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2625,Z6710,Z2625,Z2625⟩,⟨Z3665,(R Z7135 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z882,Z5229,Z882,Z882⟩,⟨(R Z1923 u117 117),Z6111,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z6795 u24 24) u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z3895 u76 76),Z7270,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3983 u76 76),(R Z7279 u44 44),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5266,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,Z6124,Z1937,Z1937⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R Z6802 u44 44) u68 68),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4276 u90 90) u106 106),(R Z7479 u44 44),Z247⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5538 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2081 u120 120),Z6320,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3195 126),Z6886,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z459,Z4668,Z7632,Z459⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5748 u117 117),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6512 u24 24),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3447,Z7046,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4864 u76 76) u106 106) u117 117),Z7809,(R u7 Z719 7)⟩,⟨Z1765,(R Z5961 u68 68),Z1765,Z1765⟩,⟨Z2643,(R Z6716 u68 68),Z2643,Z2643⟩,⟨Z3689,Z7147,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4030 u76 76),(R Z7315 u77 77),(R u65 Z27 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z5333 u90 90),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z1968,Z6162,Z1968,Z1968⟩,⟨(R u121 Z2953 121),(R Z6824 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,(R Z4384 u106 106),(R Z7514 u24 24),Z296⟩,⟨(R Z1312 u28 28),(R (R Z5571 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2200,Z6368,Z2200,Z2200⟩,⟨(R u126 Z3303 126),Z6909,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4730 u63 63) u127 127),(R (R Z7695 u24 24) u28 28),(R Z519 u27 27)⟩,⟨Z1641,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1641,Z1641⟩,⟨Z2497,(R (R Z6554 u28 28) u44 44),Z2497,Z2497⟩,⟨Z3512,Z7068,Z3512,Z3512⟩⟩,⟨⟨Z774,(R Z4921 u90 90),Z774,Z774⟩,⟨Z1819,(R Z5996 u68 68),Z1819,Z1819⟩,⟨Z2662,(R (R Z6738 u28 28) u68 68),Z2662,Z2662⟩,⟨Z3754,Z7170,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4086 u107 107),(R Z7381 u77 77),(R u1 Z43 1)⟩,⟨Z1082,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6206,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6845 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4474 u106 106),(R Z7548 u44 44),(R u71 Z329 71)⟩,⟨(R u91 Z1389 91),Z5638,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2308,Z6416,Z2308,Z2308⟩,⟨Z3351,(R Z6936 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z620,(R Z4771 u76 76),(R Z7736 u28 28),Z620⟩,⟨(R u1 Z1672 1),(R (R Z5827 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6610,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z7090,Z3594,Z3594⟩⟩,⟨⟨Z808,Z4977,Z808,Z808⟩,⟨Z1849,Z6030,Z1849,Z1849⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6758 u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3823,Z7210,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4216 u106 106),(R Z7437 u24 24),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R Z5401 u90 90),Z1118,Z1118⟩,⟨(R u56 Z2042 56),(R Z6268 u77 77),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3114,(R Z6869 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z7589 u28 28),(R Z386 u68 68)⟩,⟨(R Z1496 u77 77),(R (R Z5692 u63 63) u127 127),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u126 Z2388 126),Z6468,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,(R (R Z6982 u24 24) u28 28),Z3390,Z3390⟩⟩,⟨⟨Z692,(R Z4832 u76 76),(R (R Z7759 u28 28) u44 44),Z692⟩,⟨Z1727,(R (R Z5862 u63 63) u127 127),Z1727,Z1727⟩,⟨Z2602,(R Z6660 u44 44),Z2602,Z2602⟩,⟨Z3635,(R (R Z7118 u24 24) u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5041 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,Z6080,Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R Z6780 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3864,(R Z7249 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3995 u76 76),Z7290,(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5279 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1953,(R Z6132 u28 28),Z1953,Z1953⟩,⟨(R u57 Z2940 57),(R (R Z6807 u24 24) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R Z4288 u90 90),Z7489,Z268⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5545 u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),(R Z6334 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3200 126),(R Z6890 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4680 u117 117),(R Z7637 u24 24),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1591 91),(R (R Z5759 u106 106) u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6519 u24 24) u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3458,Z7051,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4870 u76 76) u107 107),Z7821,(R u7 Z725 7)⟩,⟨Z1787,(R (R Z5968 u68 68) u77 77),Z1787,Z1787⟩,⟨Z2647,(R Z6723 u68 68),Z2647,Z2647⟩,⟨Z3708,Z7153,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7325 u77 77),(R u65 Z31 65)⟩,⟨Z1038,(R Z5341 u90 90),Z1038,Z1038⟩,⟨Z1973,Z6174,Z1973,Z1973⟩,⟨(R u121 Z2957 121),(R (R (R Z6829 u24 24) u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4416,(R (R Z7518 u24 24) u44 44),(R u7 Z305 7)⟩,⟨(R u91 Z1370 91),(R (R Z5580 u63 63) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2207,Z6380,Z2207,Z2207⟩,⟨Z3318,(R Z6918 u77 77),Z3318,Z3318⟩⟩,⟨⟨Z548,(R (R Z4735 u76 76) u90 90),(R Z7707 u24 24),Z548⟩,⟨Z1646,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1646,Z1646⟩,⟨Z2501,(R Z6562 u28 28),Z2501,Z2501⟩,⟨Z3524,(R Z7072 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z782,Z4931,Z782,Z782⟩,⟨Z1825,(R Z6008 u68 68),Z1825,Z1825⟩,⟨Z2666,(R Z6742 u68 68),Z2666,Z2666⟩,⟨Z3760,Z7189,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,Z7404,(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5380 u90 90) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z6218 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z6856 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4496,Z7559,(R u7 Z335 7)⟩,⟨(R u91 Z1393 91),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2318 u46 46),Z6428,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3359,(R Z6942 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z652,(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z7743 u28 28),Z652⟩,⟨(R u65 Z1694 65),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),Z6620,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3609,Z7095,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4990 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1856,(R Z6040 u77 77),Z1856,Z1856⟩,⟨Z2700,(R Z6762 u68 68),Z2700,Z2700⟩,⟨Z3830,Z7219,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4240 u117 117),(R Z7445 u28 28),(R u20 Z158 20)⟩,⟨Z1124,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1124,Z1124⟩,⟨Z2052,(R Z6284 u77 77),Z2052,Z2052⟩,⟨Z3118,(R (R Z6874 u44 44) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z398 1),(R Z4600 u107 107),(R (R Z7593 u28 28) u44 44),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),(R (R Z5707 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,Z6484,Z2402,Z2402⟩,⟨Z3422,(R (R Z6988 u24 24) u44 44),Z3422,Z3422⟩⟩,⟨⟨(R Z699 u77 77),(R Z4838 u76 76),(R (R Z7764 u28 28) u44 44),(R Z699 u77 77)⟩,⟨Z1741,Z5894,Z1741,Z1741⟩,⟨Z2610,Z6680,Z2610,Z2610⟩,⟨Z3647,(R Z7126 u24 24),Z3647,Z3647⟩⟩,⟨⟨Z859,(R (R Z5056 u63 63) u127 127),Z859,Z859⟩,⟨Z1895,Z6100,Z1895,Z1895⟩,⟨Z2825,(R Z6786 u68 68),Z2825,Z2825⟩,⟨Z3874,(R Z7254 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u76 76),(R (R Z7296 u24 24) u77 77),(R u65 Z19 65)⟩,⟨(R u91 Z958 91),Z5292,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1957,Z6140,Z1957,Z1957⟩,⟨(R u57 Z2944 57),(R (R Z6814 u44 44) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z287,(R (R (R Z4310 u63 63) u90 90) u127 127),Z7495,Z287⟩,⟨(R u57 Z1245 57),(R Z5552 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z6352,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6894,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4691 u63 63) u127 127),(R Z7647 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5772 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z6530 u24 24),Z2485,Z2485⟩,⟨Z3472,(R Z7056 u77 77),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),(R Z4883 u76 76),(R Z7828 u44 44),(R u71 Z748 71)⟩,⟨Z1794,(R Z5976 u68 68),Z1794,Z1794⟩,⟨Z2652,(R (R Z6727 u44 44) u68 68),Z2652,Z2652⟩,⟨Z3715,Z7158,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,(R Z4059 u90 90),(R Z7338 u77 77),Z35⟩,⟨Z1047,(R Z5352 u90 90),Z1047,Z1047⟩,⟨Z1977,Z6184,Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R (R Z6835 u24 24) u44 44) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4422,(R Z7526 u28 28),(R u7 Z317 7)⟩,⟨(R u91 Z1376 91),Z5601,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2285,Z6400,Z2285,Z2285⟩,⟨Z3322,(R Z6924 u77 77),Z3322,Z3322⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4742 u76 76) u107 107),(R Z7713 u24 24),(R (R Z570 u28 28) u44 44)⟩,⟨Z1652,(R (R Z5803 u107 107) u117 117),Z1652,Z1652⟩,⟨Z2505,Z6576,Z2505,Z2505⟩,⟨Z3563,Z7077,Z3563,Z3563⟩⟩,⟨⟨Z794,(R (R Z4942 u90 90) u106 106),Z794,Z794⟩,⟨Z1834,(R (R Z6016 u44 44) u68 68),Z1834,Z1834⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6746 u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3776,Z7195,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4191 u90 90),(R Z7412 u24 24),(R u65 Z71 65)⟩,⟨Z1106,(R (R Z5384 u90 90) u107 107),Z1106,Z1106⟩,⟨(R u71 Z2018 71),(R Z6236 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6860 u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4549 u63 63) u127 127),(R Z7568 u28 28),(R u7 Z341 7)⟩,⟨Z1458,(R Z5665 u106 106),Z1458,Z1458⟩,⟨Z2342,Z6442,Z2342,Z2342⟩,⟨Z3376,Z6959,Z3376,Z3376⟩⟩,⟨⟨Z663,(R (R Z4793 u76 76) u90 90),(R Z7748 u28 28),Z663⟩,⟨(R u65 Z1701 65),(R Z5843 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u54 54),Z6636,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3615,Z7101,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5011 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1867 u68 68),Z6052,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z6769 u28 28) u68 68) u77 77),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3837,(R Z7227 u24 24),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4252 u63 63) u127 127),(R Z7451 u28 28),Z194⟩,⟨Z1128,Z5516,Z1128,Z1128⟩,⟨Z2067,Z6296,Z2067,Z2067⟩,⟨Z3123,(R (R Z6878 u44 44) u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z422 65),Z4632,Z7605,(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R Z5719 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2427 u63 63),(R (R Z6496 u24 24) u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3430,(R Z6995 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z703 u77 77),(R (R Z4849 u76 76) u106 106),(R Z7768 u28 28),(R Z703 u77 77)⟩,⟨Z1754,(R Z5911 u24 24),Z1754,Z1754⟩,⟨Z2619,(R Z6699 u44 44),Z2619,Z2619⟩,⟨Z3656,(R Z7132 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u20 Z875 20),(R Z5201 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1920 u117 117),(R Z6107 u77 77),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6791 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3878,Z7266,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4014 u76 76) u107 107),(R Z7301 u77 77),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),(R (R Z5306 u63 63) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1962,Z6152,Z1962,Z1962⟩,⟨(R u57 Z2948 57),(R (R Z6818 u24 24) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z292,Z4372,(R Z7501 u24 24),Z292⟩,⟨(R u121 Z1279 121),(R Z5562 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6360 u24 24),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3208 126),Z6898,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z500,(R (R Z4707 u63 63) u127 127),(R (R Z7691 u24 24) u28 28),Z500⟩,⟨Z1635,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1635,Z1635⟩,⟨Z2490,(R Z6542 u28 28),Z2490,Z2490⟩,⟨Z3503,(R Z7063 u77 77),Z3503,Z3503⟩⟩,⟨⟨Z758,(R (R (R Z4893 u63 63) u76 76) u127 127),Z7846,Z758⟩,⟨(R Z1815 u107 107),(R (R Z5988 u24 24) u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,(R Z6733 u68 68),Z2658,Z2658⟩,⟨Z3738,Z7165,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R (R Z7357 u28 28) u77 77),(R u1 Z39 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5364 u90 90) u107 107),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1987 7),(R Z6196 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6841 u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4436 u107 107),Z7534,(R u71 Z322 71)⟩,⟨(R u91 Z1381 91),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6409 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3328,(R Z6929 u77 77),Z3328,Z3328⟩⟩,⟨⟨Z606,(R Z4746 u76 76),(R Z7725 u24 24),Z606⟩,⟨Z1658,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1658,Z1658⟩,⟨(R u57 Z2512 57),Z6592,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7081,Z3569,Z3569⟩⟩,⟨⟨Z804,(R Z4947 u90 90),Z804,Z804⟩,⟨(R Z1844 u44 44),(R Z6023 u68 68),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2680,(R (R Z6753 u24 24) u68 68),Z2680,Z2680⟩,⟨Z3783,Z7200,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4203,(R Z7419 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,(R Z5395 u90 90),Z1113,Z1113⟩,⟨(R u71 Z2023 71),(R (R Z6252 u24 24) u77 77),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6865 u44 44) u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4570 u106 106),(R (R Z7584 u24 24) u44 44),(R u71 Z364 71)⟩,⟨(R Z1470 u30 30),(R Z5674 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u77 77),(R Z6452 u24 24),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3384,Z6964,Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4816 u76 76) u106 106),(R Z7752 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1714,(R Z5853 u117 117),Z1714,Z1714⟩,⟨Z2589,Z6644,Z2589,Z2589⟩,⟨Z3619,Z7105,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R Z5019 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z6064 u28 28),Z1871,Z1871⟩,⟨Z2735,(R (R (R Z6775 u44 44) u68 68) u77 77),Z2735,Z2735⟩,⟨Z3860,(R Z7243 u24 24),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4263 u90 90),Z7466,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5527,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),(R Z6310 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6882 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4647 u63 63) u127 127),(R Z7614 u44 44),Z440⟩,⟨Z1556,(R (R Z5737 u63 63) u127 127),Z1556,Z1556⟩,⟨(R Z2449 u107 107),(R Z6504 u24 24),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3441,Z7041,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4860 u76 76) u106 106),Z7801,(R u7 Z710 7)⟩,⟨Z1761,(R Z5957 u68 68),Z1761,Z1761⟩,⟨Z2630,Z6712,Z2630,Z2630⟩,⟨Z3666,Z7140,Z3666,Z3666⟩⟩,⟨⟨Z883,Z5233,Z883,Z883⟩,⟨Z1924,Z6112,Z1924,Z1924⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z6796 u28 28) u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3931,Z7273,Z3931,Z3931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3986 u76 76) u90 90),(R Z7283 u44 44),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R Z5267 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6127 u24 24),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6804 u68 68),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z262,(R (R Z4278 u90 90) u107 107),Z7481,Z262⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5540,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2082 u120 120),Z6324,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3197 126),Z6887,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z460,(R (R Z4670 u63 63) u127 127),(R (R Z7633 u24 24) u28 28),Z460⟩,⟨(R u91 Z1580 91),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2454,(R Z6514 u24 24),Z2454,Z2454⟩,⟨Z3449,Z7048,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4866 u76 76) u106 106),Z7810,(R u7 Z720 7)⟩,⟨Z1770,(R Z5962 u68 68),Z1770,Z1770⟩,⟨Z2644,(R Z6718 u68 68),Z2644,Z2644⟩,⟨Z3690,(R Z7148 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4034 u76 76) u117 117),(R Z7320 u77 77),(R u65 Z28 65)⟩,⟨Z1023,(R Z5335 u90 90),Z1023,Z1023⟩,⟨Z1969,Z6164,Z1969,Z1969⟩,⟨(R u121 Z2954 121),(R (R Z6825 u44 44) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z297,(R Z4388 u107 107),(R Z7515 u24 24),Z297⟩,⟨(R (R Z1314 u28 28) u30 30),Z5575,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2202,Z6372,Z2202,Z2202⟩,⟨(R u126 Z3306 126),Z6911,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4731 u63 63) u127 127),(R (R Z7696 u24 24) u28 28),(R u91 Z531 91)⟩,⟨Z1642,(R Z5789 u107 107),Z1642,Z1642⟩,⟨Z2498,(R (R Z6555 u28 28) u44 44),Z2498,Z2498⟩,⟨Z3519,Z7069,Z3519,Z3519⟩⟩,⟨⟨Z777,Z4924,Z777,Z777⟩,⟨Z1821,(R Z6000 u68 68),Z1821,Z1821⟩,⟨Z2663,(R Z6739 u68 68),Z2663,Z2663⟩,⟨Z3756,(R Z7175 u77 77),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4088 u107 107),(R Z7390 u77 77),(R u1 Z44 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5374 u90 90) u106 106),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1996 7),Z6208,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6846 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4478 u107 107),Z7550,(R u71 Z331 71)⟩,⟨(R u91 Z1390 91),(R (R Z5642 u63 63) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2310,Z6420,Z2310,Z2310⟩,⟨Z3352,Z6938,Z3352,Z3352⟩⟩,⟨⟨Z621,(R (R Z4774 u76 76) u106 106),(R Z7739 u28 28),Z621⟩,⟨(R u1 Z1675 1),(R Z5828 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),Z6612,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R Z7091 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4978 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1850,Z6031,Z1850,Z1850⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6759 u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3827,(R Z7211 u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4218 u107 107),(R Z7439 u24 24),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨(R u56 Z2044 56),(R Z6272 u77 77),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3115,(R (R Z6870 u44 44) u68 68),Z3115,Z3115⟩⟩,⟨⟨Z387,(R Z4590 u107 107),(R Z7590 u28 28),Z387⟩,⟨(R Z1497 u77 77),Z5696,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u126 Z2390 126),Z6472,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,(R Z6984 u24 24),Z3412,Z3412⟩⟩,⟨⟨Z693,(R Z4833 u76 76),(R Z7760 u28 28),Z693⟩,⟨Z1729,(R (R Z5868 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2605,Z6664,Z2605,Z2605⟩,⟨Z3642,(R Z7121 u24 24),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),Z5045,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,Z6084,Z1888,Z1888⟩,⟨(R u126 Z2816 126),(R (R Z6782 u24 24) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3866,(R Z7250 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3996 u76 76),(R Z7293 u77 77),(R u1 Z16 1)⟩,⟨Z917,(R (R (R Z5284 u63 63) u107 107) u127 127),Z917,Z917⟩,⟨Z1954,Z6134,Z1954,Z1954⟩,⟨(R u57 Z2941 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R Z4294 u90 90),(R Z7490 u24 24),Z269⟩,⟨Z1235,(R (R Z5547 u106 106) u117 117),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6340,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),(R Z6891 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4686,(R Z7638 u24 24),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6524 u24 24),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3469,(R Z7053 u77 77),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R Z7823 u44 44),(R u71 Z736 71)⟩,⟨Z1788,(R Z5970 u68 68),Z1788,Z1788⟩,⟨Z2648,(R Z6724 u68 68),Z2648,Z2648⟩,⟨Z3710,(R Z7154 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4054,(R Z7326 u77 77),(R u65 Z32 65)⟩,⟨Z1041,(R Z5346 u90 90),Z1041,Z1041⟩,⟨Z1974,Z6176,Z1974,Z1974⟩,⟨(R u121 Z2958 121),(R (R Z6830 u24 24) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4418 u63 63) u127 127),(R Z7520 u24 24),(R u7 Z306 7)⟩,⟨(R u91 Z1372 91),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2208,Z6384,Z2208,Z2208⟩,⟨Z3319,(R Z6919 u77 77),Z3319,Z3319⟩⟩,⟨⟨Z551,(R Z4737 u76 76),(R (R Z7708 u24 24) u44 44),Z551⟩,⟨Z1649,(R Z5796 u107 107),Z1649,Z1649⟩,⟨Z2502,(R Z6564 u28 28),Z2502,Z2502⟩,⟨Z3528,Z7074,Z3528,Z3528⟩⟩,⟨⟨Z783,Z4935,Z783,Z783⟩,⟨Z1828,(R Z6012 u68 68),Z1828,Z1828⟩,⟨(R u56 Z2667 56),(R Z6743 u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3762,(R Z7191 u24 24),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,Z7406,(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z6224,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R Z6857 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4498 u117 117),(R Z7562 u44 44),(R u7 Z336 7)⟩,⟨(R u91 Z1427 91),(R (R Z5652 u63 63) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2319 u46 46),Z6432,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3372,(R Z6948 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z653,(R (R (R Z4789 u76 76) u90 90) u106 106),(R (R Z7744 u28 28) u44 44),Z653⟩,⟨(R u65 Z1695 65),(R (R Z5837 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6624,Z2560,Z2560⟩,⟨Z3610,(R Z7096 u24 24),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5001 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1858,Z6044,Z1858,Z1858⟩,⟨Z2706,(R (R Z6764 u68 68) u77 77),Z2706,Z2706⟩,⟨Z3831,Z7222,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4245,(R Z7446 u28 28),(R u20 Z160 20)⟩,⟨Z1125,(R (R Z5413 u90 90) u117 117),Z1125,Z1125⟩,⟨Z2057,(R Z6288 u77 77),Z2057,Z2057⟩,⟨Z3119,(R Z6875 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z405 1),(R Z4614 u107 107),(R Z7594 u28 28),(R u1 Z405 1)⟩,⟨(R u126 Z1535 126),(R Z5711 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2412,Z6488,Z2412,Z2412⟩,⟨Z3424,(R Z6990 u24 24),Z3424,Z3424⟩⟩,⟨⟨(R Z700 u77 77),(R (R Z4839 u76 76) u106 106),(R (R Z7765 u28 28) u44 44),(R Z700 u77 77)⟩,⟨Z1744,Z5902,Z1744,Z1744⟩,⟨Z2611,Z6688,Z2611,Z2611⟩,⟨Z3649,(R Z7129 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z864,(R Z5194 u90 90),Z864,Z864⟩,⟨Z1897,Z6102,Z1897,Z1897⟩,⟨(R u56 Z2826 56),(R Z6788 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3875,(R Z7255 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4006 u76 76),(R (R Z7297 u28 28) u77 77),(R u65 Z20 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5297 u63 63) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1959,Z6142,Z1959,Z1959⟩,⟨(R u57 Z2945 57),(R Z6815 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R (R (R Z4311 u63 63) u90 90) u127 127),Z7496,Z288⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),Z6356,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6895,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4692 u63 63) u127 127),(R Z7650 u28 28),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z5773 u63 63) u106 106) u127 127),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2487,(R Z6532 u24 24),Z2487,Z2487⟩,⟨Z3475,(R (R Z7058 u28 28) u77 77),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z749 71),(R Z4884 u76 76),Z7830,(R u71 Z749 71)⟩,⟨Z1797,(R Z5980 u68 68),Z1797,Z1797⟩,⟨Z2655,(R Z6729 u68 68),Z2655,Z2655⟩,⟨Z3716,(R Z7159 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4060 u90 90),(R (R Z7348 u24 24) u77 77),(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5353 u90 90) u106 106),Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6188,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R (R Z6836 u24 24) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4431 u106 106),(R (R Z7527 u28 28) u44 44),(R u71 Z318 71)⟩,⟨(R u91 Z1377 91),Z5603,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6404,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3323,(R Z6925 u77 77),Z3323,Z3323⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4743 u76 76),(R (R Z7714 u24 24) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1654,(R Z5805 u107 107),Z1654,Z1654⟩,⟨Z2506,Z6580,Z2506,Z2506⟩,⟨Z3564,(R Z7078 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z798,(R Z4944 u90 90),Z798,Z798⟩,⟨Z1837,(R Z6020 u68 68),Z1837,Z1837⟩,⟨(R u56 Z2677 56),(R Z6747 u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3778,Z7197,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4192 u90 90),(R Z7413 u28 28),(R Z87 u68 68)⟩,⟨Z1108,(R (R Z5388 u90 90) u107 107),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z6240 u77 77),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z6861 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4551 u63 63) u127 127),(R (R Z7578 u24 24) u28 28),(R u7 Z343 7)⟩,⟨Z1459,(R Z5666 u106 106),Z1459,Z1459⟩,⟨(R Z2344 u77 77),Z6444,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3378,(R Z6960 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4794 u76 76) u90 90),(R Z7749 u28 28),(R Z673 u30 30)⟩,⟨(R u65 Z1703 65),(R (R Z5846 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2584,(R Z6638 u44 44),Z2584,Z2584⟩,⟨Z3616,Z7102,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),(R Z5013 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1868 u68 68),Z6056,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6771 u68 68) u77 77),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3854,(R Z7234 u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4258 u90 90),(R Z7452 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5521,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,Z6300,Z2069,Z2069⟩,⟨Z3124,(R (R Z6879 u44 44) u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z427 65),(R Z4636 u117 117),Z7607,(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,(R Z6498 u24 24),Z2429,Z2429⟩,⟨Z3433,(R Z6996 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z704,(R Z4853 u76 76),Z7773,Z704⟩,⟨Z1757,(R Z5915 u28 28),Z1757,Z1757⟩,⟨Z2620,(R Z6700 u44 44),Z2620,Z2620⟩,⟨Z3661,(R (R Z7133 u28 28) u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z877 20),(R Z5206 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1921 u117 117),(R Z6108 u77 77),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6793 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3879,Z7267,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4016 u76 76) u107 107),(R (R Z7303 u44 44) u77 77),(R u65 Z24 65)⟩,⟨(R u20 Z986 20),(R Z5308 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1963,(R Z6154 u44 44),Z1963,Z1963⟩,⟨(R u121 Z2949 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z293,Z4380,Z7507,Z293⟩,⟨(R u121 Z1280 121),Z5564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6362 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3209 126),Z6899,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4708 u63 63) u127 127),(R (R Z7692 u24 24) u28 28),(R Z514 u27 27)⟩,⟨Z1637,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1637,Z1637⟩,⟨Z2491,(R Z6544 u28 28),Z2491,Z2491⟩,⟨Z3505,(R (R Z7064 u44 44) u77 77),Z3505,Z3505⟩⟩,⟨⟨Z770,(R (R (R Z4897 u63 63) u76 76) u127 127),Z7852,Z770⟩,⟨(R Z1816 u107 107),(R (R Z5990 u28 28) u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2659,(R Z6734 u68 68),Z2659,Z2659⟩,⟨Z3739,Z7166,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,(R (R Z7360 u28 28) u77 77),(R u1 Z40 1)⟩,⟨(R Z1074 u117 117),(R Z5367 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),Z6200,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6842 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4464,(R Z7535 u44 44),(R u71 Z324 71)⟩,⟨(R u91 Z1384 91),(R (R Z5631 u63 63) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6410 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3333,Z6932,Z3333,Z3333⟩⟩,⟨⟨Z609,(R Z4749 u76 76),(R (R Z7728 u24 24) u44 44),Z609⟩,⟨Z1659,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6596,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R Z7084 u24 24),Z3570,Z3570⟩⟩,⟨⟨(R Z805 u76 76),(R Z4950 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1845,(R Z6024 u68 68),Z1845,Z1845⟩,⟨(R u20 Z2681 20),(R (R Z6754 u28 28) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3801,(R Z7204 u24 24),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4204,Z7420,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1114,Z1114⟩,⟨Z2024,(R (R Z6256 u28 28) u77 77),Z2024,Z2024⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6866 u68 68),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4582 u106 106),(R Z7585 u24 24),(R u71 Z368 71)⟩,⟨(R Z1472 u30 30),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2377 126),(R Z6456 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,Z6965,Z3385,Z3385⟩⟩,⟨⟨Z689,(R Z4819 u76 76),(R Z7753 u28 28),Z689⟩,⟨Z1723,Z5855,Z1723,Z1723⟩,⟨Z2596,Z6648,Z2596,Z2596⟩,⟨Z3620,(R Z7107 u24 24),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,Z6068,Z1873,Z1873⟩,⟨(R Z2740 u54 54),(R (R Z6777 u68 68) u77 77),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3861,(R (R Z7244 u24 24) u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4264 u90 90),Z7469,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5528 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,(R Z6311 u28 28),Z2078,Z2078⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6883 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z452,(R (R Z4648 u63 63) u127 127),(R Z7623 u44 44),Z452⟩,⟨(R Z1574 u27 27),(R Z5739 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6506 u24 24),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3443,(R Z7042 u24 24),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4861 u76 76) u106 106),Z7803,(R u7 Z713 7)⟩,⟨(R Z1762 u106 106),(R Z5958 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2632,(R Z6713 u68 68),Z2632,Z2632⟩,⟨Z3670,(R Z7141 u44 44),Z3670,Z3670⟩⟩,⟨⟨Z897,Z5240,Z897,Z897⟩,⟨Z1925,Z6114,Z1925,Z1925⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6798 u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z3974 u76 76),(R Z7274 u44 44),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3988 u76 76) u90 90),Z7285,(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5275 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1951,(R Z6130 u28 28),Z1951,Z1951⟩,⟨(R u57 Z2938 57),(R Z6805 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z265,(R (R Z4280 u90 90) u107 107),(R Z7483 u44 44),Z265⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5541 u63 63) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨(R u126 Z3198 126),Z6888,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z461,(R (R Z4671 u63 63) u127 127),(R Z7634 u24 24),Z461⟩,⟨Z1582,(R (R Z5752 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2463,(R Z6516 u24 24),Z2463,Z2463⟩,⟨Z3454,(R Z7049 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127),(R Z7813 u44 44),(R u7 Z722 7)⟩,⟨Z1773,(R Z5963 u68 68),Z1773,Z1773⟩,⟨Z2645,(R (R Z6720 u24 24) u68 68),Z2645,Z2645⟩,⟨Z3691,Z7149,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4042 u76 76),(R (R Z7322 u28 28) u77 77),(R u65 Z29 65)⟩,⟨Z1030,(R Z5338 u90 90),Z1030,Z1030⟩,⟨Z1971,Z6168,Z1971,Z1971⟩,⟨(R u121 Z2955 121),(R Z6826 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,(R Z4408 u117 117),(R Z7516 u24 24),Z298⟩,⟨(R u91 Z1368 91),(R (R Z5576 u63 63) u127 127),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2204,Z6374,Z2204,Z2204⟩,⟨(R (R Z3315 u120 120) u127 127),Z6912,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4732 u63 63) u127 127),(R Z7700 u24 24),(R (R Z541 u76 76) u107 107)⟩,⟨Z1643,(R (R Z5792 u107 107) u117 117),Z1643,Z1643⟩,⟨Z2499,(R Z6559 u28 28),Z2499,Z2499⟩,⟨Z3521,Z7070,Z3521,Z3521⟩⟩,⟨⟨Z779,(R Z4927 u106 106),Z779,Z779⟩,⟨Z1822,(R Z6002 u68 68),Z1822,Z1822⟩,⟨Z2664,(R Z6740 u68 68),Z2664,Z2664⟩,⟨Z3757,(R Z7181 u77 77),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R Z7400 u24 24),(R u1 Z45 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5376 u90 90) u106 106),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6212,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R (R Z6847 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4486,Z7555,(R (R u71 Z333 71) u87 87)⟩,⟨(R u91 Z1391 91),(R Z5643 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2313,Z6422,Z2313,Z2313⟩,⟨Z3353,Z6939,Z3353,Z3353⟩⟩,⟨⟨Z623,(R Z4777 u76 76),(R Z7741 u28 28),Z623⟩,⟨(R u65 Z1689 65),(R (R Z5831 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6614 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,Z7092,Z3606,Z3606⟩⟩,⟨⟨(R Z810 u76 76),(R Z4981 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1852,Z6032,Z1852,Z1852⟩,⟨Z2694,(R (R Z6760 u44 44) u68 68),Z2694,Z2694⟩,⟨Z3828,Z7213,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4228,(R (R Z7440 u24 24) u44 44),(R u20 Z155 20)⟩,⟨Z1121,(R Z5406 u90 90),Z1121,Z1121⟩,⟨(R u56 Z2047 56),(R Z6276 u77 77),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3116,(R Z6871 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z389 1),(R Z4594 u107 107),(R Z7591 u28 28),(R u1 Z389 1)⟩,⟨(R Z1498 u77 77),(R (R Z5701 u63 63) u127 127),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u126 Z2394 126),Z6476,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,(R Z6985 u24 24),Z3413,Z3413⟩⟩,⟨⟨Z695,(R (R Z4834 u76 76) u117 117),(R Z7761 u28 28),Z695⟩,⟨Z1734,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1734,Z1734⟩,⟨Z2607,Z6672,Z2607,Z2607⟩,⟨Z3644,(R Z7123 u24 24),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5050 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z6086 u44 44),Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R (R Z6783 u28 28) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3868,(R Z7252 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3998 u76 76),(R Z7294 u77 77),(R u1 Z17 1)⟩,⟨(R u20 Z918 20),Z5287,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1955,Z6136,Z1955,Z1955⟩,⟨(R u57 Z2942 57),(R Z6811 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z270,(R Z4306 u90 90),(R Z7491 u28 28),Z270⟩,⟨(R u57 Z1242 57),(R Z5549 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z6342,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3202 126),Z6892,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4688,(R (R Z7639 u24 24) u44 44),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1606,(R Z5766 u106 106),Z1606,Z1606⟩,⟨Z2481,(R Z6526 u24 24),Z2481,Z2481⟩,⟨Z3470,(R Z7054 u77 77),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4879 u76 76) u117 117),Z7824,(R u71 Z739 71)⟩,⟨Z1790,(R Z5972 u68 68),Z1790,Z1790⟩,⟨Z2649,(R Z6725 u68 68),Z2649,Z2649⟩,⟨Z3712,Z7155,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4056,(R Z7327 u77 77),(R u65 Z33 65)⟩,⟨Z1044,(R Z5347 u90 90),Z1044,Z1044⟩,⟨Z1975,Z6178,Z1975,Z1975⟩,⟨(R u121 Z2959 121),(R (R Z6832 u24 24) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4419 u63 63) u127 127),(R Z7523 u28 28),(R u7 Z314 7)⟩,⟨(R u91 Z1373 91),(R (R Z5586 u63 63) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2209,Z6392,Z2209,Z2209⟩,⟨Z3320,(R Z6920 u77 77),Z3320,Z3320⟩⟩,⟨⟨Z557,(R Z4738 u76 76),(R Z7709 u24 24),Z557⟩,⟨Z1650,(R (R Z5798 u107 107) u117 117),Z1650,Z1650⟩,⟨Z2503,(R Z6568 u28 28),Z2503,Z2503⟩,⟨Z3531,Z7075,Z3531,Z3531⟩⟩,⟨⟨Z787,(R (R Z4936 u63 63) u127 127),Z787,Z787⟩,⟨Z1830,(R (R Z6014 u44 44) u68 68),Z1830,Z1830⟩,⟨(R u20 Z2670 20),(R (R Z6744 u44 44) u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3763,(R Z7192 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4118 u63 63) u127 127),(R Z7407 u44 44),(R u65 Z69 65)⟩,⟨Z1103,(R (R Z5382 u90 90) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z6226,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z6858 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4518 u107 107),Z7566,(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5653 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2320 u46 46),(R Z6436 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3373,(R Z6949 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z654,(R (R Z4791 u76 76) u90 90),(R Z7745 u28 28),Z654⟩,⟨(R u65 Z1698 65),(R Z5839 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6628,Z2576,Z2576⟩,⟨Z3611,(R Z7097 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),Z5006,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1861,Z6048,Z1861,Z1861⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6765 u68 68) u77 77),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3832,(R Z7223 u44 44),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4248,(R Z7448 u28 28),(R u20 Z161 20)⟩,⟨Z1126,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1126,Z1126⟩,⟨Z2058,(R Z6292 u77 77),Z2058,Z2058⟩,⟨Z3120,(R Z6876 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7595 u28 28),(R u65 Z415 65)⟩,⟨(R u126 Z1536 126),(R Z5715 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2425 u63 63),Z6492,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3425,(R Z6993 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z701 u77 77),(R Z4843 u76 76),(R Z7766 u28 28),(R Z701 u77 77)⟩,⟨Z1750,Z5906,Z1750,Z1750⟩,⟨Z2612,(R Z6692 u44 44),Z2612,Z2612⟩,⟨Z3651,(R Z7130 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z868 20),(R Z5195 u90 90),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1899,Z6104,Z1899,Z1899⟩,⟨(R u56 Z2832 56),(R (R Z6789 u44 44) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3876,(R Z7261 u44 44),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4010 u76 76) u106 106),(R Z7299 u77 77),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),Z5301,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1960,Z6144,Z1960,Z1960⟩,⟨(R u57 Z2946 57),(R Z6816 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7497 u44 44),Z290⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5559,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6358 u24 24),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),Z6896,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,Z4704,(R (R Z7689 u24 24) u28 28),Z493⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5775 u106 106) u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2488,(R Z6536 u28 28),Z2488,Z2488⟩,⟨Z3500,(R Z7060 u77 77),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4888 u63 63) u76 76) u127 127),Z7835,(R u71 Z751 71)⟩,⟨(R Z1813 u107 107),(R Z5984 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2656,(R Z6731 u68 68),Z2656,Z2656⟩,⟨Z3733,(R Z7163 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R (R Z7354 u28 28) u77 77),(R u1 Z37 1)⟩,⟨Z1054,(R Z5357 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1984 7),(R Z6190 u24 24),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R (R Z6837 u24 24) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4432 u106 106),(R Z7528 u28 28),(R u71 Z319 71)⟩,⟨(R u91 Z1378 91),(R (R Z5607 u63 63) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6406 u24 24),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3325,(R Z6926 u77 77),Z3325,Z3325⟩⟩,⟨⟨Z602,(R Z4744 u76 76),(R Z7716 u24 24),Z602⟩,⟨Z1655,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1655,Z1655⟩,⟨Z2507,Z6584,Z2507,Z2507⟩,⟨Z3566,Z7079,Z3566,Z3566⟩⟩,⟨⟨Z799,(R Z4945 u90 90),Z799,Z799⟩,⟨(R Z1839 u44 44),(R Z6021 u68 68),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2678 56),(R (R Z6748 u68 68) u77 77),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3780,(R Z7198 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,Z4199,Z7416,Z88⟩,⟨Z1109,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1109,Z1109⟩,⟨(R u71 Z2021 71),(R Z6244 u77 77),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6863 u68 68),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4554 u106 106) u107 107),(R Z7581 u24 24),(R u71 Z362 71)⟩,⟨Z1461,(R (R Z5668 u106 106) u117 117),Z1461,Z1461⟩,⟨(R Z2345 u77 77),Z6448,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3380,(R Z6961 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4797 u76 76) u90 90),(R (R Z7750 u28 28) u44 44),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u54 54),(R Z6639 u44 44),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3617,(R Z7103 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z830 1),(R Z5015 u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1869 u68 68),(R Z6058 u24 24),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2731,(R (R Z6772 u68 68) u77 77),Z2731,Z2731⟩,⟨Z3858,(R (R Z7238 u24 24) u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4259 u90 90),Z7454,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5522 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,Z6304,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6880 u44 44) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4644,Z7609,(R u65 Z428 65)⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,⟨Z2431,(R Z6500 u24 24),Z2431,Z2431⟩,⟨Z3434,(R Z6999 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z705,(R Z4857 u76 76),Z7798,Z705⟩,⟨(R Z1759 u106 106),Z5918,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2623,Z6708,Z2623,Z2623⟩,⟨Z3663,(R Z7134 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z879 20),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1922 u117 117),Z6110,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6794 u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3881,(R Z7268 u44 44),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4022 u76 76),(R Z7307 u77 77),(R u65 Z25 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z1965,(R Z6155 u44 44),Z1965,Z1965⟩,⟨(R u121 Z2951 121),(R Z6821 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,(R Z4382 u106 106),(R (R Z7512 u24 24) u28 28),Z294⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5565 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),(R Z6364 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3210 126),Z6900,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z515,(R Z4716 u117 117),(R (R (R Z7693 u24 24) u28 28) u44 44),Z515⟩,⟨Z1638,(R (R Z5784 u106 106) u117 117),Z1638,Z1638⟩,⟨Z2493,(R Z6548 u28 28),Z2493,Z2493⟩,⟨Z3508,(R Z7066 u77 77),Z3508,Z3508⟩⟩,⟨⟨Z771,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z771,Z771⟩,⟨(R Z1817 u107 107),(R (R Z5991 u28 28) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2660,(R Z6735 u68 68),Z2660,Z2660⟩,⟨Z3741,(R Z7168 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4082 u106 106),(R Z7372 u77 77),(R u1 Z41 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5371 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1992 7),Z6202,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6843 u28 28) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4466 u63 63) u127 127),Z7541,(R u71 Z326 71)⟩,⟨(R u91 Z1387 91),Z5633,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6411 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3335,Z6934,Z3335,Z3335⟩⟩,⟨⟨Z615,(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R Z7729 u24 24) u44 44),Z615⟩,⟨(R u1 Z1663 1),Z5818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z6600,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3589,(R Z7085 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1846,(R Z6028 u68 68),Z1846,Z1846⟩,⟨(R u20 Z2682 20),(R Z6756 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3805,(R Z7205 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4206,(R (R Z7434 u24 24) u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R Z5397 u90 90),Z1115,Z1115⟩,⟨Z2030,(R Z6260 u77 77),Z2030,Z2030⟩,⟨Z3105,(R Z6867 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z369 71),(R Z4584 u106 106),(R Z7586 u24 24),(R u71 Z369 71)⟩,⟨Z1475,(R Z5683 u117 117),Z1475,Z1475⟩,⟨(R u126 Z2382 126),Z6460,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,(R Z6971 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z690,(R (R (R Z4825 u63 63) u76 76) u127 127),(R Z7754 u28 28),Z690⟩,⟨Z1724,(R (R Z5856 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2598,Z6652,Z2598,Z2598⟩,⟨Z3632,Z7113,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5035 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1876,Z6072,Z1876,Z1876⟩,⟨(R Z2741 u54 54),(R (R Z6778 u68 68) u77 77),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3862,(R Z7245 u24 24),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4266 u90 90),(R Z7470 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5531 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),(R Z6312 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6884,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z453,Z4656,Z7625,Z453⟩,⟨(R Z1577 u63 63),(R (R Z5742 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2451 u127 127),(R Z6508 u24 24),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3445,(R Z7043 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4862 u76 76) u106 106),Z7806,(R u7 Z714 7)⟩,⟨(R Z1763 u106 106),(R Z5959 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2640,(R Z6714 u68 68),Z2640,Z2640⟩,⟨Z3671,Z7145,Z3671,Z3671⟩⟩,⟨⟨Z909,Z5241,Z909,Z909⟩,⟨Z1928,Z6118,Z1928,Z1928⟩,⟨(R u56 Z2884 56),(R Z6799 u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R Z3976 u76 76),Z7276,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36619 ok36619)
