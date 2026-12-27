import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s26143 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864776895194464284) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 981890277923422272) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 138002266128458) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1148555359906676926) (lf 891803992664358950) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 42334217805837) (lf 1144008871808401452) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 8855392030659290234956) (lf 130304007577741) (lf 130304007577741)) (node (lf 48384216547396) (lf 882806691161735176) (lf 48384216547396) (lf 48384216547396)) (lf 3227975)) (node (node (lf 1220629) (lf 1080962874132201524) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9372026978707803340900) (lf 1482805) (lf 1482805)) (node (lf 15504007363) (lf 7305793435686459179020) (lf 15504007363) (lf 15504007363)) (lf 1144037459110920199)) (node (node (lf 87971467526284) (lf 981896874993221686) (lf 87971467526284) (lf 87971467526284)) (node (lf 4765294659) (lf 1130507970812559392) (lf 4765294659) (lf 4765294659)) (node (lf 132507192058031) (lf 972859989864153110) (lf 132507192058031) (lf 132507192058031)) (lf 1144019866924613656))) (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 8412697187890150195264) (lf 15503581351) (lf 15503581351)) (node (lf 13758980237) (lf 7305577260705321746440) (lf 13758980237) (lf 13758980237)) (node (lf 3195149) (lf 7305793455477668479024) (lf 3195149) (lf 3195149))) (node (node (lf 385035) (lf 139649520484396) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 981901274113589332) (lf 7449600047) (lf 7449600047)) (node (lf 53332287234073) (lf 7453376393276635529224) (lf 53332287234073) (lf 53332287234073)) (lf 3252619)) (node (node (lf 117110136283269) (lf 125356405981236) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 1130522262853320712) (lf 12953526453) (lf 12953526453)) (node (lf 61029942616103) (lf 738671709728833556) (lf 61029942616103) (lf 61029942616103)) (lf 1144000075715018776)) (node (node (lf 14966579351) (lf 1008926169741606966) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 1130534359360454692) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584153648) (lf 1071957877122252832) (lf 7584153648) (lf 7584153648)) (lf 14227767320))) (node (node (node (lf 4630683653) (lf 8855247897879028072492) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275464) (lf 1144019866924957760) (lf 101166882275464) (lf 101166882275464)) (node (lf 1827023) (lf 6493974564656153624584) (lf 1827023) (lf 1827023)) (node (lf 3277079) (lf 8191246185913173721150) (lf 3277079) (lf 3277079))) (node (node (lf 927837191354318982) (lf 98960878780468) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62126769446929) (lf 131956025983066) (lf 62126769446929) (lf 62126769446929)) (node (lf 123710025195727) (lf 7010429357724455305228) (lf 123710025195727) (lf 123710025195727)) (lf 139646432886795)) (node (node (lf 13745439023113) (lf 1144013269855191092) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211743) (lf 137998105378828) (lf 35738356211743) (lf 35738356211743)) (node (lf 62129454243913) (lf 909808495569223700) (lf 62129454243913) (lf 62129454243913)) (lf 918833285130780696)) (node (node (lf 123705863938193) (lf 7822284280641524072506) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276495052932) (lf 1130525563669954602) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056403) (lf 999887085186564128) (lf 2056403) (lf 2056403)) (lf 1035951066443415576))) (node (node (node (lf 1122439) (lf 864785691287486508) (lf 1122439) (lf 1122439)) (node (lf 102266125508770) (lf 868424) (lf 102266125508770) (lf 102266125508770)) (node (lf 123159128408208) (lf 7231871349203642138632) (lf 123159128408208) (lf 123159128408208)) (node (lf 3195179) (lf 999917871512141912) (lf 3195179) (lf 3195179))) (node (node (lf 1319057) (lf 7822284277342989189172) (lf 1319057) (lf 1319057)) (node (lf 12953460881) (lf 8412724223781565628506) (lf 12953460881) (lf 12953460881)) (node (lf 6510329888) (lf 738667311682322444) (lf 6510329888) (lf 6510329888)) (lf 125353386082376)) (node (node (lf 12550660243) (lf 981890277923356726) (lf 12550660243) (lf 12550660243)) (node (lf 1144019871287591070) (lf 1130494776001740822) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15906676909) (lf 855785094336987158) (lf 15906676909) (lf 15906676909)) (lf 123151745204248)) (node (node (lf 12013854883) (lf 8486484160886587736122) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 16845832296) (lf 40136939708425) (lf 40136939708425)) (node (lf 2089211) (lf 828755801064947750) (lf 2089211) (lf 2089211)) (lf 94568469331996)))) (node (node (node (node (lf 286727) (lf 8486367050803601473564) (lf 286727) (lf 286727)) (node (lf 15369281669) (lf 112163071557696) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300482) (lf 5460866824533992112136) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 3252619) (lf 7969786166841337839658) (lf 3252619) (lf 3252619))) (node (node (lf 81000834017453136196747268) (lf 116559775957036) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062946280693907596) (lf 126457528238156) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 101164197412872) (lf 119311307530437) (lf 119311307530437)) (lf 3195211)) (node (node (lf 46731190542357) (lf 8265060178308352278580) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557064724) (lf 1130484879457419272) (lf 3557064724) (lf 3557064724)) (node (lf 57731139018789) (lf 5903633724897170210836) (lf 57731139018789) (lf 57731139018789)) (lf 1080990361923141643)) (node (node (lf 6375612447) (lf 981901273039798326) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 137999447556128) (lf 13624713411) (lf 13624713411)) (node (lf 140203773452463) (lf 7305658338692754096160) (lf 140203773452463) (lf 140203773452463)) (lf 119852807815192))) (node (node (node (lf 1597587) (lf 8486511165991677591580) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 8412724209487914467392) (lf 11208532105) (lf 11208532105)) (node (lf 15906480269) (lf 666607518621007880) (lf 15906480269) (lf 15906480269)) (node (lf 3162383) (lf 891820490707484740) (lf 3162383) (lf 3162383))) (node (node (lf 647215) (lf 9371927868729675431980) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 8855464092651374805076) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 8781541966586139164680) (lf 1794139) (lf 1794139)) (lf 1105944)) (node (node (lf 954862087049461892) (lf 139650057355316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576115755) (lf 1130484879725854732) (lf 34638576115755) (lf 34638576115755)) (node (lf 65427854647335) (lf 7010555462912068419604) (lf 65427854647335) (lf 65427854647335)) (lf 94562832187416)) (node (node (lf 53328528777241) (lf 1080983764853276726) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926090784102505085681668) (lf 1130507971215212582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507124990128) (lf 855771897110446112) (lf 132507124990128) (lf 132507124990128)) (lf 1080980466318344216))) (node (node (node (lf 13221568645) (lf 918828887084285996) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 112157300195400) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 7305631303900850290696) (lf 16040714443) (lf 16040714443)) (node (lf 3211553) (lf 972881980096708670) (lf 3211553) (lf 3211553))) (node (node (lf 3288473613) (lf 1026919677798301748) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 15033253984) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 140202699612367) (lf 7969660049559096819724) (lf 140202699612367) (lf 140202699612367)) (lf 102261695397895)) (node (node (lf 48929945346057) (lf 954865381221548086) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251522628260181950494) (lf 1130493676355878932) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1621353597059760200) (lf 828750302432985110) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 1008905279020367896)) (node (node (lf 1008911880453079196) (lf 8412580091001303466042) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027628456416746422278) (lf 1130507971886301232) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1728691) (lf 7305676355290286866468) (lf 1728691) (lf 1728691)) (lf 125351439925272))) (node (node (node (lf 1122313) (lf 8265006130714777223212) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1035947767908483144) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429389968) (lf 747672311913824264) (lf 131956429389968) (lf 131956429389968)) (lf 3211569)) (node (node (lf 5570207763) (lf 8486367063997741006900) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 1026940568922259546) (lf 1466419) (lf 1466419)) (node (lf 123710025179297) (lf 7969759128750899150860) (lf 123710025179297) (lf 123710025179297)) (lf 13691314252)) (node (node (lf 119857371906194) (lf 105560230330422) (lf 119857371906194) (lf 119857371906194)) (node (lf 4362584112) (lf 1130507970141470742) (lf 4362584112) (lf 4362584112)) (node (lf 62129856929895) (lf 999900282413105174) (lf 62129856929895) (lf 62129856929895)) (lf 139646432886808)) (node (node (lf 1351717) (lf 1008908578226700346) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1130514569895690302) (lf 57730333745221) (lf 57730333745221)) (node (lf 2048236) (lf 882806693175001126) (lf 2048236) (lf 2048236)) (lf 7084360458003596869660)))) (node (node (node (node (lf 286739) (lf 1008892084880998428) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 8043735284817523802176) (lf 56628540203047) (lf 56628540203047)) (node (lf 119860593516738) (lf 828739306377019400) (lf 119860593516738) (lf 119860593516738)) (node (lf 3318163) (lf 101166479114282) (lf 3318163) (lf 3318163))) (node (node (lf 95118293049477) (lf 954857686116761644) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 9371972922318135263308) (lf 3288719399) (lf 3288719399)) (node (lf 118761551708308) (lf 7969849198544423469064) (lf 118761551708308) (lf 118761551708308)) (lf 3318163)) (node (node (lf 83417800140907063963435012) (lf 8265096207105371308084) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101167217918100) (lf 1130494775062216712) (lf 101167217918100) (lf 101167217918100)) (node (lf 130307497435301) (lf 675621314945531924) (lf 130307497435301) (lf 130307497435301)) (lf 85766739034136)) (node (node (lf 1319071) (lf 1144030862041055286) (lf 1319071) (lf 1319071)) (node (lf 14161600707) (lf 1130500274499485732) (lf 14161600707) (lf 14161600707)) (node (lf 1144046262788145326) (lf 7305703374689027883040) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7114129432))) (node (node (node (lf 872488965) (lf 810742495758942252) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 9371954901322555981888) (lf 12416589989) (lf 12416589989)) (node (lf 5302214727) (lf 7010438362724686807048) (lf 5302214727) (lf 5302214727)) (node (lf 3293455) (lf 108864000032838) (lf 3293455) (lf 3293455))) (node (node (lf 1433745) (lf 1035922479409578028) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 9371981933915436531796) (lf 12819226791) (lf 12819226791)) (node (lf 6107578442) (lf 999873891047030792) (lf 6107578442) (lf 6107578442)) (lf 11543085063)) (node (node (lf 10256524826167014998022) (lf 9371927873127721943092) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959832618) (lf 1130494775330652172) (lf 3959832618) (lf 3959832618)) (node (lf 1108016365720846534) (lf 891813891221798932) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 981879282806915096)) (node (node (lf 87045020344130017658339344) (lf 1035953265466703926) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182403) (lf 137999850209318) (lf 125908377182403) (lf 125908377182403)) (node (lf 811059) (lf 882793494874718240) (lf 811059) (lf 811059)) (lf 15301640216))) (node (node (node (lf 11074183301) (lf 1026915279751790636) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 1026937269984591944) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101190349) (lf 720650714149552136) (lf 15101190349) (lf 15101190349)) (node (lf 3227941) (lf 8191246189211708604484) (lf 3227941) (lf 3227941))) (node (node (lf 9731940489) (lf 7084387492795500675124) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 131956697071716) (lf 12953460911) (lf 12953460911)) (node (lf 1144037465621479582) (lf 6051207673089068548108) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 918839882200645643)) (node (node (lf 48930482233353) (lf 1026922976333217846) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200686117039) (lf 138001058529300) (lf 140200686117039) (lf 140200686117039)) (node (lf 60480320979018) (lf 720658410730946582) (lf 60480320979018) (lf 60480320979018)) (lf 1080962874132037656)) (node (node (lf 2617548835) (lf 12482838586) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 1130525564072607792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2089207) (lf 7305703376888051138596) (lf 2089207) (lf 2089207)) (lf 1080990361923141656))) (node (node (node (lf 9740205143286557491204) (lf 9371810775139363586092) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26391299309580) (lf 1080989262411497544) (lf 26391299309580) (lf 26391299309580)) (node (lf 14295916739) (lf 7305676339897124077576) (lf 14295916739) (lf 14295916739)) (lf 3244351)) (node (node (lf 1220755) (lf 918833285130944564) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 1080983764853407834) (lf 3959873587) (lf 3959873587)) (node (lf 1859683) (lf 7305703363693911605260) (lf 1859683) (lf 1859683)) (lf 1080976068271767563)) (node (node (lf 1286173) (lf 119852807815222) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 1130525562327777302) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826572574823) (lf 7969849206241004863510) (lf 69826572574823) (lf 69826572574823)) (lf 1144016568389681176)) (node (node (lf 55528357404677) (lf 1035930175990972474) (lf 55528357404677) (lf 55528357404677)) (node (lf 1663051) (lf 1130512371275055172) (lf 1663051) (lf 1663051)) (node (lf 69826908110942) (lf 999900283486847014) (lf 69826908110942) (lf 69826908110942)) (lf 8412526031313100505116)))) (node (node (node (node (lf 1106053) (lf 8486457122796149047324) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 126456722931776) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5167988748) (lf 6124985639985762959368) (lf 5167988748) (lf 5167988748)) (node (lf 3260681) (lf 891813893100847152) (lf 3260681) (lf 3260681))) (node (node (lf 918828891648401540) (lf 125355869110316) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 7305793433487435923464) (lf 1777753) (lf 1777753)) (lf 3342697)) (node (node (lf 117110136283283) (lf 8855392017465150701620) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1130507969201946632) (lf 34638307581975) (lf 34638307581975)) (node (lf 1062975421309026468) (lf 7969714097152671875092) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 1026906483658555416)) (node (node (lf 1302679) (lf 15435874358) (lf 1302679) (lf 1302679)) (node (lf 8338874188302428700867) (lf 1130512369127571492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856913457) (lf 882806692772347936) (lf 62129856913457) (lf 62129856913457)) (lf 981896874993221656))) (node (node (node (lf 1409392645) (lf 8043591158634331406380) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 1035933474525855808) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449731143) (lf 8191029983444245594120) (lf 7449731143) (lf 7449731143)) (node (lf 3227925) (lf 7969876249829001691198) (lf 3227925) (lf 3227925))) (node (node (lf 1695879) (lf 1144008871808679980) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 123159932829786) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911)) (lf 98965106786356)) (node (node (lf 86871553228934) (lf 8855464075059188760628) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 1130507969470382092) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 882786897804951572) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1080958476085461016)) (node (node (lf 106113677910173) (lf 1144040757645852726) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182341) (lf 1130507971483648042) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023651) (lf 891800694129475616) (lf 2023651) (lf 2023651)) (lf 17046683672))) (node (node (node (lf 73735) (lf 7084387488397454164012) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 14630469704) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101173905) (lf 828752500516749320) (lf 15101173905) (lf 15101173905)) (node (lf 3260711) (lf 8191327255104513048646) (lf 3260711) (lf 3260711))) (node (node (lf 10805715081) (lf 8855274923874838855732) (lf 10805715081) (lf 10805715081)) (node (lf 16174686381) (lf 139653412798566) (lf 16174686381) (lf 16174686381)) (node (lf 1843297) (lf 720652913172807692) (lf 1843297) (lf 1843297)) (lf 1144019866924613643)) (node (node (lf 14698143901) (lf 105557948629046) (lf 14698143901) (lf 14698143901)) (node (lf 864796144299262110) (lf 1130525562193559572) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16175177957) (lf 7305658333195195957270) (lf 16175177957) (lf 16175177957)) (lf 4832280600)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (node (lf 126457663250566) (lf 138001864130628) (lf 126457663250566) (lf 126457663250566)) (node (lf 2015448) (lf 891813892295540772) (lf 2015448) (lf 2015448)) (lf 6641602571436743295004))) (node (node (node (lf 352267) (lf 1008900880974020652) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1144046255204073544) (lf 95119232770189) (lf 95119232770189)) (node (lf 981901281160872082) (lf 7305703361494888349704) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227973)) (node (node (lf 12013723795) (lf 1008905279020531764) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 8855473108646722584676) (lf 12148170899) (lf 12148170899)) (node (lf 7181492323) (lf 891813890684928012) (lf 7181492323) (lf 7181492323)) (lf 15301927012)) (node (node (lf 10805813397) (lf 131948912115766) (lf 10805813397) (lf 10805813397)) (node (lf 106115624272032) (lf 1130494776672829472) (lf 106115624272032) (lf 106115624272032)) (node (lf 69826438291503) (lf 8191246163922941165590) (lf 69826438291503) (lf 69826438291503)) (lf 1026926274868150296)) (node (node (lf 12148056227) (lf 1144016568390074426) (lf 12148056227) (lf 12148056227)) (node (lf 58829979639883) (lf 1130525565549002822) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773386943) (lf 7305766428382346068006) (lf 140203773386943) (lf 140203773386943)) (lf 85766739247132))))) (node (node (node (node (node (lf 155653) (lf 7822284264148849655836) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 1008911876090298432) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 1130534361910591562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9408965512754617893054) (lf 972868785957175334) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 80999653353768227677749252) (lf 112161729380396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 119860458373196) (lf 130303739076749) (lf 130303739076749)) (node (lf 48384216547348) (lf 891813890416492552) (lf 48384216547348) (lf 48384216547348)) (lf 3260743)) (node (node (lf 29138736029715) (lf 1144013269854912564) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557179428) (lf 1080990361923174502) (lf 3557179428) (lf 3557179428)) (node (lf 15504007331) (lf 882782499758440460) (lf 15504007331) (lf 15504007331)) (lf 125351439925259)) (node (node (lf 1302559) (lf 1008918473160097846) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1130512368859136032) (lf 5033730115) (lf 5033730115)) (node (lf 140203907735759) (lf 7305649331493499338784) (lf 140203907735759) (lf 140203907735759)) (lf 112155286896664))) (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 981890278997311552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 7453151213295266594824) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244301) (lf 972874283515314224) (lf 3244301) (lf 3244301))) (node (node (lf 647179) (lf 8486484153190006341676) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 8855419056655101018196) (lf 11879702699) (lf 11879702699)) (node (lf 12691792317210304249880) (lf 7969885227341442498568) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3187075)) (node (node (lf 810733704834072708) (lf 126455917625396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515701) (lf 1130525561388253192) (lf 1515701) (lf 1515701)) (node (lf 57731273252903) (lf 828753600833699860) (lf 57731273252903) (lf 57731273252903)) (lf 810742494416699416)) (node (node (lf 14966841503) (lf 1026940568519524406) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 1130496976098770982) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175194349) (lf 7231979448788838760480) (lf 16175194349) (lf 16175194349)) (lf 1026937269984591896))) (node (node (node (lf 9463472261) (lf 837764092583657516) (lf 9463472261) (lf 9463472261)) (node (lf 101166882259080) (lf 9372026958916594040896) (lf 101166882259080) (lf 101166882259080)) (node (lf 1958095) (lf 828750301493461000) (lf 1958095) (lf 1958095)) (node (lf 3293463) (lf 891817186803892286) (lf 3293463) (lf 3293463))) (node (node (lf 1187857) (lf 954862082686631988) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 139652607492186) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140202833862875) (lf 7231790286609372577804) (lf 140202833862875) (lf 140202833862875)) (lf 864793387331960843)) (node (node (lf 48929945346069) (lf 9372026952319524274228) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956087) (lf 1130534357749841932) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129454227529) (lf 972858890352525332) (lf 62129454227529) (lf 62129454227529)) (lf 954862082686615576)) (node (node (lf 123708011454621) (lf 105565599039546) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276964839556) (lf 138000118644778) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2056371) (lf 1071944679627227168) (lf 2056371) (lf 2056371)) (lf 123152416636952))) (node (node (node (lf 1237127) (lf 7527136367765052981292) (lf 1237127) (lf 1237127)) (node (lf 102266259726498) (lf 16107044936) (lf 102266259726498) (lf 102266259726498)) (node (lf 131955221430416) (lf 7305658325498614562824) (lf 131955221430416) (lf 131955221430416)) (lf 3244331)) (node (node (lf 1450129) (lf 105565196386356) (lf 1450129) (lf 1450129)) (node (lf 16174817457) (lf 8486511200076538052698) (lf 16174817457) (lf 16174817457)) (node (lf 53332622901280) (lf 828753600296828940) (lf 53332622901280) (lf 53332622901280)) (lf 126452897726536)) (node (node (lf 14698373279) (lf 1008911876090232886) (lf 14698373279) (lf 14698373279)) (node (lf 1144019321196232862) (lf 1130496975025029142) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15906480301) (lf 882806692101259286) (lf 15906480301) (lf 15906480301)) (lf 126450682740760)) (node (node (lf 15235080355) (lf 981886980462428218) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 138004682702958) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056411) (lf 828759099599880230) (lf 2056411) (lf 2056411)) (lf 8264916049926136627228)))) (node (node (node (node (lf 155659) (lf 864776897476165660) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 8043699256020504772672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113263389532354) (lf 6051162634893771505672) (lf 113263389532354) (lf 113263389532354)) (node (lf 3260675) (lf 792726999885283370) (lf 3260675) (lf 3260675))) (node (node (lf 95118293082253) (lf 8043735273822407524396) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 139651667968076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530389) (lf 1071957875511640072) (lf 119311307530389) (lf 119311307530389)) (lf 3244363)) (node (node (lf 29138736029701) (lf 8412634130898297126964) (lf 29138736029701) (lf 29138736029701)) (node (lf 99517816152213) (lf 1130485978969063432) (lf 99517816152213) (lf 99517816152213)) (node (lf 57181383442500) (lf 6493929535256949604372) (lf 57181383442500) (lf 57181383442500)) (lf 774704900767711256)) (node (node (lf 4228112407) (lf 1026937269984591926) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1130534359092019232) (lf 14161584323) (lf 14161584323)) (node (lf 1144046262788341966) (lf 7305676353091263610912) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 123151745351704))) (node (node (node (lf 1597603) (lf 1008892085552283676) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 8486511185782886891584) (lf 12416589991) (lf 12416589991)) (node (lf 130305886822541) (lf 5903633718300100444168) (lf 130305886822541) (lf 130305886822541)) (node (lf 3211535) (lf 107764488405060) (lf 3211535) (lf 3211535))) (node (node (lf 81605370723245044590002182) (lf 8412724198492798189612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 9371972926716181774420) (lf 11745452199) (lf 11745452199)) (node (lf 52232909905995) (lf 8191327221019652587528) (lf 52232909905995) (lf 52232909905995)) (lf 94562832187399)) (node (node (lf 954862087519248516) (lf 8265123228703135580212) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34088820293674) (lf 1130485979237498892) (lf 34088820293674) (lf 34088820293674)) (node (lf 131407143526567) (lf 792714905257377812) (lf 131407143526567) (lf 131407143526567)) (lf 918828887084204056)) (node (node (lf 53330676293661) (lf 1144034160575987766) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 1130512369261789222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 974931) (lf 8781505950983259668512) (lf 974931) (lf 974931)) (lf 1144030862041055256))) (node (node (node (lf 10000375941) (lf 954857684640120876) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 1080976068271767624) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972615) (lf 7453205256490795139080) (lf 14966972615) (lf 14966972615)) (node (lf 3244321) (lf 999903577860980798) (lf 3244321) (lf 3244321))) (node (node (lf 2214731785) (lf 98963160481844) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 131956428636256) (lf 11879702701) (lf 11879702701)) (node (lf 140202699612319) (lf 8191020978444014092300) (lf 140202699612319) (lf 140202699612319)) (lf 102263641948218)) (node (node (lf 18143619751945) (lf 12482723894) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405487) (lf 1130494775867523092) (lf 106115691405487) (lf 106115691405487)) (node (lf 1621357445551784008) (lf 7010483406417541988374) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 1026919677798285336)) (node (node (lf 1008911880453079184) (lf 8486367067296275890234) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 1130511270421233712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126035161941164210) (lf 7969759141945038684196) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1080989262411497496))) (node (node (node (lf 9739988966106397196292) (lf 8412580083304722071596) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 1026943867054456904) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 8781397851398063046664) (lf 1728595) (lf 1728595)) (lf 3244337)) (node (node (lf 3422740499) (lf 864790091615698996) (lf 3422740499) (lf 3422740499)) (node (lf 3691421747) (lf 1035947768177016922) (lf 3691421747) (lf 3691421747)) (node (lf 15101321377) (lf 765688909446594572) (lf 15101321377) (lf 15101321377)) (lf 1026932874287022156)) (node (node (lf 119859250970780) (lf 1080969471201902646) (lf 119859250970780) (lf 119859250970780)) (node (lf 4362584096) (lf 1130511268676403222) (lf 4362584096) (lf 4362584096)) (node (lf 69826572574827) (lf 101165136936982) (lf 69826572574827) (lf 69826572574827)) (lf 864793387331960856)) (node (node (lf 29140078338083) (lf 9371954898024021098554) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166948361) (lf 1130525565012131902) (lf 48933166948361) (lf 48933166948361)) (node (lf 2089087) (lf 891813892429758502) (lf 2089087) (lf 2089087)) (lf 7527082315773431414812)))) (node (node (node (node (lf 548883) (lf 7822338307344378200092) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 119859653066816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 7305541231908302716936) (lf 1679437) (lf 1679437)) (node (lf 3178761) (lf 1071957877793341482) (lf 3178761) (lf 3178761))) (node (node (lf 112711552966797) (lf 9371900847131911159852) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 119860995244116) (lf 4228259887) (lf 4228259887)) (node (lf 972894631594852500) (lf 8191210127429340741640) (lf 972894631594852500) (lf 972894631594852500)) (lf 3342687)) (node (node (lf 83418980732527781374738436) (lf 8412670159695316156468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99517749035156) (lf 1130496974085505032) (lf 99517749035156) (lf 99517749035156)) (node (lf 129757741859012) (lf 6493974571253223391252) (lf 129757741859012) (lf 129757741859012)) (lf 918820090991050776)) (node (node (lf 10805829783) (lf 14630469686) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 138001058660388) (lf 15235342531) (lf 15235342531)) (node (lf 9372026984762097385646) (lf 7969786161343779700768) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 131948912115736))) (node (node (node (lf 1409359877) (lf 7527082324569524437036) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 1026926275271098432) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 7231799291609604079624) (lf 6375989323) (lf 6375989323)) (node (lf 3326223) (lf 1071965575314260038) (lf 3326223) (lf 3326223))) (node (node (lf 1695889) (lf 8855473077860397006892) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 1080980466318524500) (lf 16040452263) (lf 16040452263)) (node (lf 14967070931) (lf 5534689831825006821388) (lf 14967070931) (lf 14967070931)) (lf 981879285827190828)) (node (node (lf 10256632915856673923078) (lf 8412724202890844700724) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325107) (lf 1130496974353940492) (lf 12819325107) (lf 12819325107)) (node (lf 1108016365720846502) (lf 101165002719252) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1008900880973791256)) (node (node (lf 87046200935750735069642768) (lf 1080989262411497526) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377247941) (lf 1130534359494672422) (lf 125908377247941) (lf 125908377247941)) (node (lf 679987) (lf 7453376406470775062560) (lf 679987) (lf 679987)) (lf 15435874328))) (node (node (node (lf 13221666949) (lf 1035922479140749356) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 116555346772040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174932173) (lf 8781370829800298774536) (lf 16174932173) (lf 16174932173)) (node (lf 3162407) (lf 891820485338775620) (lf 3162407) (lf 3162407))) (node (node (lf 10805715085) (lf 837768491569725492) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 139653278580836) (lf 16174686383) (lf 16174686383)) (node (lf 9371954918371161129118) (lf 6272568601973985820684) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 981890280943468608)) (node (node (lf 396334361072533512) (lf 1035930175722176566) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 140200686117023) (lf 1130507970007253012) (lf 140200686117023) (lf 140200686117023)) (node (lf 60480320978986) (lf 6272631657866327261206) (lf 60480320978986) (lf 60480320978986)) (lf 1144013269854748696)) (node (node (lf 2885984291) (lf 1008908577555415098) (lf 2885984291) (lf 2885984291)) (node (lf 113263053914246) (lf 138000521297968) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023655) (lf 7969786163542802956324) (lf 2023655) (lf 2023655)) (lf 1144040757645852696))) (node (node (node (lf 9740205143287027277830) (lf 918828887084433452) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 24741830492172) (lf 126450951569480) (lf 24741830492172) (lf 24741830492172)) (node (lf 14295916691) (lf 765686710423339016) (lf 14295916691) (lf 14295916691)) (lf 3309887)) (node (node (lf 12013707411) (lf 954862082686779444) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 1144034160576118874) (lf 3959840787) (lf 3959840787)) (node (lf 6913040483) (lf 7969786150348663422988) (lf 6913040483) (lf 6913040483)) (lf 1144026463994478603)) (node (node (lf 18143888187405) (lf 123151745351734) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 137998776467478) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438324327) (lf 8191237156723686408214) (lf 69826438324327) (lf 69826438324327)) (lf 954868679756480536)) (node (node (lf 10773132750418740527108) (lf 8855473085556978401338) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829174317131) (lf 1130525565414785092) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826908110910) (lf 101166210678822) (lf 69826908110910) (lf 69826908110910)) (lf 8486313007608072929308)))) (node (node (node (node (lf 1204357) (lf 954848890023739420) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 12885770304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336164282380) (lf 6493920521460625080328) (lf 42336164282380) (lf 42336164282380)) (node (lf 3293449) (lf 101166881767472) (lf 3293449) (lf 3293449))) (node (node (lf 253969) (lf 126455380754476) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 14227947604) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 7969876220142187741192) (lf 53332287332425) (lf 53332287332425)) (lf 3285391)) (node (node (lf 99516339626117) (lf 9371900851529957670964) (lf 99516339626117) (lf 99516339626117)) (node (lf 531458844581576742) (lf 1130511267736879112) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 129757741613220) (lf 720657311219318804) (lf 129757741613220) (lf 129757741613220)) (lf 1035913683047514136)) (node (node (lf 1564831) (lf 868406) (lf 1564831) (lf 1564831)) (node (lf 1613893) (lf 1130514568150859812) (lf 1613893) (lf 1613893)) (node (lf 7584202856) (lf 891813892027105312) (lf 7584202856) (lf 7584202856)) (lf 1008918473160097816))) (node (node (node (lf 2483134469) (lf 8412526040109193527340) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 8855473088855513284672) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449862223) (lf 675614717875765256) (lf 7449862223) (lf 7449862223)) (node (lf 3162391) (lf 8191237178713918963774) (lf 3162391) (lf 3162391))) (node (node (lf 1433759) (lf 9372026947921477763116) (lf 1433759) (lf 1433759)) (node (lf 35737416605713) (lf 125358956118106) (lf 35737416605713) (lf 35737416605713)) (node (lf 69825498701915) (lf 6272559594774731063308) (lf 69825498701915) (lf 69825498701915)) (lf 954862086109429812)) (node (node (lf 10134634630) (lf 9371972909123995729972) (lf 10134634630) (lf 10134634630)) (node (lf 35738356244535) (lf 1130512367516958732) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870067985174806694) (lf 7969885233938512265236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1144008871808172056)) (node (node (lf 123705863954589) (lf 139646433312822) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026937276964839618) (lf 1130511270018580522) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2023635) (lf 8781541979780278698016) (lf 2023635) (lf 2023635)) (lf 119853881704472))) (node (node (node (lf 188423) (lf 102266124582956) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 15033172040) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16174915729) (lf 7305649318299359805448) (lf 16174915729) (lf 16174915729)) (node (lf 3309863) (lf 972886378143219782) (lf 3309863) (lf 3309863))) (node (node (lf 11879456905) (lf 9371783757939645825076) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 16107044970) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690018337) (lf 828752500785184780) (lf 53332690018337) (lf 53332690018337)) (lf 112159246352456)) (node (node (lf 12550643859) (lf 918839882200645686) (lf 12550643859) (lf 12550643859)) (node (lf 1144019871287689390) (lf 1130534358286712852) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 16175177933) (lf 6494019608349008805910) (lf 16175177933) (lf 16175177933)) (lf 112155286749208)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 138001998348358) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2015416) (lf 101166076461092) (lf 2015416) (lf 2015416)) (lf 7084324429206577840156))) (node (node (node (lf 614411) (lf 1026915279751938092) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 116561923440716) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 7969786148149640167432) (lf 1744981) (lf 1744981)) (lf 3342661)) (node (node (lf 14161207443) (lf 1026919677798449204) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 9371981942711529554020) (lf 12550824099) (lf 12550824099)) (node (lf 15504023779) (lf 101164465848332) (lf 15504023779) (lf 15504023779)) (lf 15435874315)) (node (node (lf 10805813389) (lf 139646433034294) (lf 10805813389) (lf 10805813389)) (node (lf 106115624206496) (lf 1130496975696117792) (lf 106115624206496) (lf 106115624206496)) (node (lf 110620845065368920025317422) (lf 891795196571336726) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1035933474257109016)) (node (node (lf 15369281699) (lf 918839882200711232) (lf 15369281699) (lf 15369281699)) (node (lf 58829979607107) (lf 138001997692998) (lf 58829979607107) (lf 58829979607107)) (node (lf 1148555360443678942) (lf 7969849215037097885734) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 954848888547098652))))) (node (node (node (node (node (lf 286725) (lf 105563585773596) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 1026926274868215872) (lf 12148056197) (lf 12148056197)) (node (lf 113813212455107) (lf 1130534362850115672) (lf 113813212455107) (lf 113813212455107)) (node (lf 3187075) (lf 828759099868315690) (lf 3187075) (lf 3187075))) (node (node (lf 81000833945388945089052676) (lf 8486421102795223040044) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 123158993305676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734747664404) (lf 972878683709308936) (lf 46734747664404) (lf 46734747664404)) (lf 3293511)) (node (node (lf 29139004465171) (lf 7822338320538517733428) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179412) (lf 9372026979807314968678) (lf 3557179412) (lf 3557179412)) (node (lf 1035953273856082082) (lf 891789699013197836) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1080989262411497483)) (node (node (lf 2214846487) (lf 1144026463994478646) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1130514567882424352) (lf 5033746499) (lf 5033746499)) (node (lf 140203907735727) (lf 738678306798600224) (lf 140203907735727) (lf 140203907735727)) (lf 116553870278680))) (node (node (node (lf 1597575) (lf 10469851164) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 8855419045659984740416) (lf 11879637157) (lf 11879637157)) (node (lf 15906480325) (lf 7969660047360073564168) (lf 15906480325) (lf 15906480325)) (node (lf 3260685) (lf 891817192172601406) (lf 3260685) (lf 3260685))) (node (node (lf 385031) (lf 981879283881033772) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 9371927890719907987540) (lf 11879702695) (lf 11879702695)) (node (lf 15101272277) (lf 8191246156226359771144) (lf 15101272277) (lf 15101272277)) (lf 3219847)) (node (node (lf 954848892909928580) (lf 12080463924) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581241) (lf 137997836943368) (lf 1581241) (lf 1581241)) (node (lf 56631493189671) (lf 747678908983590932) (lf 56631493189671) (lf 56631493189671)) (lf 94561624227864)) (node (node (lf 1318945) (lf 1035947767908483126) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1130500274633703462) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194289) (lf 7305766425083811184672) (lf 16175194289) (lf 16175194289)) (lf 1035944469373550616))) (node (node (node (lf 10000343173) (lf 864785690750533676) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 13690830920) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 7010483398720960593928) (lf 13893198023) (lf 13893198023)) (node (lf 3326231) (lf 8781541996272953114686) (lf 3326231) (lf 3326231))) (node (node (lf 1140957193) (lf 12080037940) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 125359358771296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 140202833862863) (lf 7305577262904345001996) (lf 140202833862863) (lf 140202833862863)) (lf 918836583665713163)) (node (node (lf 18143619768329) (lf 864793387331960886) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705591) (lf 1130485979774369812) (lf 69823216705591) (lf 69823216705591)) (node (lf 1621357445551800420) (lf 999880488116797460) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 12080021528)) (node (node (lf 864779649745649808) (lf 8043645209526441345082) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 1130534359763107882) (lf 1630279) (lf 1630279)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795)) (lf 1080987063388209176))) (node (node (node (lf 1368199) (lf 105564659515436) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 17046683720) (lf 1417261) (lf 1417261)) (node (lf 1080987069697327248) (lf 7453232278088559411208) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3309867)) (node (node (lf 1204243) (lf 8043645206227906461748) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 1008926170412744794) (lf 16174686353) (lf 16174686353)) (node (lf 6510280736) (lf 828755799320117260) (lf 6510280736) (lf 6510280736)) (lf 131950455947336)) (node (node (lf 14698373267) (lf 1026926274868150326) (lf 14698373267) (lf 14698373267)) (node (lf 1581121) (lf 1130500273559961622) (lf 1581121) (lf 1581121)) (node (lf 1080994217999302828) (lf 891813891356016662) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 7113981976)) (node (node (lf 12013887651) (lf 8855419042361449857082) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1130511271360757822) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056379) (lf 8781442903887011250214) (lf 2056379) (lf 2056379)) (lf 8412490002516081475612)))) (node (node (node (node (lf 286731) (lf 8855301932278463594524) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8412634137495366893632) (lf 1368103) (lf 1368103)) (node (lf 119860593524939) (lf 6272523563778688778248) (lf 119860593524939) (lf 119860593524939)) (node (lf 3285391) (lf 882806693443436586) (lf 3285391) (lf 3285391))) (node (node (lf 112710479126669) (lf 8412670155297269645356) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 8486529206778466173004) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 7231979435594699227144) (lf 119311307415701) (lf 119311307415701)) (lf 3178841)) (node (node (lf 46732801155093) (lf 918833287144243252) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 1130491476527284232) (lf 101716973625493) (lf 101716973625493)) (node (lf 57181383442468) (lf 828744804740546580) (lf 57181383442468) (lf 57181383442468)) (lf 85765531074584)) (node (node (lf 6375596055) (lf 1035944469373550646) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1130494776941264932) (lf 15235326147) (lf 15235326147)) (node (lf 1144046262788341934) (lf 765699904562872352) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 125351037042712))) (node (node (node (lf 873787397950718084) (lf 8855446047466539712540) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637129) (lf 1008911876761583680) (lf 11879637129) (lf 11879637129)) (node (lf 1062962225558880396) (lf 6493929528659879837704) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3244303) (lf 1071964475802632260) (lf 3244303) (lf 3244303))) (node (node (lf 1187975) (lf 8486529189186280128556) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1035944469642133588) (lf 12819226795) (lf 12819226795)) (node (lf 6308978770) (lf 972852293282758664) (lf 6308978770) (lf 6308978770)) (lf 94567060275244)) (node (node (lf 30238650343447) (lf 8486484157588052852788) (lf 30238650343447) (lf 30238650343447)) (node (lf 4161232946) (lf 1130491476795719692) (lf 4161232946) (lf 4161232946)) (node (lf 135805726941351) (lf 855785094202769428) (lf 135805726941351) (lf 135805726941351)) (lf 954857684640038936)) (node (node (lf 35736342700049) (lf 1026943867054456886) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747289283) (lf 1130514568285077542) (lf 117111747289283) (lf 117111747289283)) (node (lf 974899) (lf 7305793446681575456800) (lf 974899) (lf 974899)) (lf 14630469656))) (node (node (node (lf 11074117765) (lf 11543167020) (lf 11074117765) (lf 11074117765)) (node (lf 58826892337187) (lf 14227767368) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714439) (lf 7969714090555602108424) (lf 16040714439) (lf 16040714439)) (node (lf 3277089) (lf 1071961172301643838) (lf 3277089) (lf 3277089))) (node (node (lf 3288473609) (lf 1080962874132054068) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 139653010145376) (lf 106114751783085) (lf 106114751783085)) (node (lf 1144037465621479630) (lf 666609717644263436) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 102261695397899)) (node (node (lf 48930482233365) (lf 981886979388424246) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691405471) (lf 1130496974890811412) (lf 106115691405471) (lf 106115691405471)) (node (lf 61030076604459) (lf 7305631311597431685142) (lf 61030076604459) (lf 61030076604459)) (lf 1035926877187244056)) (node (node (lf 1008911880453062800) (lf 864793390150582330) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736542807803314182) (lf 1130512369932877872) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8523800679) (lf 765702103586127908) (lf 8523800679) (lf 8523800679)) (lf 1144039658134208536))) (node (node (node (lf 79791760533807327459983364) (lf 864785693569187884) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 123152416637000) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 6494019600652427411464) (lf 6107603027) (lf 6107603027)) (lf 3260721)) (node (node (lf 5570224147) (lf 8855301945472603127860) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 8855473103149164445786) (lf 3959857203) (lf 3959857203)) (node (lf 15101272225) (lf 828759097855049740) (lf 15101272225) (lf 15101272225)) (lf 1026932871938015243)) (node (node (lf 119859250954386) (lf 112155286896694) (lf 119859250954386) (lf 119859250954386)) (node (lf 4362469408) (lf 1130512368188047382) (lf 4362469408) (lf 4362469408)) (node (lf 62129856929871) (lf 1071957876451164182) (lf 62129856929871) (lf 62129856929871)) (lf 102259413696536)) (node (node (lf 55528894275619) (lf 1026922976736215098) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259970569) (lf 138001460822078) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826975096895) (lf 909828290939273254) (lf 69826975096895) (lf 69826975096895)) (lf 7822230220953321111580)))) (node (node (node (node (lf 548899) (lf 8412634117704157593628) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 123158187999296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 5534689829625983565832) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211529) (lf 8781505956480817807402) (lf 3211529) (lf 3211529))) (node (node (lf 774704907479523460) (lf 119858310889516) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (node (lf 117112082825364) (lf 855758702970912776) (lf 117112082825364) (lf 117112082825364)) (lf 3228009)) (node (node (lf 99516339626131) (lf 8486457135990288580660) (lf 99516339626131) (lf 99516339626131)) (node (lf 101167217803412) (lf 1130500272620437512) (lf 101167217803412) (lf 101167217803412)) (node (lf 129757741858980) (lf 828750302298767380) (lf 129757741858980) (lf 129757741858980)) (lf 954848888546885656)) (node (node (lf 12819112095) (lf 15033172022) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 1130507971080994852) (lf 14161633475) (lf 14161633475)) (node (lf 1144045712428351662) (lf 792721502327144480) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 954875276826345496))) (node (node (node (lf 2483101701) (lf 7822230229749414133804) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 8855464081656258527296) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 7305586267904576503816) (lf 7449731147) (lf 7449731147)) (node (lf 3178773) (lf 130854232637544) (lf 3178773) (lf 3178773))) (node (node (lf 1302663) (lf 9371981911925203976236) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 1144030862041235540) (lf 16040583343) (lf 16040583343)) (node (lf 14967070923) (lf 5903624713299868942348) (lf 14967070923) (lf 14967070923)) (lf 1026915279751708683)) (node (node (lf 10256632915856606773254) (lf 8486511179185817124916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325099) (lf 1130500272888872972) (lf 12819325099) (lf 12819325099)) (node (lf 1071983720075411622) (lf 8781505944386189901844) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1026915279751708696)) (node (node (lf 87046201075363972919820304) (lf 1144039658134208566) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 1130500274902138922) (lf 117111747289221) (lf 117111747289221)) (node (lf 64877763379250) (lf 7969885240535582031904) (lf 64877763379250) (lf 64877763379250)) (lf 868376))) (node (node (node (lf 13221798021) (lf 94565113970732) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1080980466318344264) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079631) (lf 6272631650169745866760) (lf 16175079631) (lf 16175079631)) (node (lf 3211559) (lf 972885278631592004) (lf 3211559) (lf 3211559))) (node (node (lf 11879456909) (lf 8043618184630142189620) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 15435907174) (lf 12953460909) (lf 12953460909)) (node (lf 1144037465621381278) (lf 6493929530858903093260) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 1026926274868150283)) (node (node (lf 10671595667) (lf 102261695397942) (lf 10671595667) (lf 10671595667)) (node (lf 140200551866543) (lf 1130512368053829652) (lf 140200551866543) (lf 140200551866543)) (node (lf 60480320782378) (lf 6493992586751244533782) (lf 60480320782378) (lf 60480320782378)) (lf 102258474139672)) (node (node (lf 2886000675) (lf 1144016568389795898) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1130534360165761072) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114783975) (lf 792723701350400036) (lf 17114783975) (lf 17114783975)) (lf 131948912394264))) (node (node (node (lf 79174032212100) (lf 11543314476) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 1144040757645852744) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 828759097586614280) (lf 14698569923) (lf 14698569923)) (lf 3350935)) (node (node (lf 14161191059) (lf 12080185396) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 8486529217773582450784) (lf 12550840499) (lf 12550840499)) (node (lf 7181475939) (lf 792710507210866700) (lf 7181475939) (lf 7181475939)) (lf 14228185172)) (node (node (lf 2147721236) (lf 126450682888246) (lf 2147721236) (lf 2147721236)) (node (lf 106115288670369) (lf 1130534358420930582) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438324303) (lf 882787997316579350) (lf 69826438324303) (lf 69826438324303)) (lf 12885426200)) (node (node (lf 10773348923200854310916) (lf 9371981919621785370682) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 1130534361507938372) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826907979838) (lf 1071957877524906022) (lf 69826907979838) (lf 69826907979838)) (lf 8855247889082935050268)))) (node (node (node (node (lf 1335429) (lf 8855392004271011168284) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 131954281152576) (lf 11745419427) (lf 11745419427)) (node (lf 13758980293) (lf 828743704423596040) (lf 13758980293) (lf 13758980293)) (node (lf 3326217) (lf 1071957878195994672) (lf 3326217) (lf 3326217))) (node (node (lf 385041) (lf 11543593004) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332377) (lf 8191237149027105013768) (lf 53332287332377) (lf 53332287332377)) (lf 3309935)) (node (node (lf 117108525670533) (lf 119858847760436) (lf 117108525670533) (lf 117108525670533)) (node (lf 531458844581576726) (lf 1130512367248523272) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1892455) (lf 6272631656766815633428) (lf 1892455) (lf 1892455)) (lf 85769020735512)) (node (node (lf 1826975) (lf 16107044918) (lf 1826975) (lf 1826975)) (node (lf 42336097181763) (lf 1130525563267301412) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129789796400) (lf 999900283084193824) (lf 62129789796400) (lf 62129789796400)) (lf 1026932871938015256))) (node (node (node (lf 4630618117) (lf 8486313016404165951532) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 9371981922920320254016) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695947) (lf 6051252706886319079432) (lf 1695947) (lf 1695947)) (node (lf 3211543) (lf 882809987549134910) (lf 3211543) (lf 3211543))) (node (node (lf 1695903) (lf 837768490630168628) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 126458467762266) (lf 62126769446957) (lf 62126769446957)) (node (lf 12913153249393756454942) (lf 6493920523659648335884) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 12080021515)) (node (node (lf 10604437638) (lf 8855473082258443518004) (lf 10604437638) (lf 10604437638)) (node (lf 69823350956091) (lf 1130514566540247052) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129454243941) (lf 8191246162823429537812) (lf 62129454243941) (lf 62129454243941)) (lf 98959670804504)) (node (node (lf 123708011454623) (lf 1144046255204073526) (lf 123708011454623) (lf 123708011454623)) (node (lf 954875284410613892) (lf 1130512369530224682) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023603) (lf 909815092638990368) (lf 2023603) (lf 2023603)) (lf 1080983764853276696))) (node (node (node (lf 319495) (lf 837764095804915756) (lf 319495) (lf 319495)) (node (lf 95669055742114) (lf 15301640264) (lf 95669055742114) (lf 95669055742114)) (node (lf 16175079569) (lf 738665112659066888) (lf 16175079569) (lf 16175079569)) (node (lf 3326247) (lf 999907975907491910) (lf 3326247) (lf 3326247))) (node (node (lf 1187977) (lf 864790089333997620) (lf 1187977) (lf 1187977)) (node (lf 132504104607917) (lf 17046683754) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510329944) (lf 7305649320498383061004) (lf 6510329944) (lf 6510329944)) (lf 116553870278663)) (node (node (lf 14698127507) (lf 954868679756480566) (lf 14698127507) (lf 14698127507)) (node (lf 1144019871287689374) (lf 1130491477466808342) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16175177901) (lf 7010555464011580047382) (lf 16175177901) (lf 16175177901)) (lf 116553870131224)) (node (node (lf 15235063971) (lf 131953878499386) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 138002266783818) (lf 48933166964805) (lf 48933166964805)) (node (lf 16510550200) (lf 7305793448880598712356) (lf 16510550200) (lf 16510550200)) (lf 7527046286976412385308))) (node (node (node (lf 1155085) (lf 94565114118188) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8043735291414593568844) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 792708308187611144) (lf 46734814781461) (lf 46734814781461)) (lf 3162439)) (node (node (lf 1466515) (lf 1035926877187407924) (lf 1466515) (lf 1466515)) (node (lf 12550824083) (lf 1080989262411546724) (lf 12550824083) (lf 12550824083)) (node (lf 15369789635) (lf 1071957875780075532) (lf 15369789635) (lf 15369789635)) (lf 16107233392)) (node (node (lf 10537312397) (lf 954875276826345526) (lf 10537312397) (lf 10537312397)) (node (lf 106115221553312) (lf 1130500274231050272) (lf 106115221553312) (lf 106115221553312)) (node (lf 140203907735783) (lf 8781541974282720559126) (lf 140203907735783) (lf 140203907735783)) (lf 105560230330392)) (node (node (lf 125905692565667) (lf 954868679756546112) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 1130534361642156102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1148555360443678910) (lf 855775195645329446) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 10469425180))))) (node (node (node (node (node (lf 548869) (lf 8412580074508629049372) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 1144019866924679232) (lf 15369412773) (lf 15369412773)) (node (lf 120410282221763) (lf 1130534363252768862) (lf 120410282221763) (lf 120410282221763)) (node (lf 3195139) (lf 7305703380186586021930) (lf 3195139) (lf 3195139))) (node (node (lf 81000834017446539126980612) (lf 9371864818334892130348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 125358016593996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48384216432660) (lf 999900281473581064) (lf 48384216432660) (lf 48384216432660)) (lf 3342663)) (node (node (lf 29139004497941) (lf 112162266251316) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140413874196) (lf 1130480481410842632) (lf 29140413874196) (lf 29140413874196)) (node (lf 1876069) (lf 999876090070286348) (lf 1876069) (lf 1876069)) (lf 1144039658134208523)) (node (node (lf 4228128799) (lf 14227767350) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1130525562998865952) (lf 13356277955) (lf 13356277955)) (node (lf 140203773452495) (lf 828753601639006240) (lf 140203773452495) (lf 140203773452495)) (lf 589848))) (node (node (node (lf 1335443) (lf 8412724189696705167388) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 9371927879724791709760) (lf 12416508069) (lf 12416508069)) (node (lf 13758931085) (lf 8191020976244990836744) (lf 13758931085) (lf 13758931085)) (node (lf 3293453) (lf 104465953521726) (lf 3293453) (lf 3293453))) (node (node (lf 647199) (lf 8855419034664868462636) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 8486529211176512684116) (lf 12819243183) (lf 12819243183)) (node (lf 15034163412) (lf 891787499989942280) (lf 15034163412) (lf 15034163412)) (lf 85770966892568)) (node (node (lf 954862087519248530) (lf 131953475846196) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1531963) (lf 1130534357481406472) (lf 1531963) (lf 1531963)) (node (lf 61029808136231) (lf 6494019607249497178132) (lf 61029808136231) (lf 61029808136231)) (lf 864785690750451736)) (node (node (lf 35736342732825) (lf 119853881704502) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 138001058676774) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177905) (lf 7969849211738563002400) (lf 16175177905) (lf 16175177905)) (lf 116555346771992))) (node (node (node (lf 11074084997) (lf 94562832269356) (lf 11074084997) (lf 11074084997)) (node (lf 25841543503907) (lf 1008918473160097864) (lf 25841543503907) (lf 25841543503907)) (node (lf 14966972619) (lf 7231844327605877866504) (lf 14966972619) (lf 14966972619)) (node (lf 3178785) (lf 7969903271426765963326) (lf 3178785) (lf 3178785))) (node (node (lf 2214731789) (lf 981883680853508148) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 126458870415456) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 140202833862815) (lf 7453151215494289850380) (lf 140202833862815) (lf 140202833862815)) (lf 1026922976333217803)) (node (node (lf 48930482233367) (lf 918836583665713206) (lf 48930482233367) (lf 48930482233367)) (node (lf 96111964126363120197550110) (lf 1130491477332590612) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13282160193960349040712) (lf 6493974572352735019030) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 981883680853491736)) (node (node (lf 1008894837821505680) (lf 8265006138411358617658) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630151028807) (lf 138001058758704) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859763) (lf 828755800930730020) (lf 1859763) (lf 1859763)) (lf 1035953265466703896))) (node (node (node (lf 1630343) (lf 8043645201829859950636) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1008926169741606984) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429406352) (lf 8191102041038283653128) (lf 131956429406352) (lf 131956429406352)) (lf 3178801)) (node (node (lf 1543675923) (lf 8412580087702768582708) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 8855446081551400173658) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101321433) (lf 7305676342096147333132) (lf 15101321433) (lf 15101321433)) (lf 954875280248963148)) (node (node (lf 102265185861778) (lf 1035933474257109046) (lf 102265185861778) (lf 102265185861778)) (node (lf 35738356162593) (lf 138001058545686) (lf 35738356162593) (lf 35738356162593)) (node (lf 1957999) (lf 972878684648833046) (lf 1957999) (lf 1957999)) (lf 131948911968280)) (node (node (lf 15235113123) (lf 9371927876426256826426) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1130512370872401982) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056429) (lf 855785095410728998) (lf 2056429) (lf 2056429)) (lf 810733698457960476)))) (node (node (node (node (lf 548875) (lf 10469572636) (lf 548875) (lf 548875)) (node (lf 56628540137507) (lf 116561118134336) (lf 56628540137507) (lf 56628540137507)) (node (lf 119860459299010) (lf 6493884492663606050824) (lf 119860459299010) (lf 119860459299010)) (node (lf 3293443) (lf 891813892698193962) (lf 3293443) (lf 3293443))) (node (node (lf 112711552868493) (lf 8486457131592242069548) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 8855464088253328293964) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708356) (lf 7305766411889671651336) (lf 118761551708356) (lf 118761551708356)) (lf 3277151)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (node (lf 101167217918116) (lf 1130493675550572552) (lf 101167217918116) (lf 101167217918116)) (node (lf 55531914428452) (lf 7969669061156398088212) (lf 55531914428452) (lf 55531914428452)) (lf 864776894657298456)) (node (node (lf 6375858207) (lf 116555346772022) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1130496975964553252) (lf 13624729795) (lf 13624729795)) (node (lf 1080995317645164718) (lf 7010555469509138186272) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 126450682888216))) (node (node (node (lf 1089541) (lf 8486529180390187106332) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 8855446067257749012544) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 828744803935240200) (lf 1695823) (lf 1695823)) (node (lf 3260687) (lf 999907981276201030) (lf 3260687) (lf 3260687))) (node (node (lf 1302673) (lf 9371972904725949218860) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 8855473099850629562452) (lf 16040452267) (lf 16040452267)) (node (lf 6308978762) (lf 8781623031379431981064) (lf 6308978762) (lf 6308978762)) (lf 918828887084204043)) (node (node (lf 84022336846697872777953286) (lf 8855419039062914973748) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4161232938) (lf 1130493675819008012) (lf 4161232938) (lf 4161232938)) (node (lf 131407143297191) (lf 882806691967041556) (lf 131407143297191) (lf 131407143297191)) (lf 11543085080)) (node (node (lf 53330676293657) (lf 1144037459110920246) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311491) (lf 1130525563401519142) (lf 125907840311491) (lf 125907840311491)) (node (lf 811091) (lf 8191237162221244547104) (lf 811091) (lf 811091)) (lf 15033171992))) (node (node (node (lf 13221601413) (lf 981879282806997036) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 981901273039798344) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 8191075019440519381000) (lf 16040845519) (lf 16040845519)) (node (lf 3195173) (lf 7969885260326791331908) (lf 3195173) (lf 3195173))) (node (node (lf 3288604689) (lf 1144013269854765108) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 15301689444) (lf 132503030849709) (lf 132503030849709)) (node (lf 1008928926708908190) (lf 8781316788803793485836) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 105562176553024)) (node (node (lf 48929945329673) (lf 1008908577555300406) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200686117051) (lf 1130500273425743892) (lf 140200686117051) (lf 140200686117051)) (node (lf 58830516477995) (lf 7969714098252183502870) (lf 58830516477995) (lf 58830516477995)) (lf 98963160465432)) (node (node (lf 1335331) (lf 9371810782835944980538) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347334) (lf 1130514568956166192) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8523800631) (lf 828759099465662500) (lf 8523800631) (lf 8523800631)) (lf 126450951569432))) (node (node (node (lf 9740205138888510980100) (lf 8855301941074556616748) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26391299309604) (lf 1144037459110920264) (lf 26391299309604) (lf 26391299309604)) (node (lf 14698586323) (lf 828755799051681800) (lf 14698586323) (lf 14698586323)) (lf 3309873)) (node (node (lf 10134659219) (lf 9371810779537410097204) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 9371981937213971415130) (lf 3557187603) (lf 3557187603)) (node (lf 123709958062240) (lf 7010555458514021908492) (lf 123709958062240) (lf 123709958062240)) (lf 112157300195339)) (node (node (lf 119859250970770) (lf 589878) (lf 119859250970770) (lf 119859250970770)) (node (lf 106115691389105) (lf 1130514567211335702) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929839) (lf 7231979443291280621590) (lf 62129856929839) (lf 62129856929839)) (lf 12482723864)) (node (node (lf 55528894341157) (lf 9371972912422530613306) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745161) (lf 1130534361105285182) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438225983) (lf 972878685722574886) (lf 69826438225983) (lf 69826438225983)) (lf 98966515908636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412670146501176623132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 125357211287616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167988804) (lf 5903624711100845686792) (lf 5167988804) (lf 5167988804)) (node (lf 3227913) (lf 882806693846089776) (lf 3227913) (lf 3227913))) (node (node (lf 918820095555379332) (lf 123156845821996) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 118761551593620) (lf 8781505937789120135176) (lf 118761551593620) (lf 118761551593620)) (lf 3309929)) (node (node (lf 117108525670547) (lf 954862084163272756) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 138001058430984) (lf 30239992635415) (lf 30239992635415)) (node (lf 125909249589412) (lf 7305631310497920057364) (lf 125909249589412) (lf 125909249589412)) (lf 10469212184)) (node (node (lf 14966595743) (lf 15301640246) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 1130511269615927332) (lf 15235375299) (lf 15235375299)) (node (lf 1974385) (lf 855785095008075808) (lf 1974385) (lf 1974385)) (lf 13690830872))) (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 9371972915721065496640) (lf 12416589961) (lf 12416589961)) (node (lf 6375989319) (lf 7969669054559328321544) (lf 6375989319) (lf 6375989319)) (node (lf 3195157) (lf 7305793463174249873470) (lf 3195157) (lf 3195157))) (node (node (lf 1433735) (lf 1080958476085968940) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 9372026969911710318676) (lf 1450033) (lf 1450033)) (node (lf 1126021967331868874) (lf 6051198665889813790732) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 94565113888779)) (node (node (lf 86871553228934) (lf 1026919678201331764) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998078634) (lf 138001058463756) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1108012517094375590) (lf 7305793440084505690132) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 94565113888792)) (node (node (lf 87046201075363972919787536) (lf 126450951569462) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311429) (lf 138001058709546) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056439) (lf 8191246169420499304480) (lf 2056439) (lf 2056439)) (lf 16107044888))) (node (node (node (lf 1105927) (lf 1144008871808253996) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1144030862041055304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079629) (lf 6493992579054663139336) (lf 16175079629) (lf 16175079629)) (node (lf 3227943) (lf 999906876395864132) (lf 3227943) (lf 3227943))) (node (node (lf 1187981) (lf 8486340042399976734772) (lf 1187981) (lf 1187981)) (node (lf 11879686289) (lf 131956831289446) (lf 11879686289) (lf 11879686289)) (node (lf 1144036915530023070) (lf 7305631306099873546252) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 105560230330375)) (node (node (lf 12550660253) (lf 1144016568389681206) (lf 12550660253) (lf 12550660253)) (node (lf 140200551866527) (lf 1130514567077117972) (lf 140200551866527) (lf 140200551866527)) (node (lf 58830449360938) (lf 828753600967917590) (lf 58830449360938) (lf 58830449360938)) (lf 105557411676184)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (node (lf 126457193447558) (lf 138001461477438) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577667257) (lf 882806693040783396) (lf 16577667257) (lf 16577667257)) (lf 1144046255204073496))) (node (node (node (lf 106507) (lf 981879282807144492) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 139646433312840) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 7010555456314998652936) (lf 14698569875) (lf 14698569875)) (lf 3195205)) (node (node (lf 1237139) (lf 981883680853655604) (lf 1237139) (lf 1237139)) (node (lf 12148170915) (lf 1035953265735155812) (lf 12148170915) (lf 12148170915)) (node (lf 6778806339) (lf 882806691430170636) (lf 6778806339) (lf 6778806339)) (lf 1026937272333533268)) (node (node (lf 1946320908) (lf 7114129462) (lf 1946320908) (lf 1946320908)) (node (lf 106115624272048) (lf 1130493677161185312) (lf 106115624272048) (lf 106115624272048)) (node (lf 69826438291535) (lf 7969885235038023893014) (lf 69826438291535) (lf 69826438291535)) (lf 981890277923356696)) (node (node (lf 11611185315) (lf 1080966172667363386) (lf 11611185315) (lf 11611185315)) (node (lf 58829174300739) (lf 1130514570432561222) (lf 58829174300739) (lf 58829174300739)) (node (lf 140204310257855) (lf 7231979452087373643814) (lf 140204310257855) (lf 140204310257855)) (lf 9371756723147742019612)))) (node (node (node (node (lf 1597573) (lf 9371900838335818137628) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 139650862661696) (lf 15503515811) (lf 15503515811)) (node (lf 15906480331) (lf 7231790284410349322248) (lf 15906480331) (lf 15906480331)) (node (lf 3178765) (lf 7969849220534656024624) (lf 3178765) (lf 3178765))) (node (node (lf 647185) (lf 131952938975276) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 139652204838996) (lf 7449468967) (lf 7449468967)) (node (lf 48933972287513) (lf 882780300735184904) (lf 48933972287513) (lf 48933972287513)) (lf 3342703)) (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 1130514566271811592) (lf 12953526453) (lf 12953526453)) (node (lf 61029942616135) (lf 6493992585651732906004) (lf 61029942616135) (lf 61029942616135)) (lf 1080949679992307736)) (node (node (lf 12819095703) (lf 17046683702) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 137999715991588) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584202800) (lf 101165808025632) (lf 7584202800) (lf 7584202800)) (lf 1035940071326973976))) (node (node (node (lf 2483200005) (lf 810742498040643628) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 1080969471202246720) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695943) (lf 6272613635771236352008) (lf 1695943) (lf 1695943)) (node (lf 3227927) (lf 7969885257028256448574) (lf 3227927) (lf 3227927))) (node (node (lf 1695919) (lf 864790088797044788) (lf 1695919) (lf 1695919)) (node (lf 62125695672337) (lf 14630600794) (lf 62125695672337) (lf 62125695672337)) (node (lf 12913288357932668928030) (lf 828743704692031500) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 105557411676171)) (node (node (lf 18143619768341) (lf 9371981916323250487348) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211759) (lf 1130525561656688652) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731273498697) (lf 891794097059708948) (lf 57731273498697) (lf 57731273498697)) (lf 98960878764056)) (node (node (lf 106113677893777) (lf 864793387868880954) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026932878448541828) (lf 1130514568553513002) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056419) (lf 972865487422292000) (lf 2056419) (lf 2056419)) (lf 1026943867054456856))) (node (node (node (lf 581639) (lf 9371783753541599313964) (lf 581639) (lf 581639)) (node (lf 102266259734699) (lf 15435874376) (lf 102266259734699) (lf 102266259734699)) (node (lf 131956429406412) (lf 828753600028393480) (lf 131956429406412) (lf 131956429406412)) (node (lf 3162411) (lf 999910174930747466) (lf 3162411) (lf 3162411))) (node (node (lf 11879587985) (lf 7527136372163099492404) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 139654083887216) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332622901280) (lf 7969732107153134878732) (lf 53332622901280) (lf 53332622901280)) (lf 1105992)) (node (node (lf 14698373277) (lf 12885426230) (lf 14698373277) (lf 14698373277)) (node (lf 9371810785588751483038) (lf 1130493676490096662) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906676941) (lf 7969786155846221561878) (lf 15906676941) (lf 15906676941)) (lf 442392)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 138003608961118) (lf 57729259987013) (lf 57729259987013)) (node (lf 1769656) (lf 8191246171619522560036) (lf 1769656) (lf 1769656)) (lf 7822194192156302082076))) (node (node (node (lf 42333143932933) (lf 1080958476085690412) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577765) (lf 954875278302806092) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 855785093397463048) (lf 48933972254741) (lf 48933972254741)) (lf 3211591)) (node (node (lf 1728659) (lf 98963160629300) (lf 1728659) (lf 1728659)) (node (lf 837768498751226002) (lf 1144039658134257764) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15369789603) (lf 8191210129628363997196) (lf 15369789603) (lf 15369789603)) (lf 1080983766396960858)) (node (node (lf 88521223348365) (lf 13690830902) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 138001058627616) (lf 1597507) (lf 1597507)) (node (lf 132507192058063) (lf 909809595080851478) (lf 132507192058063) (lf 132507192058063)) (lf 1080969471201902616)) (node (node (lf 12148121765) (lf 12885491776) (lf 12148121765) (lf 12148121765)) (node (lf 99740291179273090748661770) (lf 1130525565817438282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1148555360443547838) (lf 882796793409601574) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 1026906483658768412))))))
set_option maxRecDepth 524288 in
private def p26143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178c3064bcb9e822f2c58a80cb1e7a2df20bfc17f03892f2e79180f71e76066c7a48f4101862f1c0218ba5176a179c2df85b7046a14cc5e98b910a2a0a1c2908bcb01313d2e12789f29797109c2108bcb179e14242a68af69e5b17942f08f2c9e870e141e84f4183363cec7918ba501ee3d2c7a18f409e9317947a44f4b8bca01e45da8f499d7a0ab47a2c02704c53d0645d829f00ba17942f080ab0c5a182432b8363055a2ed40ea8f409e7b17942f08f3d06b53d0e7a28f3f9db62df279dc0f711763c8c5d2829f00ba17942f185e11e1e2cd476e8077176a0d6c79f8f431e7602ac1b180bf1e8a2df47698b65031a3c0c5e88f478386134a7a2c1851da62d927a1c1d5053e017431686090cae3d0610a852117a53cfe2f285e106b62cd40638b7d1e7b0dc45e34f3b80ee060c0ca80ab018e2df245dc5e3086a10e45e78e9f179922de2f185e109ad22ce2f088b3117622da79cc19506c522ee2b988ba9e6f01e413480c900113cd674f8bf89e6718fc0974f3180d6000c09742c7858e02aa334c6a50cd13cbe21e80c09e5b0df41ad4f2b9e5202aa521c6a10c7d28ee2f08a43147e15cc51d4f298c7e3c9e350862c858f18c4163866f8c2219ba792c0070795002614a85e305863b44333800900b6017c3028b6316da197c74f82550a9a2dba791c2b11d953c7e78f8b929e4305fc7634f1f84ce2eda78ec6a30c753c6e02d80350196051478cc06b1d9b02ac76686129e2f16645e14b97972e2c3c1f08b989dbf17940ef82629d3314741e84bf59d320b0a07bc0f717aa17942f08edf06b503de5fa80f70bce179415b82871e230ab47884f13852201742f285e11de23b425facbf503063c4c07b8279178a01e413e8bd5051e068c6038ec5033e2dd402d81951716033c05586290c0a199c13282c30bca1784778c36506b52fd65fa81711e053bb677886529db705ec7814bf59db62fd478b8b2697eb3c4c07b8279178a3bb41588bb303aa02dc13e8bd5051e01e42f285e106b60d945fa4f17846a2f8a78ac6a30ca53c4e0cd80f71e1e0a9c2f285e11dbe0d7a788c263004e3be2787c5e70bca0a2414582ad1e153c361458f0b83b2098a784c6a30cf93c1e352862a81ef03dc5f14f058c8e06ca781c5e50bc605aa780c363054e0df207bcec301ed3bfe302861300d53bf62f285e1032a0dc41af40f781ee3b2a77dc0ab0c5a182431f81309df3066c75e40f781ee3b745e280790bca178405880bb051a0ac41538bb317aa0754133826917422d0c026809502e20d6c1b2837117162fd411a8b2697eb2fd40a5814516b62dd476ac0ef026d2fd60678ed500ba06c4323864b0c0a182431486530c2e02ac10a807300d614741e3803717fa0f545fa4ef784263bd6320869b0cb13bce097806b0c763bc635186129ddf1a9431b4edf86de2f8a76ec5e51dbd03de07b819b1da51836210840c81ef066c2f285e30bc203dc603860d06be02fc26b460d81ee301c5ba805b03363b742f185e106ca3b2c05f828d054e0ab45ea8bc500f2183473d8b8a9ddb1794775c5e106c503de5ba805b033617942f08ec501ee01ec770836506c6178c2f2816b1dba02fc14682a717aa18347688b8b019205ec5a14ee98c8607541098ee78c22196a07bc0f711322274772c4f50aa13b8e32d80ab0c2218c2770c5e50bc20d6a769c5e50bc63b4a76fc2ad04bd3b7676a8edb97162f8c76cc5e50bc23b5e1b8835a9dab060c2f285e3030a3b52760c1d50425146626b8c0681ef17942f185e106b63b0476580bb017e0a3415882a7055a2ecc5ea8bc500ba01e428c8ed7180e134c2f285e302d605bc0e180f7171606145ba4ed78bca178c0c68ed596ea3b4e07b816e8a330d942f385e30bc216fc3068b8b1cf6301c7628ed1019203345a18b270a32026421385129da30b0c767c0ab0cce3b3635186288c1b17942f185e1019e0b0c333866d0c0a1834314864d01563b1460384d309b206d40b8816a9d9717942f08ec983360d8a763c04b01293b162f1843708662ff474f8c029d8717942f080b5016e0d8a760c5e50bc202bc05883628a33179c2df80470092146275fc5cd0be53af62f285e302dd0d7622584d686b70d7405d835a9d7717942f082b50b2a02f41af4eb98afa17f26bec1e103c6172a6accd7d1ab214846bd4eb78ba23ad619285da9d6706bc39a4eb183b600b22fac5cf0be93abe0d7836a9d5b17842e885fc8a0b009c01485049d57079c157825c9d5316fc2f441ad858206b41b64ea785560972752c5b908d312942ec445f88be02cc2344ea38b9e0d0c18d4ea1803600a41de4e9f888a0e3c2084e9d863e0c3a74dc2c51d33194c74bc6a30ccd3a5605780b3099d3a4e2f085e89d2302cc05e81c687a7019c1e94e8f8d063a3634d864083bb0bd418741db83b607742e54e8b80ce11141e94e89888e1042743c0670bb2174c1ed4e85889e0302741c0f508f13a060cb84ce9cff03640e6c06100e907260e680af039139f62758e758882119a4fcc5e10bca27e2268c3891ce90f5621f8067070e0f52266c4d1017a133273dc19709d611042694e7980c210fc1ea4e7780c2037403a4e75883a10f42044e73887e0f4a738c5630bd139be1fa84b09cdb14bc7324e6b81fe05a2734c47108e600b22b6c56d0ade02aa733c2f106760caa732c1df0556088a731c2bd04dd) (q (ReplayFast.packedGroup 6 0x18ec32086a30d3618d432c8f171d8200fc5d4822917293c861358269172a08cc5e446378bc617947658ed316d23c845c0819102de3b6c0788b3916a603140a086369e433b4c5b480cb028a18da769c1991da518de789805904ca01ac30986150d461a9432986371d822ea478b8b3904d609a45ca822517913c5e2f185e51e222d4c088817102d605b4057801b01293c462f185e51e213c4e2f185e5006200cc59c8b531e2303c40be816c9e1f0c7c4654ecb9d963bc615a82a700113b8617883450659034e0698f209dbb16fc2db85e10a6e165276cc44301813006147829117450c5e21b8433062d2f2e0688f5c977703c477c4b49969204fc5af4bb197560ad47654bab856e00225cfc2ed06052cbe351865e8e131c245978b32960b05140354b038bc62efc74f8bbc9477178c2068b3b082600c404249f38d42195a45acb63169a2c4c459c141025d22c606680c9160d1c261368269171d182632586058d42185a2bac05d1eed108e0a281b0862f2eb474f8baa82ff016c0558f29026900262f285e106b605fc7918a3b175a03dc5e58f3d08463b645d180790bc63a7c5d584390b6e16fc29d8f6f16c20c5c2f385e506ca0dc45bc8185001216a45d8824f0b32147c4f944238bc63a7c5d5843916c217942f08f2d06b6065479c8365017e0ab47a38ba31e6e3db20bfc5e302fe3cb479c80bf0c1205fc51d8bdc82ff017418b8a3b1e7a03dc5e582951e46179c2df85b7084608d42d4853302fe2dbc58f8c010b3214843e88145170a3bf41568bbf1e9622d20bfc2350bc63a7c7b5817f11622f4c787417f8bc63a7c7b58ed916060a540bf85991eb6093c5e1417f80ba178458287090fa23d2c2ba8b13177a2d8c5e18f8502820f9c5bd8b4d1eb2065477e8371166602c40bf4423862e28ec5e58f2301ee179c2df85b70b5214cc2118b9b173e3b642cc8521050e2e3c7a588b0884716fc2f38515047a3b843028ed9050e108c2cc85691786099c45844239166099c1368bbd16662f0c29380d100862be404c850908462eea76cc5e50bc6178476c460583a2017414a85e71ee6300476e82151162166432982870c0a0ab43338f39058a033c5c24ee180c2178c74f8c011dba16644598f0f01a23d9276ec26504ce3b745df4b8d81c213b40e54b03819a03245e98b06862f17942f0835b062e28ec79180f70bca178c2f085bf0b6e2c0c74f853b171a2e8c76cc2ad04c600ac2088ed7817a0d8a5c6c5e3171a02fc3044b8d8bc63a7c2f285e106c602f4208802b04c62ef42938ad4960717947888bbe862f28ec18b8bdd062e3cb479c80bf0bc6182620880291df10c5e03c8a3b1e7a2f2c79180f70bce178c2df85b706e216a42998b031efa3dec30481851802033c18b8e9f08722fea59dc5e31d3e10342108b3a9607178c5d68bb11d3e16645d5851f16052d0606780cd161928ee5e58f2301ee2e3476b8ed90a9a28ec0678ee106e2182251dc0f71db215347c18ed7171a10d403d8bcb052a3c8c18b8183030a3bc4134860906e2179c2df85b70b5214cc51d82bd1606148476d8b409477178451c8a3b0ae22902778c1d50bca178412a865f0c0a199c77882c28c13179c2df85b70b5214cc7bd8b88862f017414a85e50bc23c4c05582670c5218b430286090cce195c7a08ec1062e0d6c1b2831f059215c44a0c30312813b667c18ed7171a017407b843500f62f2c14a8f751dba3c5c76c8b7b030a02ac31686090cae3e14589823517862e3c29081d104293e1602e8185015618b430486570c521814309814500d600145e1852104293b6607b8bcb00f610d45c68ed71f063dd478b8ed91dba3c8c2f385bf0b6e065477e83710162071476d817916662d341368b8f046a16a42998bc31626166429081410fa13c5e76e80c3019a03245898b3300c23d9276ccedd1e2e061476c8b7a9e2f017414a8f171d9d3dd67c18ed7171a017407b843500f62f2c14a85e704ca3c3c7ba8287046a2f0c5898599019a3b3c0c181851db62dea7c1cb8d01ee3cf45e58f230bca3e0c7888b629f0715347be4f818cc23dfe33482c49efb179c2df85b70b5214cc5b98f7b8b3214845814ed79e7a2d9c7968f39017e06542f285e106b63dec0c685e30bc23b5c5ef4f7b9e7a3cb479c82ad0bca17841ad8365032a03dc21a8bcb176e3cdc76d8b36965f099c5974f79808a39fa5c6cf23171a2e9a7bbc03300d53d1e2f185e1031a2ebc76bcf471e052e3679185e50bc22e3476b8b78971b03dc7918bcb1e7a3dd45d1854d16c2016c21a807b052a179c06781850b522ec42cc8ecf04ce2e3411a8b11028a1f527bac5e51e213ce62f285e11e713dce5d6852717ed3dc635286209d9f3b3c1624f6f81923db65e98b309ed7149c2908bfa9ed301e402e81d51e82095432a8f678d4a19827b2c04300e93c9e79386569ec7070c1be4f6180ba3d027a5c5e51e962c0a45acbad163e3d040668e9a9163178445888b50ad622ca7afc6290d46187a7aec04301293d6e2f285e113ea15ac4f84f598062184403782150c260054302867d07952f4e21e8bd29eaf10d421c8bf68c23194c32d86050c22184c3428f249eab18b40554f53815618a431686050c12184c3408f259e4a01ba7a8c0ab079618b47a7c6a10d013d3632d86910d093d260e782629e83075410a4f3d833e3cee031813c97a7) (ReplayFast.packedGroup 6 0x864006851d01561654360c43b1d8915b631d829d014209240c88183017a02ec02c85e10db23d1c3608f4b05b216444de8b8b0ad215b4793cf2704313d2e2f085e512ae0bcc42b824f16f53d1e0c880bd017617842f78f398cbe2e2a31dc0a1033606440c180591e262e04065814500d6184c351863b0265273e2f185e10bca26ac19e894c8db319040c18059028a04ca361c18300b2178c2f28145025e06c40728f3881430284124819103363b4c02c85e10bca2d745b480cb053a3d1c1bd8f3706ce22e436183450db122e6769819116ba066c5b48367033a2dc451d8183017617842f280ab1da218a413286a305e6199c5b182c9049e165c45c89ce9e8f3b4c0ce8b711476066c5b4829d03222d740658249030602f405d80590bc617842f28b39015618a4351861f1e8e2cac0188f4b139a2d14078816d02e20214041841304ca10341798b6f16c6153432f8b749e973b4c7a38b2b006206745b88a3b03362da414e819116ba032c0c1805901762ce478c4eff9dfe18a27a3ced3033a2dc451d819b16d20a740c88b5d0196060c02c80bb167202ac31486a30c263c445a28033029601aa59cc07900ee2d8c78b8b2a9477178c219843716de3a7c5b640a18322066c05d80590bc6179418c8f131702032c0a2806b0c26185435186a50c5218ec3108a3b01420a4414b8bc917720bcc78b826304ca2ce401380831e7305c40b64a3b833606445c081450306016451d8b5301ce04c251dc19b03222e04065819d17d6060c05e80590bc6179478880f1167205b403b8171015610cc21b8a3b17d13cde5e4831916c93c1e00b80ab1e0e181a13ac1d904e93cb605f84669e47018c0d081388cf31a8433c4f2183b20a22343c6750d0d3c5e2f2827704bd3c3e7af80aa9dbf18ac055432f819603145bc832f16613a5e0738ed316c109d62f2827504c127360a089cc948318240d84a3f80b20314041806d0c0a188a129c07904a528e675e80f1030127e619e836893ef0a8c13149f18bca26ea4f6c6310c4e02ac219843714762e124f4c059019606140d8812f1486192a4e6c14b16b9199633286910c4d26ee0ef82ab04c51e9e3d38107021a206a3d3c7a7021e1c724a0c6910c1d22e676985e1017a06742c88b710bde2dd242ec01b008606040b6465f8b4a164231ac63101550d7e7698b6885a304fc18242cb85da0c12124c5e30bc2179412482cb1d963b4c1688bc916d2016c1af8b81019e061442e80bb017a06745f5865f1772098c76f802b175210441488be900f610cc76785970b2218d45f7465f819e178403c828f0cbe2fbc2c885950b2e14747678f69086e2ea42978be68cbf10ec32f485d9da60b445b4835f1702061402d8bc90bc617940b7816b004e008401480f1030222e45dc885d12822fbc32f842f086a10445f4465f851e01e4067865e9283110c06b80c090bb2f245dc828f00f2033c2f185e1017e10445f4885d05662ea47b481d50a3a09542c586610b2e3dfa42ecbc917720a3c03c80cf10ba2fba45cced316d20614067805b0bc617941798263012602fc14682af081a2fbc5f4807b10bb10d432fcecf0c6b16645f6435f85a23b4c5b4805b1792178c2f085e5032205bc0b58edb004e00a4078817116722d4c03b80c90072020c310861f0d4a1a8c315865f06be098c05f828d055e10445f78be9086a02ac73d818d17d50d7e59c807717922ee4147825503aa074c5d48b95044e2f5a168c35f05a20c941bb435f86ca17941af863513f11b2e32f8e9705851b26176833085a3179416846178bc2179442e88b9067a21b2168c35f13990b2e1248ecb05a21784165835f05aa22e41a2885486bf17841af833b068a29021afc5e113760cf44b442cb8c2e0adc5f683690b7e08c42f38515064a08ac2db85e110da28cc16c82cb147e14f41af8a388c2f0b442f0861705aa22e436488548c2f0b442f0861712d22904364c34517ad185e16885e117ae0cf419d89ba85a317944fc885d05b20b5416589cd05a23c5c2f289f713f216fc2db85e10bce08ac118851512aa27b41a18bed0a7a27c41afc5330a6e11342c842d18bca17840cd835e84933b2c30b824913f21794364895505a23c3c4e642d18bca1b2c2f189e313f20de416882e1032205ac06081c313d212ec2208bde8d930adc4fc85e512aa1b24366c34306d1185e12489f90bca3b2c30b8bc90d9a18d44e646cd84ca0bcc5da8ed316ca2f2479085e506f625540c889410632089c5d246179e42179430b86c9864a273230bcf2113f2179430b86358686255230bc2bb057209941798ed30bca1b343648b69177218d4133826917522e5459c81d5046a3c4412b8b1916a6198c78981410d42185c0354f2193f217941bb89cd1e2f2554787c34317ad232e0e1837a8c6b089c1158b9504ce2f22179c5e504c2097c01380bb1d79092612483390c6a0cc417882ed05e60cf44658f0f12d1232e2f185c30bca25a446583790622064431bc0f102dd18d619483390bc2266c1a2833b148218d41928636928309141ba8edb0e122cd41358b908c6f0de40c88edb166e09ac5c946358b6e176c0f485e1063e2502197c1911db50bce2f089ba84930cb419782f305e20bb412486371d96099458c8ed316d23c8459c80d11eba3c440bd8b53170204fc7698b6901a23d740bd8b81030a3c445a9805b025e))) (q (q (ReplayFast.packedGroup 6 0xa4c5dc49e983aa258236cc0bb0bca073c0ea86d893cf178c219843717d23a7c5f349cf939e0a7c1508ba8939f2ecc14e8bee938b3cd45ff49619dc6085236cc26316f519f62f185e10bca273c19d834313cd15b62f185e10bca258451383451389092e02c824a865f1814335407380b201ca125c03500d5028e0a280cb05223d1a050c183017a02ec2f185e5033606740c880a10ada028c125832f17522ebc5bc8a3b160a2e8c179826304ca009c015816d082205c45d6807b0cfa0d9c5d286d91e2e1a6c5988625010519f60a28a3b065e06c44f4864d1d2e1a6c5a586251e22020c598424b8322066c05e80bb0bc617842f389f10cfa27341258433087610dc7628b030b2a16442978bfb17062f9c5fb85a5081a2cec5e9841d06f60a245e68bf106ce09a41f68860939b01e403b807b0d872ccc5e98bbe849727c4051856d0322066c0c1805904962ee45bd80cb028a2734055862d0d861a840018f32939b27c405e80bb0bc20a841498bc50cbe2ed2361c56d032227c45bd814501962cb2125c56d0322066c769818300b2178c2f286c3049627340a28b7f170228fc5a38299006203c4055816d0c5205c4351861f010609a45b5424b8d86028c2b6819b0306016412580031e2604bc14c8f2a84971b0c051856d030601642f185e5049605b40728ef28d87064403480cb168203143618b7c84970644034824b13da066c1258b3903062cfe02c8f1896730a641478bc88497066c0c180bd017601642f0824b0d862cb405582990536197c5f74b2d80b23bfa51fcb2d1e222d1a361c249032202f405d85e101962cb45e98b391709092e0b882490306016406286c304963c62361c0c5014615b40c180590106188c350863f026519f64f880a30ada06440ce819b030601645f58b871782032c03c82990cfa02ac314862d0d461a84323863f0d860d9c5ef822b17a119f64f8819d178201e42b68191170e051405e80bb0bc617842f28b6917fe3a7c2088bf900520e2421c816d17e6301c0b8803707c22f4c2c88b3f0b4a28fc1348bd0814715b40508191033a066c0c180bd017602d402c85e301462ebc5f58b8713e2032c0a28bc117be01e414c8227173a00d478d806b0c261a8c33e8b6917fe3a7c2088bf900560dfc1c4822317e614741f083cc96d302f405d85e1086210d45fc8c07067f14bc2ca40a38ada02840c8819b030602f405d80590bc61794051832f17522de40a2831714762c145d182f304c60994013802b02da10440b88bad00f60cfc352862101062cc478b8ba506ce0a4c768433f8c561924055833f03612c160508a3b062e15b40c88b79028a066c5d4832f0306016403c82991e3128ee018803316623c445a5463b80b200dc1f6806c862f178c18b40a38ada064405e80bb0bc617842f289f10c76028c219843b086e3b1458185950b2214bc5fb8bfb170610342088b3b028a10742d2802900622fc45e6816d07da09a40b88a3e8c7715b40c8819b00b218ec33e86a30c2628ec01a8b69160a2e025b4ca3b006a18ec33e86a30c2627c42b6819100b22da45bd8b0581962c125b9c2a117892da631d86810d4218b40c8818300b201a403c829916d202ac0658b4116d708ac5be4b398a9a3ce251dc63b0d021a8431681910336060c02c86bf044e28ec5ca8b7700f20a6459c4b6980b20a645bf8b39819602aa164c36705911afe2db85da8c7702f405d80b500b2178c31d86bf1672075c113822317ba147474f841117c22f6c1bf83e707952ce605e805900d2178c5cd8e9f08222e641bf8389172e0f2251dc9f1176e089c5c746bf80b2066c31d8b3913e202f42f18a3b177e2c0c20886bf17852ce605e80bb016a178c5f48e9f08222f9c015837f1d32088a51dc0790c7615b40c88183017a01642f182991e362e1474f841117122e0c35fc37f07ce0f2231dc9f10ada09240c8819b030601ec31d854d17722dec1508bb7044e3c6c5c7463b80b218ec35f851d1e8628ec2978b99044e2f6a51dcba1044e2f8a35fc0bd017602d42f082230b2a075c5d0463b80f627c42b681910336060c05e80bb0bc21afc2ca807b13e2016428e8f430a5e2f9c5c1863b17791afe5f78b8b178a18ee14c8f1a8adb02841248191033a066c769818300b22d845ae8b6916e227c40658a3b16c601e414c80ab0c5218b435186a10c261a0431d8b6f0a9a15b45ba463b817a02ec05a80590bc63a7c2088b6d00560dfc1c4822316d614741f083ca8adb02f405d80590bc21654297851d16da2dcc1f38f24814306440ce819b1da6060c05d8059014215b45ae8b6916e2032c14e8a3b0c762ce4055862d0d42195c05d85e51d82084c7a48b628c773b4c0cd856d16d20a740c88b5d01960284124805906f62d941b386bf117115b60c880690ada18ec4f6c0cb16822df231dc0a1032206747698183017a01642f185e50c760a747a389cd028a2d1c5c38f1101e22cb40b6807702e23d2c32d869113d93d2e05d85e51d82084c7a48b7a9e8f016479886910cb6084c00880051de515b60508191033a060c05d80590bca18ec14e8f470ada2e1c0a28f310d22196c76082131e922f02798c0590c36190c7984f478c760a740508191030602ec02c80cb018a2cb47888f17168e2dec0a080e71d823bd4097456d8c760a740508183017a02ec02c85e10ada1a6c31786590426) (ReplayFast.packedGroup 6 0x3b4c02c80ab0c5218b435186a10c2618fc78b88b30cae28ec5b08f271695195e03d8059015618b435086570c521a8c333861f04ca09241628ed10ad219f44b0821907ea00140e88319010e2d7c13c8b2a916701645b28b4f11662e923bbc5e30bca02840b780f101ca3b4c5bd87768a770c5c32082490a7627c47698b391e722dac4ab4b0386ce06c24abc5e30bca02840b780f101ca3b4c1e28b3b049201644ab807b015618b4350863f13d22c0c2a68b8716b52c0e02c8b87169927a65c58b7492af01645df8b6f16ae01e40a08efa8a7714ec7798441172d14ee3208317139e178c2f280a102de03c407280271da62ce42f088b509ae0c5c4e786411da62ce42f185e5014205bc07280f1078a2cec02c853b015618b4350863f168a0c5c32089cf1da614ec2f185e5014205bc0728b39078a2cec4ab89e905e60994581453b8b6e0f142df853b00f6300c7b986fa96070f142db85bf0a7601645fe8ed11d9e149c7ad833b1dc527a65e78f3716ca01ec0bf49579da62ce41e28b3b00b2255c5e08b4300f227a245ac5e5017e098c45a43178142178c2f28443062e01941598f0302de03040788c06862f110c5cb84430142178c2f084d70c82110c76980a11e062ce42f185e502de00840788b9d055e2f4402c8b03174628ec5b08b4b175e01e40a083171e312c0e320844316063b4c0508f031672178c2f2816f004203c45ce82af00522f4477f8b5507b62ecc0ea807900b214745c78f410866196c5b88b590d220c640a08f30973b028476e4b5596da2e745aa4eff969a2e745b14ee9895616d2581c4430142178c2f28f0302de00840788b0305663b760608c0781c22f1606b81809607110c7698b970c822ce42f185e5014205bc0788bd116060abc4ab8bbd975a2ece5b78b57173b0c640a08f46972f02842f185e109ae3bca59cc0a10196033479f8b9c92af0e14218807b17a2178c2f280a102de03c40728ed300b202ac314862b0c5a1a8c35286a10c26181c31f865712ae2ce45a2cb61170e2d2a59cc5e30bca02840b780f101ca3b4c02c81d5002e00cc5a283191d81255e2f185e5014205bc0788ed3169a2d8c4ab8ba296070f1476e49ed967227b45da4957828215d2320c2490142178c2f2865f0c8203dc0b7802912ae15344decbb717d1255e3208eff05462ee2320c0a1172e19041528bbc8c832e5c05085e30bca1904208802902dd1906792865f139e2e5c05085e30bc22ef426b86408eef01645ba8bc51766062c18c8ee91e2d190615185e30bca02840b780f101ca3b4c12480590bc23bcc5a18b7b16061ddc5d68b6f16ae07542f783190282255c097824f0c82215c34d82cf0cb226f42b4821a96f7178c2f280a102de03c40728ed30492016403d84350a9a2e8c5a68b6302820c6409786410d3618bc05580cb018a2dec76d8b3296873bcc2f185e5014205bc07880e51da601645e28c071e2e01e436086410d3618bc5a180aa9e4b2e5c05085e30bc2135c5cb80a10bc63c9420880291d793c962db865f0b7e0f1429d89cf172e092405085e116763b4c5de82a3178201e45fe854d1ee63ccc5ff4bfd8bc61794050816f01ca3b4c7798b7517660c640bf8b43819603145a14bbd8bc617947924b978492028405f8bbd13e23ca45cb8bfc9e5302fc05c865f0bc61794050816f004e088c2df85b7078a14c25fbc07902fd2ef622080bf049202842f185e51e522ff40b7802704c62e5e5de854d172e10fc5fb4f29817e02845cb8f289e6717bc56c4f299de6197c4e780bf049202842f185e51da605bc01380e501e2098c45a80cb018a2f045a1854d170a3b6c59e4bc18b6e16fc1e2853b17823cd479948b5885e092402c88b500f202ac31686a10c7e3c5c2a68bad16de22cc5ab4f1780b22dd45ad88b3176522d621780bf00b201a478b8ba316c601ec18c80ab1e5222d279cc18b16ea2dbc5c5c54d16c522ce18c88b296872e2c76d8b429e6b2f142938ba29e6717845e28ba316c617bc18c89b89e4b3c0c0b7802101e23c940604f2b80663c9e0a0806a9e4b035406f81809e373c24309465f8886197a77fc0a10bc6179477f8bb89e2f02842f185e5177e3bfe7a2816e9de7062c0c78ed316e12f8e15a844317c5301629b89e097ab135c5f5456d8cfa15b24e2c3670ad91dde2f189c489a702842f185e101ee301c2698e7b09ce0dec5c58c0506ce05443bb48bb91762f525fec443087e2ff25dec43f17792dce1c28b729dc73c9c0554ec5852e3b02761c0e31d2d197e2f082a90cbd3a6633f86898d4a1a2274bc2a301812fee02c80ab0c521a8c309806f000a258216fc2df01812fe606f81c68d0302ac314862d0d461a84309868100da001c1e44bf38bc617845f8ce7b17012fbe2f1841097c73b0c0604be180ca0a94060433f85660cfa5c7c059171d27a67b989e897bf110426b4bdb86323d1a5e8c293053a2e925e6c31902fd2f0e1518f16972f178c21e80e3172e104207bc0f717dd2ede21e8410974318143314b69819a10c45b44b9d819a031459a4b99819a10dc2918b68972f00940604b8f8a3a2582319c63301550d262f78348971302ac31486a30c2601ba5c3c14102612e0e02c814502612dce2a6840296d70a645b9433f8bc20cfa5b4c3e700b23d4a59dcf5717fa10c46014b318c5202aa582c85910e20d1442249ed9672)) (q (ReplayFast.packedGroup 6 0x189e0a881b28c43290403546178326018c76a460f81de04ee031813a8aeb03342ba413780c604da2a7c293019e0d9c161413d80c6064c09e43f78cd219821edc4ed08cd0d7e0cb84e9038d0cfe03383da84eb290c3384249832e1352055c6910ce501d603a80ab17b90856760824f17e902ae055807517ad02ae05581911e0605e476d807b1da601d4124827506ee153c2b683f907ea08544f889ed16ce016c0c5833f04521c245c98b51166e00fc0648518867f09d403a8bc6842b3b4c03a824904ea0ddc055854f03223b6c2f389cf07ee28ea055c07517ae09d403a8b0f00f609241bb856d07f202ac4f8822913da08544f68bc716fe062c02d80cf06ce3c7c768421580f63b4c5ae8b650c2e0d9c19f40ab9da601d4124827506ee15b41fc8b0f00f617944e289cf17a219f430782150176060c1af8bc70c422dfc78585e5019e0d9c76880ab128a18b412786a1169a18fc58b46218bce3c441fbc95508590d7e7698b5d16ca033c45c421590ba01842f185e51e0605bc0788947030101d613a8ed3014201d458f8be9179e2dbc117823517a2016c5d68b9b06320744109865b0d22189c10a81911db63c0c59e8171065301dc064826d0076020a10ac27500ea028458f822f175a08d45cd81d117d22f447698b6f00b60c6410986530d46199c5e782490bca0dec5c280cf06ce2514161824f04ca0bcc5df40758bc617941948061045e08d410a819101b205bc00d8074842b3b4c4e2832900f61784307835f17522e045e48bed172a061414880cf03a2085475e80bb017a06745f589e712c21474290859501ed08560e8829100f6092401480e501e22d4c01f862112c208541fb86d68c4314742918e7917cd183e1bd8ed3138a0ca403d824917a215b41fc83fb07ea185c0c5862f017602bc3108b7d16f22ddc18c86d91e96196c34886310c1e02ac0648a3f01ce2c42310c18b17a23b4c4e288591e221884067836701563b4431482650d460bcc7ae864702e218aa42cc985116a21641b387091da1216659a8b91176a09ac01d85188c5f3b4c4e28bd10c2e178c2f2816f01ca03c43178b7916ee2d1c18c81d1007e084c36bc0171282196a317c5e30bca05bc0788f0302e2062c5e88ed3138a1884067836701563b4431482650d460bcc323862b836204fc5a48267169918864e28ba5169e2e4479b81d11dee2c5a30bced316ba2d945af8187019e0d9c768826504ce0bcc5b1432980f6092476980a116322c54585854f0526016c0c5837b16822c34194836705e609944ab8ed08a9f01ec0c88f0302f205c476d8ed30142178c2f08b15161622c45838b090526016c0c580390a9e020c31086a50c5602ac2198e7b1645153e050826504d20bcc589433f93e2017c36b8b6d067e27a2194c07b1da6028458a8b4116162c3402d818b06ce0ca458480e7027e153c0ce8b2308663bea2a7c0a11da62c2c02d807b0bc6178478181710362193434d862f015610bc21984d716450ca60508b13162a178c2f085e70bca3c440788b0705123af4134861710ce067443888590a9e0ca45914b1781ce04fc0974275814209d4115822d162d2cae0ce85ec962300fc00b427589a609d24fbc02900360f02269c2490322178c2f2816f004e27dc2698b0f0036008406f807489a708dc26949f78bca27da51dca3b0ad9273e4e78b66961f028458b44d381422c7c589854d0cbe2c9a13ac0a104ea134a33ec67d0ad909d613a80db039a217602285e30bca217233ec3f516ce273c33e4a3b87ea19f24e7c319174d19f633e895a938b016c02e8b6084eb092476980a10bc617842f28b11163e2c34585805d053a01ec0c383190cbe2c9c21a854d16260bcc13a8bc30546098c1328b0f160e009c063803b0a323af41fa819d135617bc5914137832604da4dec1930181261606780c716690cfe226833e92af0fe44e24955809239da33ec5e10cfa0cf44c2494781a201d245dc05d042922d62f385e51e1a097a459c0431cfd1dde31780aa8d83010c73b467d8bc617944aa894d07ea251a32bc0e30c8310fc06045ed81c614ee22080c08a333c3c04344d389a62c62194c5ed06523ba2269c23717ad0c5e16980c081430c5c77885e501423bac18b435d854e0d8a18bc0a10bc6179418b816f005226f418b835f0bc61794050816f01e22d4c0a0864116723c4c12485e100f60d745d489f1177227b42a680f709a62cfc0c6818517e22faa269c42f08620cfc5f3435d862e0d7c1ae818d030a2fcc5f5435d8c820c5c5e4835f0bc61794050816f01e22d4c0a08b390aea184c3518629052201ec02c85e1015610bc2198bd4862f0c5c2f180a10bca05bc0148bb6862f092418b835d13e23b4c79c831706ba27c42f185e5014205bc078864116723b4c5b580590bc2134c5b78b57177e00cc0a08079165a02ac21786c109ae2ffa269c31706ba27c42f185e5014205bc078864116723b4c5b580590bc201ec26980ab085e10cc21a851889a709244f889e900b218a4351861309a615347958b4c89a718a4351861300b23cac5ad435d8a7602842f185e11da6134c0c58ef306ba2db2269c641062e273c2f185e5014205bc0788b391da62ef418b89cf0c823b4c59c85e30bca02840b7802701ca03c445a82490eee195c45d8433086a0fe4269465785e601ec2f185e5014205bc07880e51672) (ReplayFast.packedGroup 6 0x144a7b6c4f30a153dae17c811906253da62b484f90aa13d961a1836a9c5b38b464583e11c653d7e62f8de907c237aa7aecde11bda15346fa4f5b83fe0a127acc1ff06292de65bc806e9eaf384467d82691c3522e62ea88b885e30bc47a9c34503cd33961368ce49e9b0d8c1bb4f4b8ba2176a7a4c5d30bb53d1e2ac85e89e8b04341824f4385d6041c1824f4185d60c1279fc4f50a193ce624e8f34974b10c45d24f3784660df279ac46d09053cce0278098865715cc75f41e7849e0caa0f2c1e503ce172a201c431070a0f4474c84029e6310d41c2852707a13cae03d84330d313ca614e818f1ea93c9e06a827701313c960cd833502cd3c7e06f8f17832a0302789c44d07b12d5667d80391a65011e02381cc8dd713d428746e180aa2d5236dc6e10db60e9437546e1874e0e843704f11857a0da25cbcb9707913c3e664814919653c365d083ce9e17099c1294f058a9a2c62781c05102512c960208b249dff0ab40604efb885202642ae84649def03f40b74ef380b63bea776c26903aa094a775c1d304d6094a1fbc28f05860fdc1294ee9851e074c13382549dc710e428f83ca9dbb066479d43c3888a0f0a76dc19b066a0ab41ac4ed58672091419b428185023b2606a80989c2b093c2b58e149d8b024c0c04ec196c20df275cc4f30a193aa616a837c9d370c8c1884e8f864a177a745c1ff061d04ae0788166824f04ac00d81269d0b15ac2f94e7d8b8a144a73dc46f091d0f0e1c7833e87770eec00f83c29cef035c04c4e738bb216e428a4e6d85d60c0a732c46f09290c7617583430639301e2b585549807070c1bc4bff89fe00b25fec4bb095d2fd6171837c97e706bc2724bf1823a12525f4c4ff09fa00b25f3c46f096d2f8e2dd84b685bf0b3c16f4bdd8b0a160c5df41c18b0a03020ddc1c1037603025eac11f06252f4615e8270979f0ce41b54bc983b209725e3c07b00f22ef25e1c2d506ed2f062208bbf88ba03025dec4f50aad2ee623684b0976b0ab419a8ec8976701743428f4f1dce3d5400688ba975f01ec21a8698975b013c04b4ba99ee219fa5d2c38507ce2e8e1e58ba19e3601ba5cec19701c214ea350c05b0d423a3c09a4b9b82e6020a1a3c037019a0fb403740ab85260d9c31a80ab068d2e6601b83e107962e5e78d806c972b010c04b4b93855216945c8c4430b1d2e3e2b1842c971712cc7354b87816602c42c84b5781062d5c0d94b8581fa0bd40b34b8383160c640974b8182ce05ac07f84b69633099c0e98b1896ff02fc2314b7d8952133a5bdc44109a9034e06982810bd10e4e1c983910b952de677688ba96ef0e341de4b1d85022c725bac5830bf52dce78e8f0496e30dbc1ac49bd80c626f25b7c5a505cd2db6062803100d52dae05f846096d3169c2f44b6783460d625b2c55b0bd12d8e0ca81c496c30a9c0d185ec96a3068c5a84b5f87020f22316c19f00c618b25aec13916b700a41e94b59836602145abcf710c912d561c683c0965b113c5964b5388960cfa5a8c2b51d092d3e22583d8969b18e431146098c1206ca5a5c3871693112c1e94b2d8bf22cb25a3c43f16712d1605880af06b12d0e0988e8d002d2cfe21f846096770bc41964b39870e0f4a59bc02b077d2cd614885210b323a6c45d4b318d323c12596c2b50b252c9e013820a964b11fc0894b2196420d62591c1db04152c8615a85fa963f02fc1ac4b1d8852026258dc44d01812c661478f8104a92c5e2fc84d4962b17e415a83609627009c07c831104152c467548512961b18140354b0b81ae109c04c4b09870e0f02583c04b1483035c04a4a3f80d6184c78e869c8cc72e84035462b80f2099c0e9862a871b0e341c585ca85070a0c2f4465183e619443314a3b81c211824f6c3a1090127a632c8e8d0269279e10c89cf9e9a0f2a10ac05d042918ae147862a8a3301dc28c496180ba25824c2c05d1dc5255e02281cc928f01ec5b4494585222e62308c05f0c210b2614982c88d4b01ec5b946a3832a2f8a350c4331e851a7e0c28b168caf019c32b469d830a2e0a051c18501451a6e14b8f6880df0164037406b80b201aa038c05900e101b602c806c84270174109408780ee021a044c0770111095603c8254879b017c1e643cb80be0f2a041c07701050ffe03d83fe8793017c1e443d180be0f421e7c05f079d085e02e82168437017410d421980ba086209ac05b026904c602d81308267016c099412f80b604ba1fec07b07f9100603d8400810b01dc042425780f2095a201c07b08051a5635086948ca31a8432846398d4218e234cc6a3166119d633a869e8d2f19d434c46938cea1a4a33dc6750cf51a46348869c8d1f1a4434b46778d361a3a326c69b0c99181e35286068c9f1a9433b460b8d4a193a00bc60b002d181e30380168c43032c02c86209283017476248b98bc23ae2458c0671ce521c60708e7c90bb0194736422380ca088a301c5e10c0518062f086008bfb17842fe45fb8bc217ea2ffc5e10bfd12de2f184b68273018c09c43378bca0cda1ebc06707ad0f6603383d890b3174c2ec4709871e3a2a36cc0491cfd1b5e0328e648d970284593467d81422c8a339c0a1164119c60508b1e8cd3028458e466781422c6a330c0a11629196e0508b0c8ca70284585463f81422c22318c0a1163118be0508b248c5b0ad476c462b8d960952314c55f0bd1)))) (q (q (ReplayFast.packedGroup 6 0x307c60984270842326465080410706316c12e8c7098b701e40ea8606983f00e45a6c0c701091bde03380610cd23ec403080670dee13b465146f780c2019c0318c350c7f050c35445258bb20c362dd8490857f00e40638b4c81d70ecc73e8494814302841078fb0814302841868d7700ce018407582bf09da312215fc061057e13b462342bf80c20f7c2768c5081d70284186806700c203ac69d8c8281d718fc050830d0a4a019c03080eb1932329c03380610cd20afc319cc130a3318bc2f442bf80c2019c3348189018e00f42f480b700ce018401185190b4e15742d18fc118f209746548ca1052231c421d8521057d146605c80b7015a019c03080570046118c2098563083e09746508c7108660a5c28c826904d631e41188c5a81d735dc25280ea8c5f02e405684291f4a118a075c30d014218bc03086f7183e0f7c319842901d6302237bc02100323eaa319c0b9015a118c2ac86f68c5f17a4107c0b500423af2075c30d0142018464f80c700ee149418680a10c7e0624619843700c2015c1c0803d0c5e08c463e82910c6603ac343820e8c5f00f40638437031202e405b80ad00ca018402b80230c5e08f462e8b690bd2118c209856304ba31cc14b826b0a3130ce031806118660f7c61d463f81420c34033806500c2318c63083df18d1028631f80a10bd134de18c80a28c130514304806a8c7f34dc1f6863f1aee019c0318d7b1b5e3e846dc4e2f84da021a6d7c4ed1f5d34de0508fb100ce0c3431f8e291aee34dc0108019094a3eaa69ec5591edd18fe6bb8d3d09da1aa41f383e1061a18fc0a28db09a7b02847d8463f80c635d2186ce2f1aee009401080190c7e123469e83c102520c3428a85bf1b5d083e1e88011041e05fa31fc0610c7e377a7e7c24f1ccd396e2b883431d7d345e0a28d169c5f22dc0308b0f0bd11a4e3228693097d35de71780a107de0f841f383e51f9d0fbe717806700c6396c6bb83ef1af5396e71780a100ce1aa40a48e5a9fa7033414886991de6184c001806a9c5f019c0308e2f194619cc65683df1bbe326a717c0611c5e22dc7e183e30c5e17a27e1c06700c23bf633485e89cab0f8c1f48c989c9f02e405b802517de3bf403a4d4387ce0f946a14c219842393c1f78e5298430fac610452987c20f9c1f28e548a4b14942948fd31f853f5e0ea89609fa70f941f383e101423f3e2f488b71ca93f0e29285290142019c7e18e5b9cb60fb46ef8e4e9ec30a5c7b04fc38a520fbc1f580a100ce394c6efc5e9116f02e405684251f86118a294c5250a5202e4056806700c2377c2318fcf1fa60f8c1f48c991f8622dc2f44fd39f9e3f4c45b80ad0172118c7eacfc30bd13f4e03380611fa3329c1ee8c9e9f9f02b405c8463116e01840338ca30bd232b47e183df19353e9600c8e771ca315742f44ddf8a4a019c0308ddf1ca23e6e6518c9b07be32b2728cddf1c5f019c0308e2f19320fa46534e2f80c20f741f18c9e9bbf149429488b7193b10942f448b7817202d445b452980ce01846558ca507c632c2292cfa50a52019c030802500321494273867d194a32c41ef8f9b193936be2f48d3d891a36ba37bc6db0dce0e8c37b45259f4a14941f683e100ce139c72e45259f4a149429484e71a7936be01280190782157c1de4d3d8142009400c8d3d1f3613b46d74d3d9a7a019c03180210032032c7e88e511c5e35e424681850252049418681711f9e377a7e8c3e71fa2123472b4fd19cae02846b9c025003235ca7e7c609049534f60508025003234f47cdc48d1ae70f0431483bc9a7b018c27384ed1ae605146d74d3b99120f7c6404c2187da396a294c52900c2019c6108d3d1a7e0fbc69d84e71f4914a6030863f0a520f9c1f28d431a8a139c7d8452980c2309c7d2806100c630542758c170a52139c6124529828e1aa2292c4d91f4903b627d851481d70a4402b8edf1f36181c294852501d603b42da4539853a2f6a29ac5390b7214d27e6cd63028a36627e5c00f07a13f2670782691c312d360b98b4c9f8f019c0318d4d0282345a7e2c1d11f353f0e01280190ab615641df4fa38baa3e8a7e0c0b9004a3ef27dfc38507f92d360428b4d02253ef62ad840a974700540028ba29f7715642894fb985ba0df268ac06300c234527dbc5610bd13ed6086848697330e045cc4fb38b9a15c42f84fa5817202d47d284d51f6534566868d15183a018c0308d49827e30ba68ac0631a1a01846214d0d9a2a05140a58d0c9a2b34540a08d4893d327a410d4fb380c219f47d8cfaf0bd136760a28d9c9f5f02e405684670ab611827d6c41f0bd13eae19181289f530d0c2fa4fa78032008c2af85630415138e0d784e29f4b02b42f080b908ce2d942304fa380ce01942be85389f4305143544f9f8ac2146a7cec4fb0a6d3e6e14889608c23184445d4f9987020f741e44f9783a23e5614f88ba8927007c012802b1cd2124a7c9c44d067d3e4605e80b303953e3e259816e8693063c15083489f1b0e5c2e54f8b852e086a7c4c1df04b93e1e0be812a8d37062c09a42bf80f615340ea896111761a6c32e82bf0cea15ea31bc63703013e16224839708153e0e7c18f850e32043440b4f85820e043c3d14f838e961fc408489129f0317442ec4f7f8bca17a27bec57d1ef717542fd4f77874a3dd627a850a9ee7065477f447d8b5e11f42874f6f89f6) (q (ReplayFast.packedGroup 6 0x3ca60f7884c8aa317442fd85670aa13c960408f1f87e2106277dc30305d625f2776c2eb1d453bae0f78e6c9d7f0e9c5de841b04d61bd2753c3951f192a366d78a8c95232a4473ec1ef06112e5e5cb86b48ca313e42b9855080ff2ef41d38ee50536106c37a808100fe074c3288eea926f020420c490d907e24dc48683a70102106a727c04d012d369616c8da49c5f043c242c3050b6612126efc5731dc936be42c8499169911161c7844508153696101828684e709cc2ff4d89887a119a6bdc1ab034e1efa6bbc1a909c92e8e5d188069ae702f41b0471d83561c726b3c01f0712359a5f8c3b517e1359e24a8d3b81e2048a367c0190d9d3456013802904c602fc2084c9b817602f464d4d05804e05ba18dc3390635335e2d98302994f173c651c3430be53286014801f02511ade35b8556972f0e5c5cb4c9b84c600ac2084c9981c2119a5cbc3890a252ace1a78b96955b2ab45594c85894e177a63ec5d30a6131e611a823705152ab62b88aac955f15ac2b98aae98e7043c0868720971712745c54c718ad615cc49e4c618ba22dd262ec10f021a1c3a62dc0bb039530d62b48ab09867043c7a04c2f8ae23afa610c1910181307e0f483089827043c1844c078406146a5e3c3a50dd52e8e0d487789737150c7bb4b978c0217fc2ea86f8972b17442ff4b8b89361e1a5c1c5e30bd12d5e16b828a969b120c2d983048d730e9435c4b1d818e2d5a589c0ef16252c5602e8f288c4f032c31346a1831a1a82586c0dd12ad1c1e01d8e2e8a5314a46104705831a04d2381c0d71df51bce1538f1e8de300e45cd42c9819e0b22352c4310d491a8e07086a28ddf00e45a646ed8a7a3ae236ac1a316291b4606b8b1c8d3f016c34f46c78bc617940b6802902d602f4208819b00e91b1617a83368d53067435446bd833a2e2a35bc5af09611ad621e840a8d5f113c15780c08aab00ac11142738b7a0cda138c6bd04e609c2198c5db0a6614c42258b39044e145a139c07b00ee1062138c07b00ee01e413985610ab2157c37786f10d5e15546038f690aae159c37986fb0b6217542fe827106720af436881e70d8909ce139807700f21bb42b1855b0d6a1c143818271057a1b5403d80790aaa301c7b485570ace1c1c37d85b10baa17f4198834f0d8d09ce13986b70ac62c32139c07900ee07bc13946b7978e1ada586cbc70ddd1b16362834f0de529de2e98eb48d031a04000800f172d29d60a2853894e7033430848b787020f3237ec2670a9d1be622482af0b1d18465d186108def07547c546f5874e1baa374c6e914ea15a453b46e98ae215ac53946a981fe3e3a339c0d1172918be0ce812a8c3f172c1c6858d8a0600b22c5c1df1d4d15d60eb82228173162c05f858c81430bac2da40578a4e3e5200cc057003202841f383e100c635d403180610ca6377a050c06300c2015c32980190bd222dc6194057814218bc05c861f014215d400c86a9027e1ba403080570ce60f7c623466388da120205cc61f0aea028433186a9028202e46b986e980c2393c32d40b9894a083c05c86f90ce6150c7ea86fc8ce7018402b8c50817302e4056866987661182331c0a1027e1aa231fc185019e3bca319c0cf18f918260c280cb0066182230fc0a10c3e18be0a086a88c3f028431f80610ce60284080861f1936125c37a83a1074a1ba431486f88c3f01843398dde8aeb028403086a90aea187c0a081431909187e2ba801900c6018461783e51acd15d603086a90142040468a8b0f00ad146630f808487df0614098c0e702610e760c6813080330fbc00c806700c219a402b4253857a0db202bcdaf0bd1006631980a100ce18bc6cd85751b22146403380631a9a039c0328d8902023f1c0198057004a006466b8077018a094c3318623010a104c1188d830496074430a86071dde0e740898dad08f60ef2331c06719ae03140808fc71619094e0338cd7018a018c6a680651b1204047e3803302e2094c6d2818b0a71094e01080b502ce0c9c0338f251b16094c13582311b05094e03280671b12075414b80c50cc6094a2bac0a100ce018c3178d4d01ce01946c481010c663f1c05a80210aea0a443098b2f1e3a2e0c6d286f702e2304c66b8f2502ce362c1938eec98270284319862f00ce1bdc0b880631a9a039c0808fc700ca36242ba86131e3a2e0c30d866f052203340568019012a09941b582c28def019c0318d4d01ce04047e380651b1215d430a8eef1ee20334019811308f61bdc6d683ed1b711bde033802500320ef42098427010a335a310c1850c411a9e0c280cb0c1118be03386330142052c0308669020217a437b862f03021a9a586c03316191bde03380a10c6614640b98fc3116e34041f68d048a33019c03086690a3118ce03380610cd202840318c3501ce1bdc624813f030a04c4521864b1826307c0638632983f1364030806700c630d40c2813f0cd206cc0b98632982701840338063186a028437b8c49030a039c09f81310c8619bc31e806100ce312405c80ad08c2119c2cb8c1f18b600e40208c13084e326262dc4131ee201840338063186a039c0328c6300ae2d3460984271932108462e8ca118e20e0c62d4c5d815a006404a826500ca019c0308c6304ee31e414880cf05892d360b98b4c983f104c7b8806100ce018c61a8c4901ce01946318101016e015c01181711d8a) (ReplayFast.packedGroup 6 0xdb40d681ed06720a4c1a08ead0ace3b941fc83fb1e0d21be0f782bd10de150c4b4486f9cda0db40d787588ef320fc20b8f7f0ab63bec3bc8a3510de3bac4b54779907e105c7bf8efb11ee28143bc896509420bac2728305034a0404214818091ef21940f783030b620bac286854312b120fe20b8f7f0ab63bec41f88e311ee24044bb875091ef238c47b883b1ffe1d2a47bc8e313f620da41fc83f05ea238608f8e9a91bf1284397483f82be105c7bf855b1df623dc46f88e1107e24e44809019125d20fe41f90050e9520fe4fd88310a8620fa4fdc2bd12d2150c7ee873e907f20fc4188f77107525a615e8f1106722a4475648f78ba20c8c25385dc91d70abc75648e191e639f43a148df91ba23ac47388e1173623b2439c4f50aa521b6756844f1729218e2ad806100ca02b47d382e704791fc60338b1a8ecb00ac23c474f86aa3ab415786c4882f404c20b47478fe21202398c1ef0605105e20b8efb0e62285c73e87b08e6328147c0849912da1e32395c53f1d71105e806841711fe1cac3988e7d0e6e3bac3b247319cfa1d3a395c8eb10da3bac4b44417a01a3bec20b887310c61cac1d187471cfa1bac0f7815f0e611d1e73e815f0e8d218e4718863110f0e8c37581ef02be219a439cefb201a105c439815f12e23bac43b487382be23da430ca0113fa2374430895908de07bc443441791be21cc20b872b8e5625de250896d835e256e26f84b9179e2e52439c8df10e60fd477285671ed212e45ff84df035e1e1a46fc96d11be105c431c8631dd6256a46fc8df082f0e8c20b496d895e27ea47fc97710fa3bac47f487390e625b477588f0a033126c80bc3a50cc540560868f40a027057c7e0455188f624742a88abb074e1bd424381ef021a1cc2808c1ef0de9403e1d386628e571e743a0872b1dd61d6a806c3231e95402e02581289d5717947554ffb9ff629327fecffd14b5402605e8460a00f127c47c433189f60cc2802c49d17e5400615e9000a0070c847a55001951a0da42b383391d593ffe15e8fdc8dcb00643724ffd893e1eba7fdc4a10f413fe600e802702513fde1928bf49fe303b47f885da9feb04345a6498185d60c143ba810d141d1e662538f808aa329f44c082eb060a04343cc44af87ea39bc25785af09721542574ce6d133d2846508856b15d13fce2b58ca69fe3015427d83bd070e089c29b4fef8b7a176a15dc2bd0b390ae615d82b90eed3fb61fa86509fd711b47378a849fd315ac2f84447888e102a7f3c4b909b93f9610f85369fc712e42ff4fe18ab203b27efc5590a353f760d7836c9fb712ec26e4fd9803a00ac1de4fd5809208f27e3c2090a353f0e17d83368dbf006436f4efb95563bea7e0c5d1069e3e3c756844f033a133a7d8c929097624727d7c08107310bf60ad802c85f70bec17e802c9f571ed41fa8796976f2edc2164fa5854609727d0c2af0bf93e5622785fc9d570cdc75585ca9f1f0d3c2ff4983934239bc4c14f8d8ad6173c2f84bfd87ea2ff2792c2270bb53c7e0d787b89df7359c22f4e7d89422fca6efc5ab095936be2dd84890bb1105e1fa84169acf15647bf4c138a6e14cc5dec44d07a52ba66538988956707bc736899a9557157c7bf4a918ace1672546c2bd0b3d29fe27d85168c3f179401682fb0c3d103e1c4840e88332acc20c4a49914a2ba477589a6931f0ecc49bc55f0a2524362ae8f7e915b0e2435a47ff85a608e203fc07f0ffd224625d8aba80ff01fc0af846f1ace209435a488f8b0214d415285a8910f0bac183c307110e143a446c4ff03f61452332c559172d07f627f81fd0a29021e3328086910f0e6c0808494910b11bc42ac05500a21252424c89103de39b44c7471395561c4c449483386c20cda412c55b1efd01fe03f87ff9efe156c04046918d221a123f8c3a7074a29223f2c3a709011e9e2b985cd0be11d4e21e845708191c4e0f78f3e872b04243a9431b8b7a171c2984081887a103203fcf7f0ab60e5403f8f7f0ab615740af8713063629fc40d889101021e9c0bb431b8e263dfc0af807f0636156440b855d0fbe07bc447431b8e263dfc0af807f0ab20fc43f2831b126e07bc2ad8efa8637156c22285590aba0fc44498bbd1dca2234122856718fa14d42e3820d10960cdc17585cf06351f963f8898a8e273dfc2ae855b02be01fc41a89050fda02042ad8f1f120901fe7bf855b00fe0e562f285d1172a31842fd840b1f0a0e5419985ca88330d3c139407f9efe0fc40af807f104a156c2ac855d159e2154486407f87e210643898ebf1efe15640af87e500fe1ffc3f8c2eb1f060c123f2c7131e4a10623eec68f0d091c4e20c807f1efe057c3ee85590ab620540f78309021a1c4a3eec07f08323dfc2ad85590fba304c08783f10ca22a323eec55b0ab2043c5484419883220cc7bf855d0ab6057c03f87dd021e3d0442444199efe15740af807f083215643f2810f1b5d10661f884190fe220ce1d383f1082d1fc62ad855d110a377c44344198ab215744578651115901fe7bf855b02be15641f8807f08323afc2ad89068833242c3f880810832242a03fc15f1efe15741f883270ab2156c3ec883b00fe20ca42ac10f1cfa21525ffc4991f0121560878f4110a9223e73687fa876f146c28a83b717fd22364468ddf111d3e2e1718376982707bc609431785ca0c5a7b4c5d10bf5))) (q (q (ReplayFast.packedGroup 6 0x12c45cd8a648b57295c55b86b90a86174c38985ab12350c4e18383130d672a6c80b8a60896329e41d28480862717945b283070d660c4c80b8a62882f21d44308a5e86271acc5cd83130ad62ee44ff8875082e155c284866286272e6c4408b9b08da281c24184b10202105c0f481ef0626240a359c5e516ca1acc54e46b99126218455846b3953e1aae2b588890aae150c52643078bca2d94183815f1d6a174c55f8ac10d5622542b588610aae150c53446ab9152218442345ab8642176a183c5e502be2d943598307114a2bcc4d38af106863c42183c5e516ca057c35986ab0b562b0c1838eeb194e15ac4534307909e26a40f7856b060d16ae4c985e516ca1acc35c85ab15862b041a18e848d7317945b2848302023a6c4978ff312611ace5138a251446219c2b585570a862802355c5e516ca057c5518aa514222a822a8c5d10d560d54359447986aa16142fe410b8ba21aaa05bc5d1016e042c23c84ad895a11b454d44ad8e8e2a6a23cc47908da12bc53d4479820617942f4856502ae154424086db095a12e423c4551895a12e423c8e6f0dcd042e05b815f0d72225455f81ef060213d4287810b0aa20e8c53e46b982be403448e447997ba17ea05bc5d1020611e405b815f0206056c2f285e9004a055c35583550d711aee23688888d730c044318848816f174405b447983860d3c1bd8157066e0a8c367825c816f02dc23c810302b6057c01286ab06aa1acc35d86b90cc51ace359810288f3040c23c81c3069e1b4e18f83788d9f008c42446b382ae212223cc8250e9e11e4011825d066e1ab619c80190dca1ab478886ce816f057c48e815f0206056c2e880b7004a0d3c355ceab0bf902de0af882508f2008c05b86b30da61bfc12e86aa90c314f42b4855688f3055c081874f109100960ab85bb08f2009442483551f420cda424c45908a203023d3c849122d1cc617487308f3317142388c128b1b14042c6451983de14623bcc5031fc91c061d684948b6707e4102802c8b3b15f47be8b610b5115be1d386f510fa121a2abcf3f0b3a099c43945198dd611fc18444bd921e12f40f78888897b39b44c344ab8b9e2b320f8c3a7074a292a081c1f102063bec56241f183e2040c56443fb8eee19dc25e4307882e3b920f8c15f09ea040c0f88fc107f612ac5668ab9112e265448f8a8503de173c17583f50b6a3afc2358307152912ae1fd81f11df60bd4190831102f23dfc1be82e30ac90fee081815f03e23f041fd8acd0bca2d9455c84f5132a247c56585cf05d615ac7c685b509563b921fdc5e516ca057c0f88fc102060bd4190831102f20de419c8acd132a2b2c2e78e8483e3040c44b810303e2247c0f78e6d132907c617a88e10206057c0f88ab91fd62a520f8c103112e040c1fd85e516ca28542d986c5048a104c27a81710f32155c4398acb04a615ac2b78e6317a2061c38081f1018e2ebc28c45b38bca2d9419c879887f7057c0ab83fb0672040c3bc88970f4e21840f78e6d060616cc4c14861925612bc48447a78bca2d9450a87999e222b2a3bcc15f02ae0fec19988e10f310fee5ca886d099d0fe624c85d882073bec1fc8acf1df60fe40af810315a60fec4488abb0bca2ff42f8856b150e2d9456843f987f21e9c0af8779156622723bcc5e510c21de45fe886f16ca220c43bceeb12fd21be44f8eeb1339218644a8eeb13251e9e1fc81030f4d211e53b8aee8f4f21fc45045f583de1bb21fcc3f90206179442385f502be3ec44308b65124a21bc3d38a77125921be5fe890690c30db42f889250ad6249a2fac3f91df60bd4190831102be05e41be8f7f056e17d44308abe908f040c494810302be2b0c2fac10307f23bec17a83210622040408f81791efe0de419c85f5108e21ba2facadd097617d44cd48478bca2d941be82b706f20ce443b84bb108e17d44ce4877953e3ce43dc486190c221be7fb856490c317945b28ac1108f15ac2cf43f99df6040c0af83f9108e218455d8ad311ee2a1a430ca33146e28345fe8a20908f0fe4081884710c221bc43b88f7114224a443fc1ef15d121de43788df151521be50f8a0917fa286a430c84707f2040c0af886110de22a449881ef1cda26aa430c8e51416288c43381ef09ea1bd44438860908f0fe4081884710ee0bd443f88df11ef12ec7d48bfd1335237e25d8fa912fd21fe5458add11420fd475f88e1153d21f608081e9062521ee0d78f6490ef211c081815f158621be4378fa9132521be1a081af1eca264a423ca1b108e040c1fc8a1f17fa2822423c15f14251de625d856b1bbe17c2355c33706723c4220bce630a9a2a321fcc15f082e1aac43283f91f522132355c41702be17945b286ab0ef220fc7d4899c907f12ec56047798ef23ea441f84ad0b5617c42b5899a907f0af47ee87ac8ef30af47ee83408d5717945b28a1d03da284c2568a1b0b563fa220bc5e516ca040c4508a1f15be3c7c12943fb8b9e265a1fcc4bb11290db62e788c4868312ec3d641ed8976284a0d6c0af017a119a081d0130205042e3c48971202a293a081c4171efe156c77d883f0ef2057c08181ad021629c44bb87ca835b21fc4bb8738821707bc73687671cfa25e2081c103200221ec73e873482070c04138886f0206150c2cd85671ed2237c7f3410390de21dc394887d108e1aac0d782eb060a040c085830306d6) (ReplayFast.packedGroup 6 0x3ab2068c04301a12ec60268e7692d31bfc1c480748e0f014c24744f78ad6154a1cfc56112d100561368015000e19547b8860b0e0e07d427b839f0a1528f62af851a93cf0abc2c14219853a08624e5c523053a279a4b3ca3d13960d144b34ba1818a01ba5cdc2af04c52e4e21f83d88cdb24b42ff4591856a16420dac1b50c9a19b25c4cb8902a205146af4b89985a051c63d4b6b804e048a041c03101052c6e25a84d096170514688432f895205a2161c32f05852bce19085de95df148c3084ae9806201b256ec0af017a118a559c01b15652ae60ce816693fb068479d48ff93fa23fc60d43f783a6099c1fb462b997a32dc3158cba956700a41df438d805600a417f838c905304fc65f480990521c6c0d78808954b01140944a919e7604ec0578a8b803607324b0cbb30796003e007801512c12a1654281af03561c5a542c77503522012348c6910af529f62ae828694f7290c09844c1898210f425b4a798646081c539cfef061d29c606c81c694d339a42474a5785c63f842d4851b0886165434082b3047a293e02481cc94970dec524c1910b0528e602a87a694673e0424c895a944f149c2908e30944b0a445394a23832203847974a218322059a508c0591711283621b8f989417037403081a30a75281621883850791189e26d81890c4d280606e84e70aa1102606b843d0842025c00f840893fb052c0a28d0a93f70ce47f149cf819a01ba4e0cd691b3a321a02bc43903a2015a196c2ed065926ae0a0813f18a116d617685b4934f157416e85a887df04fc1f749838ab23f1a4bfc5e11e8d1c4e2b08c068e0f032438346f1818e1bc20fec56103f909462f287128157061c055421584a20852198c5d3066125e65d083c880af149c4e78056800b196430c806b000a22ea16dc2d903fe090a166c2db059a03024bbc0531d4204924b8c50107a525ae2e885fb056a2e524b4c20301d92576122828492732e4c300493180a60ef22c1c0e11db107062c181c0925b0d4c1a880c0925714a47cd49179cc239641f38caa81a3034404c490989fa0ec4289490783862fd2480c51b0a2a13f41de48ff829604fc61648f78ab20ee47e348e58a5a172a470c1c303011d5619e875488e711bc239816e91bf02c462d48d1830203c478148cf80a604a245fc0b116d502d60b780b5005922a66868c431a923072452c08100e9225e133836891270ec423884949123156428a48879c0a33946e3425b9a0a096a441c8831c1233cc1358dd29107220c133826d19d1220e66f82691b95210e1a1833d108522063308bb100e921fe19d88ce90fb16ec609425f8546097a43bca390bd121be057900890cf1a042d4486380aa144a427c1d904c1211e17a8310904b066c0b746c9849e1b22107c20f03021c4c0788bbb00a601d43d3c38900591dc637282b51dad1d3e3a78d19184a0514687474f8e8e30dc0a58d4e8e8f04fc0a08c4c8e630ab413142558a9a0952389c02b004e178c0b78ef9017a1bfe5f780748dcf383463783e11c1d1b9615a8594814736fc6568e231b02028c701431d8b9e0c722b7c56f0b511b6e19e89d08d6f0cf417681e681f703ec2e546b3822a00b217cc2f705f200b2356c04f16151a0605880b30b2915be22184608aa3110423045258bd216a475d80748a3301747e944bd867a0d0c4a544ad867a275a1fcc33b0ee10d061a087ae86272e2c7fd410b80be1a0207ac9c1068a2572079c0f301ea172a012c8bf068a2342011c0b70932009408181c309de055c228845908ae042c08181c3069e008c1bd85bd0b8e2f842fe82a90b1e195c29b410b82be135a012c10308ae02dc24c85e50bd200941fc85bb0d65009601280b7097a2222012c525016e126401281030bca12b42f440258a4a009405b810b0626042c28c88f5093e1d12085c7a702162932189c3130f6914965ff80b6804b02dc01284990a4a040c228815f09de055c26b452585ea05e474d44bd8e5e127c43a4313893e2982085ca9d06262a7a012c2f5097a009408586ad0aa112c65e486c4804b057c0ad8025020502de35b856f096202dc292815f02f2040c277815708aa135a367c101061112c608180b70bca17a42b785650d6e12b6256815f02ae12c235cc0b1015e0d8235bc56f1f0112b6256817909dd1ace212848e8b5711545df456f8206129405b45578482011c11d44bd823e17942f48565095a129408144ad884a125a20bc1c3082d008e08181c3069e0dec0ab85e5066e0a8c12e8023109215942f4441b9f4a0cda20bc31f17e90c1e2368a12816f02dc20b82f50f4e106c0af83071491106e17a8924860f11b4183441785ea105c0af84bd08361cc425644bd923a22540f78bc703de39b44b844ad8cc60e9443a441ba02e23d220bc2f509790c4e2a1856b0aad0c1e24083a511fd02de05b8307020617942f485650626070c7fb431382be0c4c2568abe8627057c18984170836403c4418877120d106e53d8889121e07bc66b8e6e882f2a4c44a8a8320222472189c15f0626105c20d900f202e291220dca7b141e2224526898707ea0e8c1a186b706d209a420d4417952615bc541431382be2b0c54f900f15150c1e05b83070d660c1c18985e516ca105a258c45109ad105e25885ab1d6a174c20b8a63074a3dd429f8ad6882f2e6c20b46ab91ea40543c345ab8d562a72258c5ab08da)) (q (ReplayFast.packedGroup 6 0x3bd437b49cb8306195a4bcc9411971084e18c821292c300840c180c31db122de0c18f3a85f7051407fc0e1196903ee45b80fb199e0a544de40fb888622dc1468021004e060c06080ff04c632ec1478cbd05f603ec6e342fb85ca163a07fc28d004222dc014801b004e2ca417d80ff0446239629588e4916f008465c8297853e333c0c18443052d1f761548ed88537032c0a8806c800f197478a86870c260f2c003807084ab0a6c12a46859dce1bda0fac01f0399060e0fa8cbd03061f7460441f5815e25e465c8291199a060c60480bb12aa07340238c5b003a007c0178cb703a21a1445d86550c1607d4132826704ba32ea342c51d0a4639e46624183999a060c06589ca83271694233418394ea25e465c81830326331429183e712c20a7445b419392f232e453a81830e12331c03d86850326333c51f8cc117f632cc5de8c6d805204ea5fdc29d0632261428e8f12947f06540cf8cb5028a32ca342c709198e28fc6658a75017a2fec31d868497f701ec4bc8cb90c0a2c5445b4ba583ca098a53ac09f147e332c21b8cc50866292251fc9791972060c0d081a3032e32cc6608a75196919de06780cd196a085c60444bf941a12fc33b868283272de466689791972064c65981451395064e14f8183032632d40658a3f17f525e64bc819919652de621c8435198a29263848cc6947f0f9c1f68cc513d32d1c6614979833611346048191196a05144bc49cb832232d24dec941197925e64a080bb197a092e6048cc106ce0a4c06589c7196e092c13282671f1232ea4a0c22b197d22de0cd8cc08d2f00d451f46859672330a04ec3e70152027414683850d0a14742ba8cb7006a25e2342c09d174a00d46e3454799860e042a34217842e11361178cbe842f333406c8cb90d2e1b6410b8cc5089a39fc0238cbb003e00bc65b8c5b03aa31b210bc8b71992353c66586d919861a5c65c8ccd00c2148c1ef8381086e0f2c3428ee71ec232ec15782171966064c2c142179972333429188b719921b6466183df0702353c665843707961a147738f6119761a0c7468697042e0c64660819513d1085e10b80110e0922de34b8cb9199a0364030895519860fa42218e09198a0e0445b8cbb1ee60abc6608b9d137a332c65984370632272a45bccb9199a382466285230d2e255466183e900c2292405d82b519822de418c89410cba1a1c45b4e0999721a5c2268cbb03aa33344aa80d9008e073465b8c5b003e00bc636cf930a3a3d8432a860b197e07d411b8c6c8d2f25546678e09199a32e4290875d196e316c7cb865d0d2e1512704cccd0b323462702c3ed1bcb0cfc1c38cc2889b113406c8061055e30824f4c06113cd086e0c5805b063227a47aa817f13e6004410d49e9801600344f44ddf9b9606da07dc0fb01ba302207dc1d303d214bc6628ccd0a3a030c059803507ce01bc5d28615198e038c3058cbd04ce07d462d8389083a102a07cc13901f203ea6e9c36f0da9372e0a289c896e32dc465f4dc7997e089c65b4d9d97b632da6b4c32702e2059a14bc291052e32f47618cba9abf110c2fc84e709a935561c988b09a9f2ca406c84e914022d9473a4d498a463332696c18d1dba32ca68fc375197d346665e87dd846e32fa37cc2af08921be4205802b04c6243412e42c584ce0b122a3c51f1986316c1ef8ee30fba151a688c7091989343e03c8fd69a133b6c65d4cd5998622b620e88ac97f714845828bfa97b708d465f4b799e7632ca582c001001a2de24fac067173a16240cb844b09d613524f7ccb31e1e2f6a4e4c1391965271e1138cbe9373060c79d49b58a4e0e0421c83d0836b153c1b381870369259e045818092cb11045ba495192ce27d419d89b890bf26d451b833b13dd215e42b8965068a272242bc343067a2542421c96706860cf44a94781960a210c42b833b10bd0fe63aa83f90f011da62ba82428eab1d543b4496392c60d144e34cd18292053c0a88d088847032c21147d98fb209ac1338cd48fb333441348d548f570e543d547238e46343c3ef810d0fb1343e083810910691c8e396870b021e1c8a686c52f089a15561598555067d342e7e68c809a0b0e047714cf3898a2dd25fdc29f17f531ce00983c88fef066c19b47f3989a172a38dc71b103204343f947558eaa1d5a1cacc73072a1fda4a7c33d0686253a528c0fd02cd14262848a5093bf277c4cf833b143d33a61a2896e92eb17342e7897499cb007401583c099bf07bc5cf4cd784d609a468f4cab8aba0b642d44ba186463d222a5c0310a962e8434b861c9953365c0a28d6098af05046964c0f8a4632a2606cfc919f1302e6068c571816099c6074c5784d209ac62b4c878ab216a263dc4fb0ba614dc79280ec98df07a45cf4c6d84ce32f262dccb70a12330a62ac48d078130366068c5504da31b21dbc55f076d3136015802905fd2ae600e81cc85df2ae425b410585de0414182475d81b2011a39ec73d0eba043c3864c4382121fba181c5b106051a36784868c986f3c6c5024c2d838613ba612c29111752eb606b84271759306e0c58130980f16142d44bff8e8a1c5c08787a086830d043dc4bfd8b9e0d142f94bdd9be635ac18c8e2697a30c945e14bcf81160a2a317c62f096d2cde00e8b36977f080c2b0851486630cc47b44bbb8766123a161c29b052e0a3c6f2424b8586092a5dccf6916c2) (ReplayFast.packedGroup 6 0x1bc2a6866b198e181445683471985019603281831e5e331c0bf8071198905fe03281830c8101c6032818300e214ec665407180ca333400380611812060c0608443199e147c14a8d2d128d01be14782c4800f32f40038ccc80c7372c65a400792f2001c0c185210a46333c66282a90fe1001e0308c09000e018c032806700e232e466283e7197e08c465b81d1006a01bc3098f091e2a22ec05483ce800f05fc66780611812060c10d8237197214d414f82151d2e030465d8007054e01e47b08cc113e6092c45b8cb303160c645bc8a3e8497018460483ed19862d2c5bc8b15199508de0308c09001e060c5f0824b198a089465b8237027201c2125c2a51395086e10d8978846f018460483e7006a10bc786421b82fe333c0308c0903060a7c10a8e97018232ec0038f611e2a184c10d8cc50872085a10dc061181238140308c0900de00dc6f24215853e01846048183017e10bc10a82170cae331210bc3e70c2108560308c09116e01c20bfc183003104d614a8f5480c334645ed817f199e018406e8183026a10fc0608cb7089a33342cc828d0cee085c65a852103a222ec59a89f304ce19ac65d82c9055a33020bfc06101ba060c09a843f018219dc15b8217196a003c15982af056a32e465d8cc106ce2f6c65b862b07ee08540b2c319139104d606e8217196a01840c18cc5026a0594667844301820acc15782b5197232ec6608f6113e619ac37e8d9c82cb3314666859917b625542a3413581ba333403081830a46147c65c8ccf05663b62097c3910929027e659818b13dd01c60388677197a060c03480070cae33141f3878680e3032c65a8677197a060c7878d1f1719001e60480cb196a19dc65e809f0186003c0c180bf05520a941518ccf197232ec2908f610cba1a1c0388cc507ce04d400383850702331c6618139083a3c3c276846080e3302445b80cb196a19dc65e8183196632fc1ba8071171a3c3a038c677197a0a9465c82a719820c641548ccf0a420a8c65d8f611e2a184c32c8e8d013604bc001807107da27a209ac3e71dc5042e0c48f2a81f7062c4dc8cb28033038c3ee4005996a30240a28005003232f465f8c5b013e029c03280738a7232e2002c183000a0aa42f64019828a027c053800f0306019465c8d370032330403986d50c320d943268ddf09b203ea002ccb5181232f40028cb902163024010824a821732d46048005197210bc0c180210bf2135465a8c09028a060c2738bc1165a14bc6628d430f0d00160108145013e029c054800f030634dc66086d506ca03ec26c8bc11bbe2cb4326851d000903ee2fc842f09a9008615982b5197234dc660400f805229d4662800f085e10dc2188ccb198e12d4208400f916e32cc07d80e50042060c0bf8ccb026a003c6678165089e03040708b2b01ba32d465e8c09028a18fa007ca75198a042c65c852702fe332c09a8237116e32cc07d8021001e06145ce8cb4826b042c65c8a75198a22dc65980fb04ea04d41a48ccf0a4e086c66082ad19763d8432e86871e6226d466384d1198504d605f810b197205fc6658a75198a22dc65980e5013619dc65e8b2905520a8c09a8ccf1976190c29386848693042c65c88b7196603ec07282b5055e330465d818b06322fda13ac10b197205fc66588b7196603ec07284b5198e01ec13a8349199e0ad4660818b17990d2613a817f199612d466384a9021632e453a8cc5116e32cc07d85270436100c660854d055a32ea13ac0bf02fe332c45b8cb301ca026c33b8cbd16520aa41518135199e32ec31e86890691042e08582ab197601e407d82a5197a19dc45b8cb300b60ac4660818b1eaa290c0728275196a3bcc34e8829045e30221a4ca75198a12a425a86a5198d09d610b8c0902160a9465e8677116e32cc1588cc103160aac65d8079017e02c40bf8ccb01f603940c18ef31e1e0d7c274815d099d042e0bf8ccb046e22dc659802103062e742208cb50182061406e8c09028a05fc6658a75198a22dc65980fb01ca3bcc085807b07c2331c58d8cc2846f00840c180c30a7505fe0bf8cb9116e32cc0c68a75198a03ec4a08cbd197e19dc1178227046e302465b803500de18745828a110d0e14747e54237845e33341f38c0882ff09d465a8cc9197a29d4662817f199e149c45b8cb301f632fc1a480cb046d0d260c6800e84eb332465e8a75198a05fc6678527069222dc659818304ea2ecc350831916e233021a4c8b71966039415182a71976330418c86f70e0909d60bf8ccf199232f445b8cb301ca0c9c0ad8373054e330418c834904ea1c121b9ccc9197a037c53a8cc502fe333c29388b71966060c5d986a10632330465f836f038905fe6648cbd116e32cc0c680fb01ca060c154896102ca05fc6e38319196a33041b980df06b2056c0e241658052009c03c807b197605946634dc7999232f41548961116e32cc0c680fb01ca3bcc0a28829046f08dc6044d4f8a4e003a664c677176722dc659818d14ea331407d8d49001d0596224826302ca1042007cbb3001e0f4262dcdd319811a8653a8cc5116e32cc07280210306030c0608441087a332c3508cc697f70a941114bbd8882139c267424b828a092a226c44d19712d6e6608eff19752ca645b8cb30042060c5b080e319822f8418c8cb8960b03ec36b8cbb00f2284253ac43f16b528fe58289848def))))) (q (q (q (ReplayFast.packedGroup 6 0x29a212dc335015e02c4412825b01e2259a296c19b1dfd14661ef8d048a1b047408b858c89d313a40d481af101513a638e877c89930f0c08144a38ae2166a226c2e1037e0df2211c4c916e9100e2e980ed044e3e72200c1af14650fe673a8441015e13521fbc4a509210f6e7608c02879f174c27d80ed1e4a304a1e1c5631efd0dd622180208653129474740ab83f602aa108c4c31ed107ce18c86d7066d064e7098cfd04d23872099cca918fd04166d08d6d028a322a01dc4430325004e062803100d6184c78e8f0900ee01640c68437073a3c64009813304220f4200ac1d100ba09b401d80770caa00547b8860b0c0e0ca408281f286e7140c13140618ae20182189c3131ffa2a5212bc48d04ad0d862768a3a86bf014c62a407d80fa1f64669434980a612347508128868f361c6ab814518bd0c6615882228607066c1b042fb86763aba16ec5bd0bb90b2625285de844b08942d442c58672180a157c3030a190aae29688e51afa0bfa0f8c1f114aa0e8c54042a5830a06ca151c1450c410a7e083810d10050a5e2ea84c50b0e17ea13ac16702da067425b425780a632841e0407d80fa1f646a9826d1ab5092e03e8269110d08de1c983d284370ac45b34219804e00ac7ec83b70781085e47d821591e20e9c47942138e36084c084810f0e99084e3d281071229075e21b84db07921a3425141d58baa17fa0c7cb210bfd062e4e981af137d060e19d8345140d05de28984fd176d05960788168826b03c40c88168812f012c04b40ff9fde0c4207dc4bd12bd037e19a86a8815b068c45c40ab97d2145a054c2d3180d027e1da8494813b069c1b540738052007c091407180e2042408687f480e32074083891880df10f43064005800a33d4670826719d5019e16e837680cb01dc14782691d9d018e2ae856308c5018629e859a806b380c18c8d80805f29042164021856a3c5a007c12711510036067813480171d541fc8343068a1daa003c3190d3e3bd410c4005800a382c1358dd4800b09b41348dcc80070aa45b74001801632e44a0800b197222dc65980611812001c65a8145000202a400180c3197a0a3c0028cbb198a333436b809d0a3a331c5cc8cd48017000400180ad052d001e0708002800b00041478cbb052a333c148885d1971000600180e10002001466380071a21001645b8cb300c210d42198004800f22dc659800300c210e421b80e1000b333c0028cca800322dc659800300c2302417d8065000e000465c800d001632f400180c300c2302402c8f19005e00dc01a800f1985003603c8cbb066a26ea000c8b71966000c0308c0905f6001c45b8cb300c23024006836500021864031864d196a06140bb84228003000c0618061181201ac03280010041018e1b88cbe801b001c45b8cb300060034031802080cb000c45b8cb300c7061407f4021801632f445b8cb300c21464604400d80f23422005c0e30005001e45b8cb30006030c0308c091982062c0038cbd01be32d40a28073137a001e00180c300c2302402c88b7196633040c5800b0d32191c0068cb90632001a006c8b7196633040c580611812016400180c300161a64309800d198600840178035001f32dc0eb8003016202b40308c09001e088c28e802d0f4e0e1c6638cc5128e3332010c8b7196633040c580611812016400180c30016003c0c180211e3100360308c09006e018a005ccc1116e32cc000800d001632dc03186131e2a084c4e38cb880c7000c06180611812003c0c1806b00430384031400b800603fc0308c09001622dc65980030186051434b4007916e32cc0c58003018601846048059001e060c07080e3196a32f41b380ab1ad2108a001c02100063314033800700ca32e41488061181219dc02c8183087e01bc66680c1055e32ec03c80711eaa343c302851d068e0f54661407180de000c6628067087e060c06082b501f63302037c003198a05940378cc7199e000c662843f0306019c04f80711dfe32ec2a680651972075401080070522003c7b086550cba3d9c344867504ae15ec193859708c6104c200817f895205ba04fc06f198e01ec0018cc5087e0084033800700ca32e41488677030605fc687809f16b505fe0018cc502cb14745c9409f8042001c0328cb9052219dc007818302ca2612038ccc1087e060c0c78187199632d45a7887109d622e426a406f80063442010c003198a0084667843514910086010806f19950086003806519720a4433b8061181222dc010809f1982000c6628067030610ec2198ccf198e0ad47974021916e32cc2178003198a019c00380611812060c5bc8ccf00e2332c2198cc71e5e0f0c010858107b632d2038cb79199e01be45b8cb300063314030800513ea3c4a001c00f030601bc0538139000501be0308c09000e19dc0328cb90522352410b8ccc8007001c0328cb9052201846048677030632cc037851d00e2333c666844307ce085c21b8ccb000a13ac0018b171981000e18c82190cb23c5474686130d36000c4e74071800e019465c82910cee01c2037c00700ca32e4148867700de333c038c4391a9d01be659800700ca32e414880611812060c66684430a460f9c37d8a25128e25146638ccb000a13ac0378cbb1ec23c54309834719861074230406f8dc6279a032c065055632ec1598ccf000e19dc0308c09199a16644e38cb71632) (q (ReplayFast.packedGroup 6 0x3844b0480387422a3a110c0b10442155a321c5c50986190c40148f99f262d4c2fd4883875e24da42fc04d00a2060240fc4fb1f3a0e1c60943758abe0dd229cc55f01d628f408b8538903b0b547b148119e06233c28b468d970e1a3229cc9090a2617142df85b90a711f0640481a703561f021dbc44700fd0dd628d83af076d019e4d3837500cd200622d84530181149616c8e510aba178c3a985248f9f1794441479f8f3e1bd43e747f980360262317c46f0c5d1fce2f1846f0b95096612c82868f1304843c447f188ba03023ecc5350a66112c4b847078e0e124229cc53909291e2e02a8fd48edb11bc3b64789823200b23b6c5e3110a2c8a3acc0f102491cfe17a831f1d151c6e0d38f648d2f1a5c4b78ee113a11b6e52c84bb14b51a5e08f8a6487b7070c1ed8c2c83071a5c4ac8697030626fa34bc69706761b6c4bd46df9ae232440a28da68d572acc36f44af8996066c5ca42fb8bc239420bace510205047e3c382fb023e12bc7a188f4823f1f6417d811f0ff21d644b988c1035205d217dd00305f63e020bac10702e9195638d85fa85f727fc35582fb14ba129424c86550e7e1e2c0d3836b06723ab42b38a6d10e6091436289731e8623e232ac6ab094a047c32a42fb85f63d2a39fc1ab12b5195624c88110caa256a257c11f101d0bee24c86ab094a0c8c39f84b912ce12bc17d84dd13a50bee17d833b06591cfe4ff8b950ba20ce439f832d05f51cfe3b684df13a50a060588b7e809f013c140411f9d6e047a354c4c70fe1138e412816f098e17fa14ec7f30815047e4ff87d9023e3e0426485d109320a7452384df0f050a7614e815f14ce2fcc3c444af92f21d6214ec4af14c1062e2e88468823f27fc52e87d9023e062c14e8f8109320bec35484b9103a21d40f78e6d09c625ca354c2fb172a0ce440f8eaf10390a7614e85d10e7e200214ec5d10d56178473882fb05960404354829c8e7f12e4355846f0bc239c442f873e8d531aa424a838d077e067400d816e92f32fcc4b9473f8922123c08e838d077d0bee47c88c105f61cfa0c5c76d13a6062c51947d98ba211a4355411f8d5617842f487d9053a12e4354811e92cf1374501411f823e124442fc49910bd0a762e8829d17291f6608f84a507ee1f6424b847100aa10941df487f847e08ec06d81cc837706ec5e280c08e8721fc40744198986106236fc6df0e851abe36f86ae92c31b7c61044758dbe11d238dc6df0e3514e636f853883ef1b7c0fb450d8dbe14321bac6df06e914b636f852c87b71b7c1ed43b18dbe0ec218bc6df062d086636f82188b1b1b7c2c649478dbe3cba4a2c6df1471006636f801880431b7c01049418dbe2fa2496c6df1771244e36f89e692231b7c7e142cd8dbe0b32485c6df1259160e36f858291f71b7c51141c18dbe0702478c6df14950bf636f82fc8f4f1b7c3d342f98dbe0be2424c6df109116ae36f85aa8b671b7c2d9461f8dbe187a1dbc6df076d236e36f8efe8de71b7c37942df8dbe0b7a0ddc6df037522f636f8b9c91771b7c5a848b78dbe2d82060c6df018100b636f802c912f1b7c73448839ca202da355c6ab149921fe08781090e7d1aae80686ab12dd0e9e1d3878280470f0c011487d9dd625ba2d3c6df1d26169c22e8455125a232a43ccbe310052076394881d1cda1d62438c6df00323d8a42fc4dd14b50b162b382c490bb16ec260466d8dbe175414b866c855b098c5cd82ad0bf9215e0f782ae90570cec78848298ac63a4a3b2c0270ec9207e53589731dd621e240ec73f03de1e32405c5d1094a1b7c261871b1007130c2fd44199f1e16ec1a781d50c0209cc25b8e930832156c37c48018ba205640c740ab8dbe02aa0e2c19102f207123fac3ad091d05ae19a816a8d671b7c08d86b28fe3163c30047dd87020ea23ecc11f17aa172424847c59882351c0a48d928f87302c441814900f90c3623484a506191eae7a78a048eff0cec44b8e668efb024c2b1828a8137026c036476b831206ca3b4c11f092a1724188475588de39aa075c55f01d5085e10b89130742242a3a8ccfb02e6367a3a4c26719b51d1e2fd83628e8739a424a471f80be10e47a844758bc6172c23b847500591c762fe84d68e3717fc1ba84ee8e231234093470589ce117a37ecc5718fd1bee0cd833314a11bde25d8a648dc701c438f810f0ea11b5666b80008d4b00cc065814b00d51a8607184668d3f182c74c8a048d3b176424c8f348937126c34e90071221126e39f874909361d0a34ec4a1093a23ca34dc10d1e691a5e36d89d48d1b110c23344df835e3abc4fd84de8d0b051c60a4395872a1eac40f81071235080600f8bb683ef07dc100802c867b0d0c19e88bc8cef21fc46d467586762cea335c2ed1e89197668d89ab1aa10a760cd818e85330a7414c8de089d313a4516882b034e1f0a32cc7c50efe06ac38f46558e2220040d788108c873e1425b464190ae217a315c33d065918862de85c30b922e921bac0e106e918460d18d5e8c1b156452b45ed8b8a17b2107c5e5041d008e2838022816f141c05b459d8b3a22e2305c4311f7d00ee071803a8007038c0014603818a2ba209ac179026917e67de85e88bdb11d443e459d9f4616722cdc01b162515ee0a187468a8f15846d2412f870e04ba29dc769048114e60288eb0810709a404143b180a200b4781820b0762) (ReplayFast.packedGroup 6 0x49422b8ba10c1e29e406c835b02da060c09986e882db2e843078a79025603641ad816d02661ed43d882f703d229ca17bc72b178e1e920b6ca790c1e03640b640f5895a03d2092cba10c1e29e406c812b06b6176c2de830f03d20814092802907ae19741ad816d0c4204cc3d882ef8a7e1e7c3d2412b8bbe129406d412195ba04aa08ccb931f5d036e08c8e8b0b7a177425381191d16170c0ff85c905ea16f406d82db05ee3d643c481210b920bba090c1191eb23a2c17b8789091a3a2c2e181ff0b920bd42de80db05b6171c1cc82428233177c25381190616177c06c82f506060774058812105a607e417c81f304810c2e08c86c716ca21bc095416d8016200c37e411981b205b40ee8847060607e410381190f1202ec05f81690616101c2b28b82861713545f342f98bca174c41f416d8f260c540fc820505f205b40fc8205112e0bbe1d6848e82db0c540fc820505f200a444b830b02da39943d382ee86170c5410381f9040a0be444b848d061616dc2dc85d30bd2107c2b2430b891a0c5418580d9040e07e410285b30d420be444b81e906b6072420285010c6204cc1c98ea70c5e06b45bd8341192638ec1f08e408a03190442188031d71101628084048b6731b417c4315861e16f42ee8793061e0bdc7b583150b651a861ad81c90cbb060c0998786862b0c5418782430b9212342e3839988be1bdc1cc86a081b71b4c36080db01621972401c8430a7e19022cdc59b02751e4e06e86d28f1f02ec05782e68ef71f043bd4783849e15cc2a947698ad225ea37ecc891b3e05146b546f592e62b62202cb0f0b950e6620283988da7011c0e68045062919765d282848ca71bf46b0452990062aa21fcc7850f1a1bd43c1435d830a3b4c3294321891a25da108c65d02962c2a08dc92b0a52395436940d981b22bcc08d83210422129c18fcf6318060a9c13fc19b109108461fc876882370364190878f042229e408d42119ec6070c18a885f11c1046e06c811b0f1e0c846018f6303860c7c108827d033621dc13f856484230c846018f6303ba0c3c0cd8ef706ba21c4108478f81b20c845798417894e1e3c3b4431f882e0364579831f06421e3a20bcaf301b20c843b4831f882e129a06cc31f01b1028e4d58c3a806b392401a80a28473242c49c40d98f2608e409082e101b20df2033c0671f711e3e2ed85df0b7a123418843ad875a117a11cc9d30471107e5c9841f07311ba6374879084731e4c1b2823913910be617c878e93eb37bc0a48d5693e727cc29085231c6527ce6f5851f1be9272e4e58c630a3e31aa4f7c105144e0d1a4eecdbf195a05146c049d580a60f024e9cf491201272e2908c0e90c30f8470048339c32385c1f08c748f270c7c2ed85bd061e0c4410287588ebb00a400f81248e5302c405d81c68def10fc35046db8db6296437b8a6e806300cc01880008dd31ca43c941b7819606da369c5291fa112c622084ee8243011c0e6812106290fe624683ad106507461d9845e802b074400a8c24847312c41fc82388a071ba45314239896229dc4ea823914c61ba44b78a6517fa2742258c4a515e50fe619085df2006140c8018a77017208e41908a7710c21b4c74883d90bb616f418783110eba12344f74239847229e419085e503ba211c25881650bd20fe42b2486194ee0c844e983d90bb616f41878311040a12344f78e7f1e6d20fe17a88470a02272a362c83f1595140e53b8a7904722b7c56b8ad1113e15cc439832b048a093c19c86c513b914062e385010a061e3e3c483108e531e3c39488610f1927be71689e98ad215ac56c49e78a821f1a4eaca79023d20fe41f8ade93a702fc76b49c99392286a1afc05306be00a409249cf9d2232621fcc41f07f22f9a4e5c48b0b9516be1d2850b8a1616bc24049c995b629e453b8eb50b7a3a740f48acf0dda2b524e3c02902cd26e608f890292830acc2fe471387361c4a095cb8502550b7e16f8bcf01810c1e1838a0e84b3130c7bd41f780560b640fb855d04b120ce419831090d306a443447a9834e20323b9ce8900fd0a7e62e829f0ee5047609d88a8822f047408b89408dc71b8c03887a892b704ec0aa8f3a905b0ecc51e480d901a06bc416473f8e7e35ec5d18a2891070f5c1c8848e906717244dc41758bca05d2041c0c501051bee2de86fa82d7066c0b5482789fa220a380c4710e0101960648064900f0f9c57741778abe05da125c2b70495086600e8218897f10dc25f41b5819e06d22fccbef0bf11cfe4038719035e209a11cc31f1eb2048439f82d5047226ec4ad408f8ac6023c5ab47f78fee20ca4dfce571cba0f8465846219c8632541f08e3c84733a2c0ff82390d8207347ad80b10c4126f65cd85348f2b0e941d1879492b707fc4ad8f5a84bf097c11d45b38f1216cc18a49b985ee1e2404f82f8936b03c4470485f90be09f613e8ec8927324e41bd49858882110c3a3497b8ad62bea4bcc8b70bf525462ae85a89087210c4a84973957a12ec563490185c6090c120857505620dda095c12b06211ace480820503f21aca480c30f062a046c17c46b38d660be4188430386060bd40ee8bc9066d14e61d98538812315843be828b01222402321c5b90c8525c6054822292cf07a473688f48df7130c37d85fe92b71b0412144e389c60564261818e896302ec1a684b0846f08dc62688b092b3))) (q (q (ReplayFast.packedGroup 6 0x88c400801d005634347c085d1032e35f4158820b072614fc3508932872723a43a681af12690ac624483c083c7078c1c982b10ba20ee6679819b0fe10e4e0f1831903c202d42f08325045e17441c9849d0772248224ec2b102ea21bc1ac43b98392047c59b853f041606a43a641e3972a0ee47c085d105ea07840f184a70fe61d721dccb9509ce3e0203ec07d048718bc1214331803a2daa02bc3c5066208b411989f31bb637cc02b8e348663322c28f8c88843f12a4266420d893a137a07bc21f01ee0cc475b89fe81ef0cc44ff83b914ba03dc30681e90f4903de532853301ee21d41068a5f0772297453086c913a22aac5228fed02be296207bc20d14be29945318571077229747db85e50172274467480f68a67203c4b78f430f0d0cc61988a650a6617442b0896f0f0e3d0c407810308d2405452645618a6621d453089d1049e1d4a299c33114ca0ee452e85611d250cc61068a5f066215cc5304067864a019a1dcc533077227fc5308bd10672083452f8507023e29942b989750be50ee6530820d14be141c08f8a650ae625d4651896e843f02d447a420d843e083408f8a650ace29dc4ff8331994e25ba10fc96f066213ec28a855f016a174c2ec8a7f06921e1c40f821f0bce23d44b7820d202a29341dc88931b5e00b407e88e4866302d44b3420d94c229dc4ff833114ca08345318ff312dd08361068a5d016a23d4655853390fa21d2106c33114ca29dc4ff85d3016a23d427d853312de083477647a59cda25ba198c331023d1e7602f807b08623d5212dc18101e22a920d4c80904b606a4515474f901a06a43d48a2e8e07143424a4147828e0524628420b8f3a0f7c1f68c4883b3076405a820a8dbf3edc2df8bbe8d0b0d6c03a404d809a1c0c5c14291819a0a44403454987ce1522199c3331ded15ee78e8f09086e31cc1ce41db8eca076a0cbc195032e2e520a6c74f19a21a142bd814d18551a166688685182d0e4e1c988f883bb077436f47a3950a1eba10dcead04363da23cfcd8f1aba051463b479d9b5a0f9c62347938bca17841ad80fb0c611e4629f80048f1b169449647899d4e1ad23c2cf9114751d7674a85508ea725bc73389d08e9706b45de818e8e573e4464c4701854e3ab20fac3d907ae02cc0fa46f799f230441f08cf68dd304bc1eb46d5807624b220bc4171bad1b4e2218f688d8b21ac75988aa84bf213c12f46bf804e006c10546b39bd610dc6f846ab8dc60e542b8821285f30be47b446a984d6381a350c8e7035e1d2a34bc9e70f19069e0d388228cbb15c457f4641950a139206dc0db08bd18be00086d504da349a097c073025d188603987008bbb0e9448245c5809a29022dac709168e10b2028c051041516ce63889248b5f02ec05e85948b27164c762459b818e2d621b1cef106c50de678083788b2703c446745219226269a280c5b70bd10e9e14188d082df0e9c0b744c19c86149c6fe44bd833a2dea256c051164e048a235c46b0b6912063ce87a307421e3208ac795022911f606e846281570074055447588e21fd2155c0b50555117605a8b2284b70d943e0416b84b605aa20fc9c70d69106e0c080f11049055e2608156882f31641f08dd8880f31347534405972217ea1fcc1411a99045e2e2811709290e9e3fc89b502dd002616a8008873317a42df8890871f0674060435f92e615c436242df8eca35f213ec04d04f90ab62ae82de83cb17840f282ac8677038c230432386a6059a188c0bb017a0d4c35440b5a01a02d2181c5430b5d0be64b5858e85eb088c18c894085df009c35542db833a17fa164c8ff1a2631040a08d4685772c1c5db42438daa3472103c1af040d08462b882ba840f069c3f142058bd22e0c3a9807483ff090c4a78962816b0c8c05a41f9937626f20eec1dd02a2051c61841dd988a05246a5415782b20302099c5bb0929048676e80a280fb01f40a08c0a8233051464640a38422028c614404788ba011a08ac785074e1e3207fc0dd008d036e6c4842c816b036407f80b5121a0c0c17a81dd05a602c40fc86d3024102d616d80ff08ae0b6c06d80ff14e6081c0ff859b03d203641ad8ba10bb60b242dd85b70b7a17a418880fb016a0be40bc83bb0b462c3409981150c420c3c17787c70f9215cc3e6411587f21e4205ac2db01b629cc103820517420b242ed85bd062204542dc85bb03f202d41dd811881ff2e8407f82f503ba07e442380db1dba03640bc82071d161794181815f02ae02c405f86d30bd20f6426b8565004610943d889c1067604cc153812086770ce420d80b9020a140c2f78833160222bc15e8a3681ff036c07f86b285f30be45a784b681ff03fc53c80d906b62e845868fef1d1603ec31885e90aca176c2dd85b9084a107a18ac0bf1ae50b6e16d80da861f393472283e7192d04ae0958aaf15590c2e290851f1bf10be61c786b285ef121c23e848085bb1afc5b242db882e177a121c9eb14620cec4d7423f816202cc2c940fb81f6277a110c01f005611d4206416d8b4617a207dc0fb068a12f44e1412b956e30d455a412584862fec11f411b92aa090a06dc7930bbe036c08d884703ba081425287588243090411081f28237048408d82dd0621046e53c812b0eba275434b812b0eba0484458811a8243049474585c305b639c40904125824a13b406d412581fe04ac53c835f01b6) (ReplayFast.packedGroup 6 0x9046f886b303123b7c098828d1aae06644a340c59bd610f41208ba7018a317c500846308c237c40a08ce30086394404c40c59bd600f4691813700d2032c15286130c323c2432680c502e205cc6718409175a12d47af8df10af61382062c43d026e090415a8de9036611946f985191bea16941e081b71bc6251c0c680c4836704dc26c84e7036606246f842b5887a04dc1208389088e11846f884d90ed50a9601e86a51a4509d601e8d23082610840ebc6ef19c506de09b82a9056a378c6f3818d819e2c0a0b2c0e70d260e720a0c43d09b209040a08d8709da06444b0828d02ca063429e41659bde01dc21e81650192378c00c86f31bea379c2f784bf115a37a20b2c43700be3d541fd8f4f095228342688de8828301dc21b805f007a348c09b82410312031c0b98b3103660a343258947148606640988d5681df0904221852c812f034c6f7403d807a37a404b8def01ee034e1f48df2819b00dc14d40c58336379a01ec0971bde00f409b8b471bd62eb467188ad1bda25540a08c5e812f031404b80cd1bd2014c2468387161224c42af85b4819b034c12080cd12ae317c04b8ce309b204dc27684e71b0e37c40c480ef1bda10cc1c1841504ea06dc0b281d70d1505961b28ded007a2e9c1fe84a902ca066c6f383671bc62da43c74275826e192c0ebc60516d903be38480c481a7090401e80c5087e018c7bf8709116203c41c88274812f090401e8ba71d8e39c404b40c5818a37a401e848d00a61d62062c0cd09da361c2738df10482255c62f80cb1bd604dc1f0803700da184c2bd80d2807b00f40be8ce28107255462f403d82f2361c0778c5f018a00f46f480cd02e2136409b8241174e020c6f7848d09ce17a46f8842503122d1c1dd81b31bd6141c7a3864b08c637cc34a844313e61522041c0c502e2136409b8241168e37ac1f286030c2a18647b8864d0366189c0c38df11bce110429688b71bc2020c6f140ef807a25546f4403d807a03140638c5f1ef2361a01ec0cd007a37bc0778d57161a05c426c813718be13b46c381d7054903be01e8def019a05c426c8137048203bc7918df112ae317c2768d87031206cc0ebc1d70c9500f627080cd09320f6c01e817107921a0c3128381010a37ac2098415088a37b21e4c171019a136409b864d054a05e46c3438187020f7401e84d9026e28341e683c9140a37c428e80a7087237b42758df51b0e0a9458e864904ca3dc400180851bc6104c13486f91bc1075e302863b1be503360eb80cd062637ba0ebc0cd094d034e3078d56819b090406680d303ae2cfc2308551088637c45f38b0d1ebe3da436d44759f561eb20ebc0cd048210f423040d3891a177a066c0cd01a637ac5a38ba7091e16ec2e48d5481a7033423a8def01a615c46f440d3883a37b41d980d31b0e03346f7841308f6053c1c28137023e075c34f821f1be1034e0668ba7193a034a0a0c3e5026b30dc30140d39cf604d2066c41308f604dc5d38b0d091a317c6f48037028218346f58f5f0fba19ec30e860300da338c06680d31bc5183621f8b65193105066f48b0d18be05046c34571916237ac0d2c3dd01ed053e1f18df282830f5c0658037026e01b430a864f0fba0ea46f5837f116104de0d28d87026e317c0a781a51b0e09042768141038e2e9c2b0c1ad02872d944374141834a361c0bc81a51b0e04dc0a08c5e826f06946c38955026e2c34099c4ed094e04cc2ed41379bde06946c38241161a0734691801b028604da0a0cd23028214f609e8d56829f37bc4fa814f0c2e348a09bc1371aad06960d28c5f0a7a355c09f8b0d1a4514f60d28c5f04822a2c09d4533809221fc1198556868f02d409341a580d206940a58d230c1e0d1a281c17316e60fba27fc18509c33b746ab449d98be37ac244c3e71be50f5e1f68df2848303740718240878306240c38df10c22379a1c9c5d11ed22d9c2fe4375817238d21aeca7700ce2f4405c800885731d3c32c41a983521dea140c8db0d5e1c72137c0dd08cd091e1ae865a843b179464d8ebc83d70ce42ff85fd0972159c27083670b3d078e4fc82b718de1df20f0c2310bbd065e02186d10bd1060e312843300f6031c3788777036207ac12382b904dd02ae7288adc815312344674091844e02d404880ab032e089c19280a9012202ac11780b5124a02e441681830502088a0c1c6d7016a00ac10e81e103fa0f5c3fb835b07260dd2055c0b5015622447ef84ff1d4a0ecc45f8222815703dc491853f124102460548325016a024449180b5030614fc49d88e711920d0c0554183816a26e446e88fd11820d0c05a80ab86562492048c6d701520c9411380b5124a02447cf85171fbe171c27f80b903e60c641c988d9119a23b47e788408123089c10c8223056608ac6438227064a02a410c8223056602fc0588319016a249436b822b045e02ac0f185c70b7213f42ec833f06ea0f0404883370e22060c2a089228307140c0c187431a690f062e382190632088c15989250dae0cdc1c9c3930a82240c41888d3030638521c9c93f107a210c70a88d686eb250c46688ed127a03dc2b98343061d078e28a855f08c502ae48a89190a8223ca054c2270bc202a47c085d105ea35f400e802703c202ac244837516ed02a605a80a9032f2484491853d124d02a62f08325045608bc05a81e308ae156c08f80a90b52)) (q (ReplayFast.packedGroup 6 0x3c40be8122809313ec2898b39080501062e98ff11edd00f627c878280670c9464240178aea0acc112401181ee005c6f4801107ae317a00bcb47002d00460088d87007a177c36c8132802f00446c3813d0066005c01e8d231aae039c0248ded1bd60e14218805f0022361c03d80410c7a1a247b8860b07fe12a4026817102f6338c01c8085019202243038de304ca073c1268fa51bc101360088d87032205a400d8e7e80870cd43984041809237b46f58d57002e010c1c2843107a200f469180e7026e09041ce8c1b1be2379c45d8040808700f469180e7009237b41c28431026e090433f86830d123a341ff839d183637c46f388bb1eba037c5da83350bee0792019cd571bd601246f6803d1a4604dc62f8033093a01645024017807a348c6ab80e7009237b46f584310022361c09b82410826005c6f4841519c6010c7af81131be2110427588bd08ca3a0402687fe80b31a0c3438e8d0c3a026c0984043802222cc6c340179bd6005c0218ce280af13ac2a840438022361c02186d918bd010e0248ded026e122409a40178022361c0bd8bac8023010c6f480491bda00f4691801119c6105437786231ee2290c02c83ef1bd6355c21f819916b90046021805b1bd600443608f5e8023005c0088189009237b402b87ab0f39016e1208ba71162007c21f85e90852018c73b4059802e01246f680110866062403d805f1dbe015e06380cb19c61b0462f404193e637ca00bc0431bd2005c62f83d701ed005e00b8d570082378c14680431bd201246f6803d1a46015c6fa82a11bce067c32b8deb0d82338c20a8df30dde2ea428c405783320062020c24105260a546f3862d1be9005e052828d009237b40218de9070600f469180410022062403d813701ce0fbc5a1805718be005c671805b00b2378a02dc1cf046637140e98de104ee097202cc293051e0a546f38de101de37d202bce8d0c320a92021c04312aa317c0888df28087010c0cc8083009237b4008803d1a4604dc12080590066032c03686131e12042c14680c1087e28146f54043802200f469181371aae255462f8033019601b4309857b00b500460248ded1be200442188deb00862d2c6f440439be203140248ded002210c46f584351bea010c6f7803d1a46015c62f80330536186432686150c9e184c59780a7085e090423f83830752104c20a83f319c6067435780c1003237840db8de302e23ba47278dc480af37c406280491bda00442188deb169637a402b81a1116200a409c4057807a348c6f7847f009237b409b8d5701ce1b040668ce2808737bc5a580d31bd100460628def002237c4021814f1bd1010e0628def01a600460088df5023e379c0c380c51bde37c40248ded00f600f469182410086317c01980cb012e0502021c0111bea047c6f38df10482015c04a8043012f0a640ce86ae812b03146f8805f1bd637bc01e8d23169622c46f4849308fe1b7202bcba7018e033c67181971bc5010e6f880111bea113c08f8de7030e01246f6807b04823b7c31a86991ee219bc323805719c6010c04b8171012a09940ce80c10552153c6f14097830e01246f6807b0d32191c09b8b31031a136401d8de280af061c01e8d23026e05cc378818d036209946f183650005004608f8de7030e03146f78df1009237b403d803d1a4604dc2b382a1002237a404b8ce30072031c0b9818302822d2c6f5805f070a1c7c5d780570c8e06346f1414180b205020c1c0111bd203146f78df1029f2d2c0a78dea82833b3414d4097802237a46f88241174e110435680630bd100460628def007a348c1cd847f0022025c24b86dc812f031404b40cd882a0afa008c0c51bde034c0248ded00f603146f7811f1bce061c15080cd18be00f4691847f0736004406380cf19c6378c02186d11be608cc6e2851b092e1422008c0491bda01ec0c382a1019a317c1c1803d1a4611fc02081371eaa3b7c5d786390cf23d9c32383a90826105467180430ce603440b88265031a2c946f180111e4e09546f040cd80b20fac0658ecd0199047e6f88241023e22ec6fa411f823e37c40d182410882236c0628de1009237b42a6803d1a4637bc6f4847f1be60fa424b8a52823f37c40d182410882236c6f080c51bde01246f68b4b1bd60e146f983e3117622dc6fa8f5d058627cc6f18ee30b321a42062c11f1be203146f58141030637a20a0cdf10482047c0628deb0a66122462f411f9be200f469181370482047c0a08c5f0066032c03686151ee2110427384610826109c0eb4141848214cc08fc0491bda03146f58385086237a40a083cb09ce047c06580cf1bc600ec02b411f888201246f680c51bd610c41c28de909ce047c02f807b048213fc76f828d071d05060248ded018a37ac1c284310cfe139c08fc64f0d1200f46918041009237b4120844108c2104c1fe83ab0952141c08f84cc818b3d245a740498e1201246c385df02820312024c03d0bbe0124099418387be37ca089c39d0c8a1a1c5af40498bbe1c2421e804882230f9c02dcb471bd5012620e80c506c2361a00bc185007a348c073805b02e6031c01c807b026e09041f785030c7a290c74684d91ee23bbc32586ef02260444209841508f637a402483bd0aa20dfc6f88183002d0506210827519c6188c7b88077018e290c3848141033a12d45de41419bd6017c01e8d23026e) (ReplayFast.packedGroup 6 0x18fa0e9c043058d073e0218ed0838f2e243e241bd898a0a020ddc215074617720c5c9930316225405a8eeb123902b60568f7c8373066c0ce8b94831717ac17d818a836f2e943b28262836711842a88c60836317442ec84e71ef9006600c892c83433adc561418b834202d449780f703162a8c1d287bd0357127c7da41a183162a4c0d080f7074a150c7bb81390f75068607b80b50e8a127c181419f83de22520c5cac31e96062c56080f70a860c9456185d10bb2284c2d082bd08be1d2c1e188948317062c561419983de0bda0cbc585059e16a20cac26904da37220c9c887049609ac6e7418d87da03da0c3c0b5124904b613d81d8823f15745c140cb88820e3a04dc53f01ed0136065804d19b101ee1d9855f0a3614e4413809b057501e6215818101e202a2021c0430d8e04b203bc10d1529010e0c3812d00f601dc03c85e50bc6010c599811f1679010e12885e30bca024c4e6804304c601d405f840c830f01ec03b8079025a0bcc361412d816a04b20abc1010619047e68a811e825b09c42f440ff82121d1207cc0b511c5019603280f91f160d345fa80e102ea071a07cc0651f160d341a585aa812f2c344aa849480cb0b8c7a48eb700ce240407f86c103ea061c07b80651136276c56a8f57181a093c1ef89551c19019607b8a910d8207d40c380f91142216c0ab834500ca38cc3b88e2480cb1ac42cb83c7012e386c67d8e111ad604b403240978a7e148c44c80110452025a07cc6c11eae303428f85230326004434082b301f103fe36081f5030e03fc426894b13363d5c606824f0a46221c114801081ff1b044a989b710a6093c07f8886830f162c12f41838e8a0b2c3b7417d8bca1a120bdc09301b50546790828a8197032c319414793ba051c0a8416f83720dea0b3c6bd0e0e34ec248416588963a1a0aec0b11e59054661d81511aa105662508d7681071cf404187fb021a1f9a0abc8a10ae622720a7c42508bd04be09783d282973de424a414185521c0209ec13d0e161c9c0d58732827b081c43487da8277015422e4139821a121209bc1eb06d104d614781d31e1504c63978563026220a409a835d0bd104d61e1882906b504ce53b835a82631cbc5e883c30ac603dc2a185e90bc2002c5f641298e5e1574094850108d104a62ae8e5108ae141c07b879507762f6433386c118f1033627d80cc82473e0c1d183a5022a204c083890481df0d0c366836b058203ba073c20b01cd029605283b6823f178c10e411b87160ac2085c0bd0215015e07080568227009c0fb411183360cca085c0bf130903e655c822281df0bac6538fa91cda3a8c21d81891f89037e0fe8cab1736151a066c5d3103e145a064cf4b06e9027619f83d509fa3eea036c5d30bb6156469e8403070e0f3a02fc00504863e0c2a186e28053017c2ea802900da05740af84e280db017c7a5806d0bc6175412c85891092190c07c82970986030406b80dd01c6202c0ea83390ace3df401486fb0b963b6c05a83470bda089c14280c9013a090c03e86e30e8a3c4414f409d813a1d143928c330e59027604e8889186620da04ec09d1089032614287e1048601f43718a8d0e1d01b602f84c30336075202fc4c30ba22e544b583b909860be4261843d088621e2023c29f0fd100a603684c3008e070c20c81bd17022884014840b0bc63eb2023c06d0986106402f80c90c020d4c023890a8193017c20c84c3019202bc023c459008d0326064806d12160dea064c4c30b4a038c00c866d0621017e26180c9119617fc30082a901c6017a064c06d1216038c1928f6280db03242618419017e02cc05e843d08a221b4221806d1701032626184190192033425b843d019220a406f40c98ba20322073cdb91b620f8462840c9898603bc25b815901920d4420c80e701b2212432185e3053903be261815901920d4420c80e703760b347c380d90b4e070c0ae85e30b7611bc11b83a702521014142801d03f1039e42e898481bf130c20c80cd096e102c0148167144202bc3368238819b16ec23b83230bfd0326465886d059902960448772813739944428d3a812b174c2344047883e2e02020ce471c3e324471f8dfb08620a4200bc5591706026c04a8041002e129427740178ab2039c44880c908ae005c052840f019a0444023809b012a02d407780f707ce308c60c852301bd02962ac80e71122010400b80c9008e115c2078041019a044407b83e7014a11d43d9852318c902960648457081e3a8408d80a51df201d2052c0c90ab2039c052810108ae0ef40238095029a22a405a85d71efe0e32066c11108ae032420780470136025426c804102160c34066811b022603da08dcea10275044e05184750f661ed472f8dbd1afe0f1c0c4865102c90336750840f1a8204ec066404188ae156402041118ab2115c088804190b2129402041118ab22e4c0238efc8217032404d8457012a02d4077c34909dd039e2df8f4681bf2b5455e83f51511034e0a583f8819b028c23a40c98ab22c42063c7411cda1d6a062c3a101ed029e1f380f6814b218c28a4047808e25547ef409b92fe06745ef40958ab2115c5cb85590bd2025435184d30b51025e08d8fde812b156410240898ab62e0a042c1950e5229c429d40838212041c461406d8e8e05bc02fc5bb02ad016e068825a80b31b0412d404d818e03246ca404b8096)))) (q (q (q (ReplayFast.packedGroup 6 0x17440148f8108d200cc24c80de83c7287c07d8c2e83af068c50b80f70a860e8c7ba8a1a8347075c2f085d11f021dd424c81e3141e11a450a86411f6e068a0f1c95f0eea02d480a88e283af075c50480b511c6286c50f81e3100a079c1cf85d310ca257c1758f531386040c234898083cf001c50e8a1b143e15ac1028fed006613e42e685f1097219440af83f1138611ac25b41e3816a238c4af8f430ee9075e05a88e30eea257c0eb9015141d075e29c8f431009068e05a88e310ca03dc25081a313860bb426e8a1b0972079c19c8b9501f5068e26c81028343285c775895e833f03dc2a183a3143a32ac16c8a1b0ace13d42a986eb048a07a453e419b9e52265a0bdc43f025d055e42a845c8067055c75b8032829b05d422f403382f6053401984131576062e003845e82f72b0c3d68a7703fa08140308ac0829b1eb40a68325103a00cc20981c31fee06842f58add06f2056c6018bb51d1e256c25280d900b203dc454807b1942402c7818d0b11621bdc1d086e7082e09ac445403380662a0c0a681a10bd605ec0118aab157505ee0e183251806066c1bc403d8a023ad2019c033029a00f42648a82807b0534541853914ee0c9422681a303ae39c40c58ac3157605ec4f28af115da00f4453417b958603640bd819f1f6626944518aeb13c20bac7a9419f958625cc0cf86ec83af05342e085e117e22b0c26680b9039a19f41af86ca83473ad42db8b6482f705ec4634157942602d40ab891c82f720e449282f111a9055e0d187ad02ae06bc26c817b03de39b45cf81d704a626a20ebc14d02ea25320d1c7ad02ae06bc0eb8f650f5a055c0d7817b04a6068a0f0c54101ed055e0bd81d703c207e40ab89a1094a03dc42c81e282af07e40f081d7040e08240ab8f4084132b8457180071cb62b9a103c1d703f2078404a8ae1000e2b9c7f98ae483f307840fc8007157507e607b820703f22622103c7ad03ae40545518ff3154107e63d6810d093e2d320f1c1a3134a150410841e183c21eb40bd81ef03c63bac184810d1311078e0bd81ef094a17642dd86cf07ed07860bd81ef1cda26820bdc89503c205340eb85eb06020d9455d81f90ac639c401181e30a0216fc2b6817d06b605ec1f88e9f0c622f5c328822f180907e60eb85eb06ca07e4728808102f907e64c98ac10086075a0f0c6df1129075e0f081d7158617847db889483c31eb45618f81093207842528ff5152507863d68ac31f0212642e881e109be26820f0cabf04ca053408187ad15863e0424c85d11f9e137c4ec41d79586062e0c58aba82f705344f181e3124902360bd81ad011907561d180f6837f147406741ab874a03da0d1c9a3000e26a2050c0a1019d064e1d281aa829b02d448e899310423d0c3d641458a5e155208ec2190249045e291820481d303a42b985691601041e57b876915f103a632e8afc8143173427980a1194e3d041a1831d06d61b3407485790aee04fc0ea40df8d36283a06ac1070611010e72d804281a7037411e40a98bc20b7c17a409d910e064c3a48cec811b06fc046863680db3e542ff4041869e23c201ac0b50bc2101c208402f8e8a1fac0848904800f25fc003801716f6001c0d180bd00da00bc41386ff0c5100be00b855908c20cec4334007800e178c314802f0ab20274003801703ae129a003c02f05c625fc0038d6706b5001e054897f0ab201b45c98035111a00bc1698223013a0b9417180df002e129c47b81cd0006045c003860f1e7603ac43740078082035437a89ef1ab208c428d848d0146001c0698d1681ab32946bc81451b6d02a601782e305ca156404e80a90462176c2dc80d4822f391472081f90de9035600b8f91094e263c23040a9802e156428d8f910cd2129a01ac559073215645c1802f0ab2027411885db0b72005c01a898f094d00d601782311e9608cc2ac888d05a601b411182e301be005c283859701aa359c1ad80fb006902760f08e72800f272c37a8c2718ce313c0038c38806b0f1404e8003061e07e437a8034813b1b6c103407b81520472020cf7f001500d664983e71c9500be01785590b52110c5a38d3d013900be0178665006a00bc00b841d094e156444680b501be23dc44b807b092900be2ac8c7b0082260c28980350b52037c00b84a712fe1a0408b802f0add01062ac85a90886005c02088bf12fe1652020c035002e0ecc25340358ab216a400b88590bb23e042dd8681006a15bc5dd8312806b15642d488591f0216bc79d80170d023a3c0e585df1ce6089c22186e5046a00d42ec85b91f7622b41ea8041016a16ec104888d0ade0ebc5dd84b7029a0bf407d414d824e053407b8341122e0f8c3d18db6840f33fc649854b1c9501060208e4881bf243406f41d792121ad45f341898b5225e42fe40cf994e3ea421d834305d60da41b58e6d1d46033c0c481d6840b1ecc1038a19016a248c1028998840f02d43d9820712463adc7478499064a07f456b820b158e139456a80b905a227a476e8d6c841702d474787b3094a2a64491810d060a081e05a892305d62662102c205158e0bac182901502020c3454c42059cfa03da0fec32500c907e618584c083ef392c26d8da883d708bc06641e592ca03040e085a9054e17f206ac27d01aa3ccc28d41d9869e2442077cdff10c231a2021c04301dd0036021800c83af010c7e241d58086) (ReplayFast.packedGroup 6 0x18042678089117d0236486808d0f1a001c2e885d9016a000408180a9006608f43b684a6815302d425480a8810305a473580fd010102a611e86bf02d10236000880101ba06ca045c73f03521e4409e406380c600040468b951d2a022a046ceb7168a0004045c5e116ca06ca040c5050b95018e2e885d90ba2018c00080811d5a06cc75a8b44810300c42e8806b08de01f425785850846001c060811f0bc2055c18b80d280fb17846be82f480d70004253406388b6018c25781c080c7156c2e8818880af00c42ac888d12e100c601885d51d6900c62be808b190e25442be85d51efa1f642be808b01023df4000855101ae030c45c808d00ae22fc7a484410baa02b405a85e10b2e089c2c58359020621644fe80a906361e240188c0b027a30f46208c4b187e3c1462940318baa1784040857d01160c6c3c488591efa00042a880d70186015c07b80b50b2e00c409e80e70642018c1f380a31b8636346de854d0e6d018e6c88d831b1636ec7828db2806303dc28e8597000a0fb41f38063011e00c403e806b0e8a186c0f7868f0a8902a609784a6811f372466e82691ba1018e42c825700e62d240318e20811b22fc505408b9efa22dc45c40818ab61672037c0e9020d017e2b180930efa023c16c80da809311bc01940419cca00ca01ac7030b95008625b8032801300242f382d5050e27c43be80210476178c1b888a480430b54765837a801300d4119823506fa0ddc22680090886008201acb0f0bc600d403a806f05aa05bc1bd80750bc6179c2f2802f02a20a2445a8d15017e25142068521011900d62f185e504ca0d941b8841b06de089c79e82470116024c13c8661138a30045d58b41117619f401a85970102074c2198670806b27142f083650b2210bc0e7402f864a2072014c77f173d00560af803280270af409b40038f1608f408d845c8003000c02f802900023e0425280b519423a0c2738f69088625ac2e885ff002617841ab8f7f109204442e582f909f61592001c0011f0212942e884e709da03c405a81270bfe00a4805841a80033e04273896b0ba217fc13f85d11f02139c7b48001002617fc00184ed094a060407c80d1176202a2000c0130ba23e0427385ff1ed2000c22184ed01ee129401480b51e963cf40008015006a028c164805f005e012475a804100e33d044ce40499d6a249c020c2bd012900be24c8071057a15042a182131f063ad40248a0f053e0c1c2af89ed005d00d67c085d109ce3da42b384a5016a1d1401a805f0dc62a3475a829e806b3e0425280b500261d142e884e70bfe3da4001856712d63d040c18309008207a43ab80a9151a1d9a00ac0b500263e042528723002a07a4014849900661aec01a405f9f02139c7b485e102d900d61848483106900560098f81094a139c7b4844309da017c00a800705f229fc07684251d421ab401a405f9f02129400980010ba2139c2ff8f3d1ed2000c27680f701521cbc0518543113d005605a80ef0e6900067a58f810026174427385ff1ed2000c221896b01ee129401480b50bc2255436080dd045e08d40e680c1003a0d5c13085e90b4611f417c81770a3a017c39181490002005444f854301df2a5c41d901510a100566908d25002a34aa001c44301c6242c00140639bba09b46804035805206e40c0816880273e040318013046a3d2a009c0630406129405a806309da178414188d1005217440ed8013016a17841dd89f70dc20f0c17f40138ba2139c2ff80631e96089c01484a502d6178414180f704ca02d401a8f830026150c29f86e31efa084a009c0b5094a3e0c09385d109ce17fc79e84ed01ee03bc05189bf025204c40918c9f1aea394c0098d02806b129405a81270052139c2e885ff02d603dc01a8c291a720f8469f4035894a00a427380f7006600d47be81410a7e08120a0c5d10d3a2a5a01ac5d109ce17fc0148063093212940b58f69088617841418141078600d20a0cf4b044e17440c9853709e203dc0f48141033e2a5c2948486833f07c428741939ed2110c17c416b8bc217440888d54828300cc2a18f35152d018e0b582d702d6018c05e801880c7050406084c700c500d601485d1006a2e3a031c5e10bd21b4c031416b8ba2064c142816b03423da422181930ba20a140b581a10caa12944b585ff005217840cf8357036d068601484c7037905ae0c98f81050a00a42e884e709da05ac2ff419f8182236c47541939f021294360882901f202a601485d1036202a411e41598ba202d42f08236829302d43a2876f059604c62528f8302621b8a07cc4e701ae1b4c23140df83ba071c3e181b51b6a35340a48c48812b025450f895f016a238c06f81a3142e3bac4148864812b025450e80df01f2115c50a40f9812a28744af85cf016a238c06f81a3142e3bac4328cab0ace17c404481ec81bf286c0d18a17012a287450480df01f2219416c8cab0ace075437581e90aba15bc43980d712b903e64af81a3142e02d477588e281bf282407c8095143a068c50b80df10ca14942e98a1b08d203dc0cf8f77141d037e0d181a0812b02d447181a3142e03dc2a1809510ae219204ac0f7012a28540d18a170a8602d447181d71412168415782b703d21df440281590ee902563ba80f7016a238c0d18a1701be081404a8193141d037e3ba80b511c6075c50481a3142e17d443283c303c6)) (q (ReplayFast.packedGroup 6 0x5ae00b8b6282d3005c46f413d802e04f20b1c0170725057e00b872a82b7005c10d4155802e1e4a0a9c01703fd03ee00b80fa82a3005c14f414f802e13a20a6c0170e7d002e00b800a8297005c5424149802e1ae20a2c0171f2103d600b80f48287005c5074141802e0d6a09bc01705cd04c600b81c8825f005c477412b846a07aa066c22b04620332091c0f7102d047e07b87fa823703dc38a411586862312012c017067a009205fc0f70fd901be03781ab025502ce00b87a280f302f405980bf088201e2085c3d51105025600b809481f3264405a891b05d60e5418240f7930e1e8405a8f43121d03a654e8003153d02162e8810b10d901de0d58486805b06ec10b4017805a3a3c00b84a680af01dc48f402d864a015c042802d175902167a480571d1e2554004848d005a0ca41b28085139e06b479d802116aa32246cf8d6b0ea20a8a06cc0d90f96026c3e840d981821a5a042ca7701f101e64a380ec80af0c94042837d1d6a16ec17080571d6a16ec24a8eb500f216dc1928a77005a03641948331024a12b406dc629031502160168329010a2fe417181ac810b00b419487291d6a16ec53b8325029614ea03cca77064a00b419482d51d5202145e1402d864a00b201ec4c9029900b60168f4b065200f45b28b6902ea22fc4378f4c807b00f42ed85bb092a3d2c194845f035a13240bc8378805b00f42e08495089a00b201ec03d064a0ca47a4844d149e24040a7404f830201e402740d7821a054a05dc0bb0f71034606880d7191e036c71f40d7834a03a464840d19c7232340738e368193032c0c68c82817712ec3d7406d831e01b458f8b7c816302b472840af83c2128a047cb8b0356023a04cc4dd0132167c25c82c506d1026627283670659023e060850a80db2df4036821e811b07547b6407589de12c405d4067889202ba017c0f1065d00b64ab8b0e803702342404017865229dc19280b50036005c75a85b9004203c44084017802e0ca419280b5005a070c0178059161e17a418f856480cb03a46cd86a71ac900b61948a77064a02d400d802b824e008669980211a5e0f5469880a712aa3072010c0cb172634c200bc32914ee0c9405a801b002e241c0938457120234cc1dd81f51a5e032c698401b8652006c05a83250106008400b806500ce3e0c3a28eeb0e45008600d80b50652000453b8213064a1aac37181e10191006e08088e100362f4c00ececb00e9006e08088e101ae00bc2f48429013200745d880d1064a29dc09240098162174c2348009000e0742004c0210036045405885d312aa11a45a38009017e02cc05e8441088631f42df858d0a1a0bbc53b815b0826109c22981cb06e63b14173802c8013008400d80b10ba611a4004858d0a1a0bbc213802b01c232640c0402d9e760394234815b06b22e54346847b02ae018c3c080f7113e03042cc86c51b5500ae0aa858c8013008400d81150162174c4aa84690a6214dc01580b5011e002401683bf02aa0382031cc0b014e018a07ecc93014e3902047c3ad035a023c2e580fd005900ae0158d7d17de197c44041158162174c44b8b470ef1008636380b10ba611a40108113829e17a2088c73f01820ae2010c0b10ba611a40018daf115a044425e8020822302c45a38111065e038455941118162174c3638469028503de3cf8cef1b1e0afc69440e1884a223c400401b8162174c23483b508be36bc001886f16f622b4010801b065e05d40bf408f8bca1784456836300e9002622185a3115a3dfc1c6808f12d21a8c00486ad041d037e05a80a10e8902c607b800701be02c44aa80f901c21ec40018095158a21ec56940f78162074407b820501362b42083c6b9062a119a06fc0f701be267207cc3251201037e00380de81ef078410240d3816a23a2058c30d020202d406980b081c3026c10240d3802e034c06fc2050136265a069c20501363d0449040b1840a0ca418684a51d4a078404d80d3016203840e240d387662b42058c4b1013607843078b0d0002118c11f86b901be02c4069851f014e32ba06fc7cb160228d44d9834303b902c65df86ad03c2183c5868001016a13641ea84b108c602c407186b901ee144411e822303be0cc4031817101be1ce207bce73111a03c41d840ef88822df2076c049004103a61f080f681cf0f9407b40db87d603da069c3e301ed032e1ef80f68187127c07b40c18a8603da05dc4a909ad02be254840c8067058c01940ad8bc600ca054c00305f1023e2f0817c811b141c08a408b805e1492044c3970441020627b8ed51d09018e047806319ce099c6784063832a1aa202bc9570929000e00180628063039c07b40038112000c01880010dae040c2e8847905ea01f400e802b00ae0764040808b06ae0b6a045c03105ea06242d28965003a290402b85750dae00040f288010b06037407b8145166e022c07340818002040c01885e10b4602342fd84b3010102260018031011216f408981f2811315740cb8003006206242d286d70aea0a1a001c90d01120d5c05e80af000202a405d8103015a168c5ca84cb00d617442ec8007000202d42f084610006188411e85c5176d01ae2e8806b0bb102ee04485a5015b0d5c30080af0176032a054c08906ae02bc0008103179617442ec8ead172a168c2658a01039a2554100408d86ae067413940898002023405f858506aa) (ReplayFast.packedGroup 6 0x1764246804b00e611a4005886f035a156c052842c806b00ac05e802f00f100ce05a802b00e61c241e98b4901da02f4017402b803e002c2e984690079007e01d800b003e000425284ef0056067403a402b8076007c25280b502ce13ba00fc01f002e025a00fc01f006606b40778037003e117c20981ad006603bc005803d0076005c23d8edd005e0cbc24a803501ca00245d680bb1a0e370415f8d44803f002c0ba80410066000c10f803b1dba007c01580091b8202ec01c8146808302d4374402b801605d4015401f801605d401d801e806700cc076800b0082179403c80499f5a012405a80730815012600b88ad092900ce03c800b006613540018f810e0a005c2e8807d001617941e1862902ae01ba020c015001500ee005803b0082129401e4041802e010201dc017007601062478053092100ee2528130802f002c2dd8469002e00f409840178b7602d42348daf002e00ec0bd801e807716ec234803d0015005e2dd8017001617942348560802f16ec2ec86c1091606043aa400b801600042f080db002d00a63b780290e5d00e624680358012028a00bc00b0bc2005c00180010225005e036800b000600042f085d1035a005c01a80490082056c155852b01e500d600580010006020c03680b50072015401885e10ba201ec3cc8535007608f40f480350222053479f814e8073002c01c81588107002c0018001010a09ba03dc5c7189a304a037c6d5047901b60058003000202140ae858f02c50086075818a803f00ac018400b828201b426c800b00aa03ec0a2816904920f6400f8021097623ec07640218112390472586d9019638ea00fc06d01f6025475787b8801701b426c814101060084586895501ba0734020801f116201bc00580bb1c9638ec0658e4080df01b4037849917e60252010c06f004212340048121016a1dbc3a280950c561ee2010c08300de01840a0807b001600845f580910111008603684d901760082044c0fd1c9501ee037808900f601b2044c061016a00c432d8088812302d40444021816a02b403c80ed080e17e4010408380da136425e407b835e0252037c5d90b76123c03684d9028212f400480fb03ee3922036c06d02a601bc1868b0d0c1e12942ec85bb091e002403d406f80da054c25285d9061a16ec029848e80db0504036806f0122001c049406f894a01bc248819108e501be02a810b00a6020a036c14100de024425284ef061a01b404e406f816a025400380a710b21294566806f123d029e0a08b9301261294186809d81062c340048c951c92039c7214093816a02544ca8acd123e02845624091959a26542558acb1d0a2b22044c43f046d020e58680d080db12945a3806d02c901ee0a3800a80df174c42c806f08d212646558567194e1d7c5f9899480df216424c8007037e265c3af819b173e252c05b80d50ff901a607b881a80bb031409c400d801a15cc4cd400d801a15cc0c3400d812a0d0c1b485771dda017418e82eb1e820d0c1b5818505a229ec006400f8256003a032c0cd001d018e048800e80c3175c007405380a602d40bc8d3a80bf03dc3ef40478b86011c00e405590b213b40a2816912b10016031800480a3247c027d0151329011e04486fe8073161c2258f68806f3da422180a880570254059814b034d003e76e800e80433eb422f400f812a3d2410280211e96001c015899f15be00847a58007001e117c0f0855f111a0574083822317b900ae0108007015e2674653857315b50086010802b0ebe1ec406f809480430084007816d05ba057a010cf49006e07d45868955007200846cc80cb1b3d00867a4803703ea2c3401c89550042358c0658d6a804300dc5868f49027e008201ccd651b3604fc6984037816a177c45482571a163d245c980c90df900ae7a5800f012a1ee456681af0bbe1264272401b81c604da008c0930b26234402f400f9e922e4c2ef84a5016a006c015803700222ffc05a85df094a006c0938001001e194c0a4816a8023177c25280b5003600ac0418001072a00dc0278011008e006c2ef84a50002136401c8d64809f1b0405a86d7045208b404e82850e4500e636080691c4a33e40a4803902d604bc6cd813f02e6061438a80c50b35011e1098527194e0252015c0b50bbe129400d802a806f02d42ef84a50036049c0008021072a020c1a18151008e03fc0a1401b803605fc7a485df094a04740bf801b006e01442ef84ed094a01540bb804e80ab006c02a8f490bbe05fc01b8051004213b42ed85bd02e2000426c806100163dfc19b85110259013e7a485df000202d40a4814106323dfc027855680c331fc6b086091b2d01462ef80b50e8a3d2425281011ff2307c09240378bbe05fc00d84ed016a22a4078807a80373d242ef817f02aa05c425280b503062e4c2ed85b900de00dc00d88a91ff201440924037926e145c5d888d08037177c03084a5006e115c00d40619c5638a40538c80806f136403080d9191200dc032406f8bbe12947288fb71ce2018400d85df094a000405c806f020901860008d0b0f7208143d880610f6d060e27685de82ff177c36084a5016a13b412d417d813606ac7b6412f9c52293c6414025804a19dc097407580ea00520bbc1fb19c905be07b881880db11c42474017802e01b2083c017020d011e00b80468223005c08840d3802e034a0b6c0170f09))) (q (q (ReplayFast.packedGroup 5 0x2c003801707761d1400d8003004a050471e8be51c72018400a80631bee024408b8e36802b00140058003028200940038017077600543a280551b46256c02d81191add0056005800308ae157422a8015011639447bf85d30266011a00ac00b000624a43a28095118a1c6c3f74013800e002a007c00501f1002e007800b0f72004c007800b0fae025405a87450ece0d0c3ea832b019d004e05a800f0e8a0254021875e801f02d40028013001e04340058a9f000a003c009810d153a00140078013021a050c00a8ff3000a2a6a007c8c5001624a400783430129003e002801900260404493890f02121fbc00f8edd040a025401080c11242003c1cf806505920af441b4021800a0164051401f800a078402c812080370014061890e8033002c49488c500aa249c2d98055185e329c0694013816a004c0058925003224a41b68e85124d006649481150129005e002802c802701c400b80131e82266c3358305129616c417485ad0101005e7a08015800a261a009cf41133e002e7c084990016004c00a8017000a2d340a14017800a00044b6804f152900560058095016a0004200891e802700140058001016a005c02b400b9f02126405a87450016006c5a6810f0e2d002e04a87b71f02002c00a876f016a1d1424c80010ba219d404c87608017004c3db80950026002c3af80050002006400d882909921cb4415876e8037001408d4019816a1d147a0810f016a1d1400087171052132401440139f02126400080b5012a25b400280511529002e00587b7012a000456580050ba217ac10680e8801702540028001016a002c54a891f009e00043d7400b800a002c7c084990ba22fcc3d080130cc61c4c397400b800202d40058745123e005e2008094801702540028f810932002c000801708021e8423687e50f2d005e0028a95009e11b43f2879a8017001400080b5152e002c48f87bf202a26b2005c095000a2a5c2e8820d0f6100260358005800a0064015801f0ba602d400b800b0012188404f849502c2187a004c01f000a174c234886e800b002c002801f0ba611a40018b7b016a01fc0768019004200ac00b849500122acc19740098056005c00c8495003e02d40bd80e1000b006400f85d308d2008401580b50076005c00585e5064e117c0ae84130786188404f849502f604ec00d8a4112aa0024026861f004e0974002813d1a3636546c28cd91b1a00fc0438134803300ac00f85d308d2002c2f28035006e00bc00c8b7b009203b200cc0370076007c2e985d9091a00ac05a8d3b008a00cc018801710aa012c234800b0006006422f823d0786162c002813c806f00ac00f80b50ba6) (ReplayFast.packedGroup 4 0x23c3d7401b800e003400d87c7202a26c200dc007001a06ac00d81390ec5006e00d80950142001a00dc007001a2bec00d87d2800b00140744027800a2a52012c00513ad008e002898c80430014553401f800a262a00cc0051095005e0028ab0802b00144a4400f800a005c003800f01ee06ac717400f8016000c00b8015012a001c00780190e4202843864019835604e4003400f800a000c007881300d2047c0ea8ca70dd6159c0f78cab00bd005e0028015000e048c00b881500ba1c6200bc005003d00560028021002a0064006882f00aa001c09180171f061c64093814d01ae346c0c684868043001400a801f8246001c087800d169a005e24c80c310b21f1a00ac00b000a003400a816f03560014006816f000e084c242401588ae001425388588023001422b8010801b003400b80050286002c0018014802f005c003801b002e026c003800d03563bac00581290a160014189401b821a030c03b4015802a2a7a00bc00d0016000c0098095002a2b4a006c00d0026265a006c00b02fa001404d8003132200342e6811f0be6023407a802312f900560068ca6800f001404a8745000e247c24d8bf2800f00143a2800b000e006c00a80bf0032005c6218005090e02fa00cc4570015005600584570e8a006c0058007002a1f3c4904015800a)) (q (ReplayFast.packedGroup 3 0x15fc2c08067003a02ac80782ad03d23ed40634009812a00240008859093200140d5800703323ed4003800d019e1c92004c0010016216424c800f016e001400180070356121c086873b19be1dba002c0090002003c0058597000a002c2e985d90932001c04a800d002e006c013801f016e006406781ef173e005200fcfdb01610066003800d019e006200dc5d30bb2126400587cf0282006c00f8cab08ae39442bf8046803f028400c401b83de2e7c0124017812a001c00680cf003d00060008009001a005c0108095000e02840114001812a003400d85d1000200a43e3820d15e900a60018001001a001c0d581390fa2) (ReplayFast.packedGroup 2 0x2d40098007012a003c00080050016000c42c84990012003400881031fea1f343e487350d6e1dba008c00b08ae00140048a87018a001c09c87b0801b002c00780b100020154655801100ce007472840098002002c42c8499000a01540078007035600240588cab0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26143 : (runProg 6 (evenMask 217) (s26143,get4 s26143 0) p26143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h100 h104 h107 h110 h116 h117 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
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
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s26143 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4979 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),(R Z5590 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1895,(R Z6668 u116 116),Z1895,Z1895⟩,⟨(R Z3261 u128 128),(R Z7616 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z267,(R Z5257 u100 100),Z267,Z267⟩,⟨Z1118,Z5714,Z1118,Z1118⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6840 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3645⟩,⟨⟨Z440,(R Z5360 u100 100),Z440,Z440⟩,⟨Z1288,Z5861,Z1288,Z1288⟩,⟨(R u121 Z2547 121),Z7009,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4669⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5456 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z6316,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2858,(R Z7288 u116 116),Z2858,Z2858⟩,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5021 u43 43) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),Z5626,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1954 104),Z6741,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3373,Z7705,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5284 u43 43) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5764 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2260,Z6863,Z2260,Z2260⟩,Z3854⟩,⟨⟨Z486,(R (R Z5384 u43 43) u107 107),Z486,Z486⟩,⟨(R u124 Z1433 124),Z6016,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2620,(R Z7093 u116 116),Z2620,Z2620⟩,(R Z4750 u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z5481 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z6400,Z1723,Z1723⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7452 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,(R (R (R Z4859 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5205,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5649 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6782,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3427,Z7779,Z3427,Z3427⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5315 u91 91) u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1202,(R (R Z5793 u43 43) u107 107),Z1202,Z1202⟩,⟨Z2429,Z6892,Z2429,Z2429⟩,(R Z4367 u91 91)⟩,⟨⟨Z548,(R Z5414 u117 117),Z548,Z548⟩,⟨Z1559,(R Z6096 u116 116),Z1559,Z1559⟩,⟨Z2672,(R Z7161 u116 116),Z2672,Z2672⟩,(R Z4788 u76 76)⟩,⟨⟨Z799,Z5511,Z799,Z799⟩,⟨(R Z1762 u100 100),Z6484,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2959 121),(R Z7486 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5235 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6810,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3519,(R Z7849 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5342,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1225 84),Z5817,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6957 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u77 Z637 77),(R Z5435 u91 91),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1604 u91 91),Z6184,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u126 Z2816 126),(R Z7248 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4806 u76 76) u91 91)⟩,⟨⟨(R u65 Z851 65),Z5561,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z6564 u28 28) u116 116),Z1822,Z1822⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4928 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4986,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z906 84),(R (R Z5599 u43 43) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1919 u69 69),Z6713,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3322,Z7639,Z3322,Z3322⟩⟩,⟨⟨Z272,(R (R Z5268 u43 43) u107 107),Z272,Z272⟩,⟨(R Z1126 u94 94),(R (R Z5720 u43 43) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,(R (R Z6846 u28 28) u116 116),Z2164,Z2164⟩,Z3663⟩,⟨⟨Z453,Z5366,Z453,Z453⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5960,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2576,Z7038,Z2576,Z2576⟩,Z4699⟩,⟨⟨(R u7 Z714 7),(R Z5465 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z6344 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2869,Z7416,Z2869,Z2869⟩,(R (R Z4841 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5037,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z5632,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1966 104),(R Z6746 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3382,(R Z7741 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z316 7),Z5291,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5776,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,Z6868,Z2295,Z2295⟩,(R (R (R Z4014 u43 43) u76 76) u107 107)⟩,⟨⟨(R Z490 u76 76),(R (R Z5389 u43 43) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1458,Z6032,Z1458,Z1458⟩,⟨Z2633,Z7119,Z2633,Z2633⟩,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z771,(R Z5485 u91 91),Z771,Z771⟩,⟨Z1734,Z6416,Z1734,Z1734⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7459 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5211 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R (R Z5659 u100 100) u117 117),Z1025,Z1025⟩,⟨(R u71 Z2019 71),Z6786,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3470,(R Z7792 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z337 7),(R Z5321 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5798 u43 43) u107 107) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2441,Z6897,Z2441,Z2441⟩,(R Z4405 u117 117)⟩,⟨⟨Z555,(R Z5421 u91 91),Z555,Z555⟩,⟨Z1579,Z6116,Z1579,Z1579⟩,⟨(R (R Z2690 u20 20) u60 60),(R Z7192 u28 28),(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩,(R Z4792 u76 76)⟩,⟨⟨(R Z807 u76 76),Z5515,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1787 u43 43),Z6500,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2963 121),Z7505,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨Z141,Z5240,Z141,Z141⟩,⟨Z1079,(R Z5682 u100 100),Z1079,Z1079⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z6816 u116 116),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,Z3546⟩,⟨⟨(R u1 Z396 1),Z5347,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R Z5824 u117 117),Z1235,Z1235⟩,⟨Z2487,Z6978,Z2487,Z2487⟩,(R (R Z4518 u43 43) u107 107)⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R Z5439 u91 91) u117 117),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6200,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2826,(R Z7254 u28 28),Z2826,Z2826⟩,(R (R Z4812 u76 76) u91 91)⟩,⟨⟨Z864,(R Z5568 u117 117),Z864,Z864⟩,⟨Z1832,Z6580,Z1832,Z1832⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R Z7589 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4995 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z5609,Z935,Z935⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6721 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z3326,(R (R Z7650 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z290,(R Z5273 u117 117),Z290,Z290⟩,⟨(R u7 Z1135 7),Z5742,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6852,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3756⟩,⟨⟨Z461,Z5375,Z461,Z461⟩,⟨(R (R Z1337 u94 94) u122 122),Z5980,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2605,(R Z7051 u116 116),Z2605,Z2605⟩,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z5472 u91 91),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u65 Z1700 65),Z6360,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2875 u117 117),Z7437,(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R (R (R Z4845 u76 76) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5196 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z5637,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1990 7),Z6755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3388,(R (R Z7752 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z321 71),(R Z5303 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5782,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z6881 u116 116),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,(R (R Z4217 u43 43) u107 107)⟩,⟨⟨(R Z515 u43 43),Z5396,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z6052,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R Z2660 u116 116),(R Z7130 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4776 u76 76)⟩,⟨⟨Z779,(R Z5494 u91 91),Z779,Z779⟩,⟨Z1746,(R Z6444 u116 116),Z1746,Z1746⟩,⟨(R u57 Z2946 57),(R Z7466 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4870 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5216 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z5666 u100 100),Z1038,Z1038⟩,⟨(R u104 Z2058 104),(R Z6791 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3491,Z7800,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z361 71),Z5327,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),(R (R Z5804 u43 43) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2450 u107 107),Z6903,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z4427⟩,⟨⟨Z564,(R Z5425 u91 91),Z564,Z564⟩,⟨Z1588,(R Z6132 u28 28),Z1588,Z1588⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7200 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4796 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),Z6524,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7515,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩,(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5246,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5695 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),Z6822,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3609⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z5352 u100 100),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u57 Z1248 57),(R Z5832 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2507,Z6985,Z2507,Z2507⟩,Z4543⟩,⟨⟨Z652,(R (R Z5446 u91 91) u100 100),Z652,Z652⟩,⟨Z1638,Z6224,Z1638,Z1638⟩,⟨Z2830,Z7261,Z2830,Z2830⟩,(R Z4825 u76 76)⟩,⟨⟨Z883,(R Z5577 u117 117),Z883,Z883⟩,⟨Z1871,Z6604,Z1871,Z1871⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7594 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5016,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R (R Z5620 u43 43) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6735,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3355,(R Z7690 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z5279 u43 43) u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1143 7),(R (R Z5756 u43 43) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z6856,Z2242,Z2242⟩,Z3800⟩,⟨⟨Z476,Z5379,Z476,Z476⟩,⟨Z1358,Z5996,Z1358,Z1358⟩,⟨(R Z2611 u122 122),Z7078,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R (R Z5476 u43 43) u91 91) u107 107),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1706,Z6376,Z1706,Z1706⟩,⟨Z2885,(R Z7445 u28 28),Z2885,Z2885⟩,(R Z4851 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5200,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),(R Z5643 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1996 7),Z6761,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3415,Z7772,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z329 71),(R Z5309 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,(R (R Z5789 u43 43) u107 107),Z1184,Z1184⟩,⟨Z2401,Z6888,Z2401,Z2401⟩,(R Z4266 u100 100)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5405,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R Z2664 u116 116),(R Z7150 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4781 u76 76)⟩,⟨⟨Z787,(R Z5502 u91 91),Z787,Z787⟩,⟨Z1758,Z6460,Z1758,Z1758⟩,⟨(R u121 Z2955 121),(R Z7472 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4875 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5222,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R (R Z5672 u43 43) u100 100) u107 107),Z1054,Z1054⟩,⟨(R u104 Z2071 104),(R Z6796 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3503,Z7827,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z365 71),Z5337,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1221 84),(R (R Z5810 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2454,(R Z6944 u116 116),Z2454,Z2454⟩,Z4467⟩,⟨⟨(R u77 Z629 77),(R (R Z5431 u91 91) u100 100),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R Z1600 u91 91),Z6160,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2809 126),Z7220,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R Z4801 u76 76) u91 91) u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R Z5552 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6540 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R Z7524 u28 28),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128)⟩,Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5251 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5706 u100 100),Z1108,Z1108⟩,⟨(R Z2131 u107 107),Z6832,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3635⟩,⟨⟨(R u65 Z427 65),(R Z5356 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5854,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2518 57),(R Z6994 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4598 u43 43) u107 107)⟩,⟨⟨(R u77 Z679 77),(R (R Z5451 u91 91) u100 100),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6300,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2843,Z7275,Z2843,Z2843⟩,(R Z4832 u76 76)⟩,⟨⟨(R u84 Z892 84),(R Z5583 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1885,Z6644,Z1885,Z1885⟩,⟨Z3257,Z7598,Z3257,Z3257⟩,(R (R Z4954 u91 91) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4981,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z5591 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1897,Z6672,Z1897,Z1897⟩,⟨Z3263,(R Z7628 u116 116),Z3263,Z3263⟩⟩,⟨⟨Z268,(R (R Z5259 u43 43) u107 107),Z268,Z268⟩,⟨Z1121,(R (R Z5717 u43 43) u107 107),Z1121,Z1121⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6841 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3647⟩,⟨⟨Z443,(R Z5362 u100 100),Z443,Z443⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5863 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2548 121),(R Z7014 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4679 u117 117)⟩,⟨⟨Z705,(R Z5457 u91 91),Z705,Z705⟩,⟨(R u1 Z1666 1),Z6324,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2859,Z7404,Z2859,Z2859⟩,(R (R Z4838 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5022 u43 43) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R Z5628 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,Z6742,Z1957,Z1957⟩,⟨Z3375,(R Z7728 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z310 7),Z5287,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z5765,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2264 u43 43),Z6865,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3866⟩,⟨⟨(R Z487 u76 76),(R (R Z5385 u43 43) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u124 (R u84 Z1435 84) 124),Z6020,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨Z2623,(R Z7097 u28 28),Z2623,Z2623⟩,(R Z4768 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5482 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z6404,Z1724,Z1724⟩,⟨(R u104 Z2907 104),Z7453,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5208 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5651,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6783 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3428,(R Z7780 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z334,(R Z5317 u91 91),Z334,Z334⟩,⟨(R Z1203 u20 20),(R (R Z5795 u43 43) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2430,Z6893,Z2430,Z2430⟩,Z4371⟩,⟨⟨Z550,Z5416,Z550,Z550⟩,⟨Z1560,Z6100,Z1560,Z1560⟩,⟨Z2678,(R Z7168 u116 116),Z2678,Z2678⟩,(R Z4789 u76 76)⟩,⟨⟨Z800,(R (R Z5512 u43 43) u107 107),Z800,Z800⟩,⟨(R Z1764 u100 100),(R Z6488 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2960 121),(R Z7488 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5236,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5677 u43 43) u100 100) u107 107),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6811,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3521⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5343 u43 43) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1226 84),Z5818,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z6961 u28 28),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,(R Z4494 u100 100)⟩,⟨⟨(R u77 Z641 77),(R Z5436 u91 91),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R Z1605 u91 91),Z6188,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u126 Z2818 126),(R Z7249 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4808 u76 76) u91 91)⟩,⟨⟨(R u65 Z853 65),(R Z5562 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z6568 u28 28),Z1826,Z1826⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4987 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z915,Z5600,Z915,Z915⟩,⟨(R (R Z1920 u69 69) u117 117),Z6717,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z3323,(R Z7641 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z287,Z5269,Z287,Z287⟩,⟨(R Z1128 u94 94),(R (R Z5724 u43 43) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2166,(R Z6847 u28 28),Z2166,Z2166⟩,Z3665⟩,⟨⟨Z454,Z5367,Z454,Z454⟩,⟨Z1322,Z5964,Z1322,Z1322⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7042,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4734 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5467 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6348,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2872 u117 117),Z7427,(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R (R Z4842 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5038 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),Z5633,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1969,Z6749,Z1969,Z1969⟩,⟨Z3384,(R (R Z7746 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z317 7),Z5292,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5778,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2306,Z6878,Z2306,Z2306⟩,(R Z4205 u100 100)⟩,⟨⟨(R Z492 u76 76),Z5390,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6036,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2652,(R Z7126 u116 116),Z2652,Z2652⟩,(R Z4773 u76 76)⟩,⟨⟨Z774,(R Z5487 u91 91),Z774,Z774⟩,⟨Z1735,Z6424,Z1735,Z1735⟩,⟨(R u57 Z2940 57),Z7460,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5212 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R Z5660 u100 100),Z1027,Z1027⟩,⟨(R u71 Z2021 71),Z6787,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3471,(R Z7794 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5323 u91 91) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),(R (R Z5799 u43 43) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2443,Z6898,Z2443,Z2443⟩,(R Z4406 u117 117)⟩,⟨⟨Z557,(R (R (R Z5422 u43 43) u91 91) u107 107),Z557,Z557⟩,⟨Z1581,Z6120,Z1581,Z1581⟩,⟨(R (R Z2692 u20 20) u60 60),Z7193,(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩,(R Z4793 u76 76)⟩,⟨⟨(R Z809 u76 76),Z5516,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1788,Z6504,Z1788,Z1788⟩,⟨(R (R u121 Z2964 121) u122 122),Z7508,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4891 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5241,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1082,(R Z5687 u100 100),Z1082,Z1082⟩,⟨Z2083,Z6817,Z2083,Z2083⟩,Z3547⟩,⟨⟨(R u1 Z401 1),(R Z5348 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1239 57),(R Z5828 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2489 104),(R Z6980 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4530⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z5440 u91 91),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6204,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2827,(R (R Z7255 u28 28) u116 116),Z2827,Z2827⟩,(R Z4813 u76 76)⟩,⟨⟨Z869,Z5571,Z869,Z869⟩,⟨Z1833,Z6592,Z1833,Z1833⟩,⟨Z3211,(R Z7590 u28 28),Z3211,Z3211⟩,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5002,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R (R Z5617 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,Z6724,Z1924,Z1924⟩,⟨Z3351,(R Z7651 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z293,Z5276,Z293,Z293⟩,⟨(R u7 Z1137 7),(R (R Z5753 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u122 122),Z6853,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3757⟩,⟨⟨Z462,Z5376,Z462,Z462⟩,⟨(R (R Z1339 u94 94) u122 122),Z5984,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7071,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R Z4740 u76 76)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R Z6364 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2876,Z7440,Z2876,Z2876⟩,(R (R Z4846 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5197,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R Z5639 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),Z6756,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3390,(R Z7753 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z322 71),Z5304,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5783 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u77 Z2334 77),Z6884,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z4222⟩,⟨⟨(R Z518 u43 43),Z5397,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u77 Z1485 77),Z6056,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R Z2661 u116 116),(R (R Z7135 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4777 u76 76)⟩,⟨⟨Z780,(R Z5496 u91 91),Z780,Z780⟩,⟨Z1755,Z6448,Z1755,Z1755⟩,⟨(R u57 Z2947 57),Z7468,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4871 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5217 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R (R Z5668 u100 100) u117 117),Z1044,Z1044⟩,⟨(R u104 Z2059 104),Z6792,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3498,(R Z7801 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z362 71),(R Z5328 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1215 84),(R (R Z5806 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2451,Z6905,Z2451,Z2451⟩,Z4438⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5426 u91 91),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1589,Z6136,Z1589,Z1589⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7203,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4798 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5525 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6528 u116 116),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7518,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,(R Z4897 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5247 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5698 u100 100) u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),(R Z6827 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3611⟩,⟨⟨(R u65 Z421 65),(R Z5353 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R Z5834 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2509 57),Z6988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4551⟩,⟨⟨Z663,(R (R Z5447 u91 91) u100 100),Z663,Z663⟩,⟨Z1640,(R Z6228 u116 116),Z1640,Z1640⟩,⟨Z2836,Z7269,Z2836,Z2836⟩,(R Z4828 u76 76)⟩,⟨⟨(R Z885 u20 20),Z5578,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1874,Z6620,Z1874,Z1874⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z7595 u28 28) u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5017 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R (R Z5621 u43 43) u107 107) u117 117),Z943,Z943⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6737,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3357,(R (R Z7695 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5280 u43 43) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,Z6859,Z2253,Z2253⟩,Z3823⟩,⟨⟨Z483,Z5381,Z483,Z483⟩,⟨(R (R Z1363 u28 28) u155 155),Z6000,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7080 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1712,Z6380,Z1712,Z1712⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7446 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5644,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1997 7),(R Z6762 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3422,Z7773,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z330 71),Z5311,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1196,(R (R Z5790 u43 43) u107 107),Z1196,Z1196⟩,⟨Z2404,Z6889,Z2404,Z2404⟩,Z4274⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5407,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1554,Z6076,Z1554,Z1554⟩,⟨Z2665,Z7154,Z2665,Z2665⟩,(R Z4783 u76 76)⟩,⟨⟨Z788,(R (R Z5505 u91 91) u117 117),Z788,Z788⟩,⟨(R Z1759 u100 100),Z6464,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2956 121),Z7473,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5226 u43 43) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u69 69),(R (R (R Z5673 u43 43) u100 100) u107 107),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z2072 104),Z6799,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3505,(R Z7828 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z366 71),Z5339,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1222,Z1222⟩,⟨Z2461,(R Z6949 u28 28),Z2461,Z2461⟩,(R Z4470 u100 100)⟩,⟨⟨(R u77 Z631 77),(R Z5432 u91 91),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R Z1601 u91 91),Z6168,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u126 Z2812 126),Z7227,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4802 u76 76) u91 91)⟩,⟨⟨(R u65 Z845 65),(R (R Z5554 u43 43) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),(R Z6544 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R Z7529 u28 28) u116 116),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩,Z4924⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5252 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R (R Z5708 u43 43) u107 107),Z1109,Z1109⟩,⟨Z2136,Z6835,Z2136,Z2136⟩,Z3641⟩,⟨⟨(R u65 Z428 65),(R Z5357 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5856,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2535 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4603 u43 43) u107 107)⟩,⟨⟨(R u77 Z680 77),(R (R Z5453 u91 91) u100 100),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6304,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2848,(R Z7276 u116 116),Z2848,Z2848⟩,(R Z4833 u76 76)⟩,⟨⟨(R u84 Z894 84),(R Z5587 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1888,(R Z6648 u116 116),Z1888,Z1888⟩,⟨(R Z3258 u128 128),Z7601,(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4956 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4982 u43 43) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z5592 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1898,Z6700,Z1898,Z1898⟩,⟨Z3318,(R Z7633 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z269,Z5263,Z269,Z269⟩,⟨(R Z1123 u94 94),(R (R Z5718 u43 43) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6844 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3649⟩,⟨⟨Z446,Z5363,Z446,Z446⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5867,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2556 u117 117),(R Z7020 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4683⟩,⟨⟨(R u7 Z710 7),(R Z5463 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z6328,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2860,(R Z7409 u116 116),Z2860,Z2860⟩,(R (R Z4839 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),Z5629,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1962 104),Z6744,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3376,(R Z7734 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z312 7),(R Z5288 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),Z5767,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u124 Z2280 124),Z6866,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3868⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5386 u43 43) u107 107) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R Z6024 u116 116),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨Z2629,(R Z7105 u116 116),Z2629,Z2629⟩,(R (R Z4769 u76 76) u91 91)⟩,⟨⟨Z758,(R Z5483 u91 91),Z758,Z758⟩,⟨Z1726,Z6408,Z1726,Z1726⟩,⟨(R u104 Z2914 104),Z7454,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5209 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R (R Z5654 u43 43) u100 100) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6784,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3430,Z7781,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5318 u43 43) u91 91) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),(R (R Z5796 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2435,Z6894,Z2435,Z2435⟩,Z4379⟩,⟨⟨Z551,(R Z5418 u91 91),Z551,Z551⟩,⟨Z1566,Z6104,Z1566,Z1566⟩,⟨(R (R Z2688 u20 20) u60 60),(R Z7170 u116 116),(R (R Z2688 u20 20) u60 60),(R (R Z2688 u20 20) u60 60)⟩,(R (R (R Z4790 u43 43) u76 76) u107 107)⟩,⟨⟨(R Z805 u76 76),Z5513,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1765,Z6492,Z1765,Z1765⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4886 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5238 u43 43) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R (R Z5679 u43 43) u100 100) u107 107),Z1076,Z1076⟩,⟨(R u104 Z2080 104),Z6812,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3524⟩,⟨⟨Z387,Z5344,Z387,Z387⟩,⟨(R u84 Z1227 84),(R Z5819 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6972 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4502 u100 100)⟩,⟨⟨(R u77 Z644 77),(R Z5437 u91 91),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1606,Z6192,Z1606,Z1606⟩,⟨(R Z2821 u117 117),(R Z7250 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R (R Z4809 u76 76) u91 91) u117 117)⟩,⟨⟨(R u65 Z854 65),Z5563,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z6572,Z1827,Z1827⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7587,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4988,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5602,Z917,Z917⟩,⟨(R (R Z1921 u69 69) u117 117),Z6719,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z3324,(R Z7644 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z288,Z5271,Z288,Z288⟩,⟨Z1129,Z5738,Z1129,Z1129⟩,⟨Z2177,Z6848,Z2177,Z2177⟩,Z3725⟩,⟨⟨Z456,(R Z5369 u117 117),Z456,Z456⟩,⟨Z1328,Z5972,Z1328,Z1328⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7043 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4736 u76 76) u91 91)⟩,⟨⟨(R u7 Z723 7),(R Z5468 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z6352,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2873 u117 117),(R Z7432 u116 116),(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1002 84),(R Z5634 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1975 u110 110),Z6753,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3385,(R Z7747 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z319 71),Z5298,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5779 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R Z6879 u116 116),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,(R Z4206 u100 100)⟩,⟨⟨Z499,Z5392,Z499,Z499⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z6044,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2657,(R Z7128 u28 28),Z2657,Z2657⟩,(R Z4774 u76 76)⟩,⟨⟨Z775,(R Z5488 u91 91),Z775,Z775⟩,⟨Z1743,Z6428,Z1743,Z1743⟩,⟨(R u57 Z2941 57),Z7461,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4868 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,(R (R (R Z5663 u43 43) u100 100) u107 107),Z1030,Z1030⟩,⟨(R u71 Z2022 71),Z6789,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3472,(R Z7796 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z340 7),(R Z5324 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R (R Z5801 u43 43) u107 107),Z1210,Z1210⟩,⟨(R Z2448 u107 107),(R Z6899 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,(R Z4407 u117 117)⟩,⟨⟨Z559,(R Z5423 u91 91),Z559,Z559⟩,⟨Z1582,Z6124,Z1582,Z1582⟩,⟨Z2735,Z7195,Z2735,Z2735⟩,(R Z4794 u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z5517 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1789 u43 43),Z6508,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z3029 57),(R Z7510 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4893 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z5243 u117 117),Z163,Z163⟩,⟨Z1088,(R (R Z5689 u100 100) u117 117),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3548⟩,⟨⟨(R u1 Z402 1),Z5349,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),Z5829,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2498 104),(R Z6982 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4531⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z5443 u91 91) u100 100),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6208,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2828,(R Z7256 u28 28),Z2828,Z2828⟩,(R (R Z4814 u76 76) u100 100)⟩,⟨⟨Z873,(R Z5573 u117 117),Z873,Z873⟩,⟨Z1834,(R Z6596 u116 116),Z1834,Z1834⟩,⟨Z3230,(R Z7591 u28 28),Z3230,Z3230⟩,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5006,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R (R Z5618 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z6731,Z1931,Z1931⟩,⟨Z3352,Z7659,Z3352,Z3352⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z5277 u43 43) u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1139 7),(R (R Z5754 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6854 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3795⟩,⟨⟨Z472,Z5377,Z472,Z472⟩,⟨(R (R Z1340 u94 94) u122 122),Z5988,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7072 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z4741 u76 76)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z6368,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2877 u117 117),(R Z7442 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5198,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z5640,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),Z6757,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3412,(R (R Z7768 u28 28) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z327 71),Z5306,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z5785 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u77 Z2336 77),Z6886,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z4231⟩,⟨⟨(R Z519 u43 43),Z5398,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u77 Z1487 77),Z6060,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2662 u116 116),Z7144,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4778 u76 76)⟩,⟨⟨Z782,(R Z5498 u91 91),Z782,Z782⟩,⟨Z1756,Z6452,Z1756,Z1756⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7470,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5218 u91 91) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5669 u100 100),Z1046,Z1046⟩,⟨(R u104 Z2064 104),Z6794,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3500,(R Z7813 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z363 71),Z5332,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2452 u107 107),Z6906,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z4447⟩,⟨⟨(R u77 Z626 77),(R (R Z5427 u91 91) u117 117),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1594,Z6144,Z1594,Z1594⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7204,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R Z4799 u76 76) u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z5531 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),Z6532,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z3055 121),(R Z7520 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4898 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z5249 u43 43) u100 100) u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1103,(R Z5701 u100 100),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6829 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3613⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5838,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2512 57),(R Z6990 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4554 u43 43) u107 107)⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R Z5449 u91 91) u100 100),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1649,Z6232,Z1649,Z1649⟩,⟨Z2839,(R Z7270 u116 116),Z2839,Z2839⟩,(R (R (R Z4829 u43 43) u76 76) u107 107)⟩,⟨⟨(R Z887 u20 20),Z5580,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1879,Z6628,Z1879,Z1879⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7596 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5018,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z944 84),(R (R Z5622 u43 43) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z1951 104),(R Z6738 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3359,(R Z7696 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R Z5758 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2255,Z6860,Z2255,Z2255⟩,Z3824⟩,⟨⟨Z484,(R (R Z5382 u43 43) u107 107),Z484,Z484⟩,⟨(R (R Z1364 u28 28) u155 155),Z6004,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2613,Z7083,Z2613,Z2613⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1713,Z6392,Z1713,Z1713⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7450 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5203,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5646,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6779,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3424,(R Z7774 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z331 71),(R Z5313 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,(R (R Z5791 u43 43) u107 107),Z1197,Z1197⟩,⟨(R Z2423 u43 43),Z6890,(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5409,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1557,Z6080,Z1557,Z1557⟩,⟨Z2667,Z7155,Z2667,Z2667⟩,(R (R Z4784 u76 76) u91 91)⟩,⟨⟨Z794,(R Z5507 u91 91),Z794,Z794⟩,⟨(R Z1760 u100 100),Z6468,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2957 121),(R Z7477 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4880 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5231 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5674 u43 43) u100 100) u107 107),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 Z2076 104),(R Z6804 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3506,(R Z7830 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5340 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1223,(R (R (R Z5813 u43 43) u107 107) u117 117),Z1223,Z1223⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6952,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4473 u100 100)⟩,⟨⟨(R u77 Z632 77),(R Z5433 u91 91),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R Z1602 u91 91),Z6176,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u126 Z2813 126),Z7239,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4803 u76 76) u91 91)⟩,⟨⟨(R u65 Z847 65),(R (R Z5556 u43 43) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z6548 u28 28),Z1820,Z1820⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),Z7539,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩,Z4926⟩⟩,⟨⟨⟨Z247,(R (R Z5254 u100 100) u117 117),Z247,Z247⟩,⟨Z1114,Z5709,Z1114,Z1114⟩,⟨Z2145,(R Z6837 u116 116),Z2145,Z2145⟩,Z3642⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5358 u100 100),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 Z1280 121),(R Z5857 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2541 121),(R Z7000 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4610 u43 43) u107 107)⟩,⟨⟨(R u77 Z683 77),(R Z5454 u91 91),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6308,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2856,Z7277,Z2856,Z2856⟩,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z897,(R Z5588 u100 100),Z897,Z897⟩,⟨Z1893,Z6652,Z1893,Z1893⟩,⟨(R Z3259 u128 128),(R Z7603 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R (R (R Z4957 u43 43) u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4985,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),(R Z5597 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1902,Z6708,Z1902,Z1902⟩,⟨Z3319,Z7636,Z3319,Z3319⟩⟩,⟨⟨Z270,Z5267,Z270,Z270⟩,⟨(R Z1124 u94 94),(R (R Z5719 u43 43) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6845 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3651⟩,⟨⟨Z452,(R (R Z5364 u43 43) u107 107),Z452,Z452⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5956,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2560,(R Z7034 u116 116),Z2560,Z2560⟩,Z4691⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z6340,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2868,(R Z7413 u28 28),Z2868,Z2868⟩,(R (R (R (R Z4840 u43 43) u76 76) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5036,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z5631,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1963 104),Z6745,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3378,(R (R Z7739 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z315 7),Z5289,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z5774,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6867 u116 116),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z489 u76 76),(R (R Z5387 u43 43) u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1447,Z6028,Z1447,Z1447⟩,⟨Z2632,Z7107,Z2632,Z2632⟩,(R Z4771 u76 76)⟩,⟨⟨Z770,(R (R Z5484 u91 91) u117 117),Z770,Z770⟩,⟨Z1729,(R Z6412 u28 28),Z1729,Z1729⟩,⟨(R u104 Z2920 104),Z7457,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5210 u91 91) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,(R Z5656 u100 100),Z1024,Z1024⟩,⟨(R u71 Z2018 71),Z6785,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3469,Z7783,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z336 7),(R Z5319 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1206,(R (R Z5797 u43 43) u107 107),Z1206,Z1206⟩,⟨Z2437,Z6895,Z2437,Z2437⟩,Z4399⟩,⟨⟨Z553,(R Z5420 u91 91),Z553,Z553⟩,⟨Z1574,Z6112,Z1574,Z1574⟩,⟨(R Z2689 u20 20),Z7191,(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4791 u76 76)⟩,⟨⟨(R Z806 u76 76),Z5514,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1771,(R Z6496 u28 28),Z1771,Z1771⟩,⟨(R u121 Z2962 121),(R Z7502 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5239,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5680 u100 100),Z1077,Z1077⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6815,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3545⟩,⟨⟨(R u1 Z389 1),Z5346,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,Z5820,Z1232,Z1232⟩,⟨(R u104 Z2485 104),Z6975,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4514⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5438 u91 91),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1614,(R Z6196 u28 28),Z1614,Z1614⟩,⟨Z2825,(R Z7253 u28 28),Z2825,Z2825⟩,(R (R Z4810 u76 76) u91 91)⟩,⟨⟨(R u65 Z856 65),Z5565,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6576,Z1828,Z1828⟩,⟨(R u126 Z3197 126),(R Z7588 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4937 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4993 u43 43) u100 100) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,(R (R Z5608 u43 43) u107 107),Z932,Z932⟩,⟨(R (R Z1922 u69 69) u117 117),Z6720,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3325,(R Z7645 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z289,Z5272,Z289,Z289⟩,⟨(R u7 Z1132 7),Z5740,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6849,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3754⟩,⟨⟨Z459,(R (R Z5373 u43 43) u107 107),Z459,Z459⟩,⟨(R (R Z1336 u94 94) u122 122),Z5976,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7049,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4738 u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z5469 u91 91) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z6356,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2874 u117 117),Z7435,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R Z4844 u76 76) u100 100)⟩⟩,⟨⟨⟨Z35,Z5042,Z35,Z35⟩,⟨(R u84 Z1004 84),Z5635,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,(R Z6754 u28 28),Z1977,Z1977⟩,⟨Z3386,(R Z7751 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z320 71),Z5302,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5780,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z6880,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,Z4211⟩,⟨⟨Z514,Z5394,Z514,Z514⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z6048,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2658,(R Z7129 u28 28),Z2658,Z2658⟩,(R (R (R Z4775 u43 43) u76 76) u107 107)⟩,⟨⟨Z777,(R Z5493 u91 91),Z777,Z777⟩,⟨Z1744,Z6440,Z1744,Z1744⟩,⟨(R u57 Z2945 57),Z7465,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4869 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5214 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5664 u100 100),Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z6790,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3489,Z7799,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z342 7),(R Z5326 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1212,Z1212⟩,⟨(R Z2449 u107 107),Z6900,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4422 u100 100)⟩,⟨⟨Z561,(R Z5424 u91 91),Z561,Z561⟩,⟨Z1583,Z6128,Z1583,Z1583⟩,⟨Z2738,Z7198,Z2738,Z2738⟩,(R (R Z4795 u76 76) u117 117)⟩,⟨⟨Z811,Z5520,Z811,Z811⟩,⟨(R Z1790 u43 43),Z6512,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z3031 57),(R Z7512 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4894 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5244,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5692 u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2115 121),(R Z6819 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3550⟩,⟨⟨(R u65 Z415 65),Z5351,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5831,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6983,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R (R (R Z5445 u43 43) u91 91) u100 100) u107 107),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1637,Z6212,Z1637,Z1637⟩,⟨Z2829,Z7257,Z2829,Z2829⟩,(R (R (R Z4817 u43 43) u76 76) u107 107)⟩,⟨⟨Z882,Z5576,Z882,Z882⟩,⟨Z1838,Z6600,Z1838,Z1838⟩,⟨Z3231,(R Z7593 u28 28),Z3231,Z3231⟩,(R (R Z4943 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5015,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R (R Z5619 u43 43) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6733,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3353,(R Z7689 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z5278 u43 43) u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1141 7),(R (R Z5755 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6855,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3799⟩,⟨⟨Z473,(R Z5378 u117 117),Z473,Z473⟩,⟨Z1355,(R Z5992 u28 28),Z1355,Z1355⟩,⟨(R (R Z2610 u116 116) u122 122),Z7075,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R (R (R Z4742 u43 43) u76 76) u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z6372,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2878,(R Z7444 u28 28),Z2878,Z2878⟩,(R (R (R Z4850 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5199 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),Z5642,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1995 7),Z6760,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3413,Z7769,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z328 71),(R Z5307 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5787,Z1182,Z1182⟩,⟨(R Z2342 u110 110),Z6887,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5404 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1495 u94 94),(R Z6064 u28 28),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2663 u116 116),Z7145,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨Z783,(R (R Z5499 u91 91) u117 117),Z783,Z783⟩,⟨Z1757,(R Z6456 u28 28),Z1757,Z1757⟩,⟨(R u121 Z2954 121),Z7471,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4873 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5221 u91 91),Z88,Z88⟩,⟨Z1049,(R Z5671 u100 100),Z1049,Z1049⟩,⟨(R u104 Z2070 104),Z6795,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3501,(R Z7815 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5335,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1220 84),(R (R Z5808 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2453 u107 107),Z6939,(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u77 Z628 77),(R Z5430 u91 91),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1595,Z6148,Z1595,Z1595⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7217 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4800 u76 76) u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R Z5542 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6536 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u124 Z3107 124),(R Z7523 u28 28),(R u124 Z3107 124),(R u124 Z3107 124)⟩,(R Z4902 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5250 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5704 u100 100) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3633⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5355 u100 100),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 Z1270 121),(R Z5853 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2515 57),(R Z6993 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4566⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R Z5450 u91 91) u100 100) u117 117),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6296,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2842,Z7274,Z2842,Z2842⟩,(R Z4830 u76 76)⟩,⟨⟨(R u84 Z891 84),(R Z5581 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1883,Z6632,Z1883,Z1883⟩,⟨Z3256,Z7597,Z3256,Z3256⟩,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5020,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R (R Z5624 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1953 104),Z6740,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3372,Z7701,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5282 u43 43) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R Z5760 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2257,(R Z6861 u116 116),Z2257,Z2257⟩,Z3825⟩,⟨⟨Z485,(R (R Z5383 u43 43) u107 107),Z485,Z485⟩,⟨(R u84 Z1431 84),Z6008,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2619,Z7084,Z2619,Z2619⟩,(R Z4748 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5480 u43 43) u91 91) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,(R Z6396 u116 116),Z1718,Z1718⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z7451 u28 28) u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5204 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5647 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6781,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3425,Z7778,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z332 71),(R Z5314 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1198,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1198,Z1198⟩,⟨(R Z2426 u43 43),(R Z6891 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,(R Z4319 u91 91)⟩,⟨⟨Z547,Z5411,Z547,Z547⟩,⟨Z1558,Z6092,Z1558,Z1558⟩,⟨Z2669,(R Z7156 u116 116),Z2669,Z2669⟩,(R (R Z4787 u76 76) u100 100)⟩,⟨⟨Z798,(R Z5509 u100 100),Z798,Z798⟩,⟨(R Z1761 u100 100),Z6472,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2958 121),(R Z7484 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5234,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z5675 u43 43) u100 100) u107 107),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z6808 u28 28),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3517,(R Z7840 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z368 71),Z5341,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1224,(R (R Z5815 u43 43) u107 107),Z1224,Z1224⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6955,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R (R Z4478 u43 43) u100 100) u107 107)⟩,⟨⟨(R u77 Z635 77),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1603,Z6180,Z1603,Z1603⟩,⟨(R u126 Z2815 126),Z7244,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z5558 u43 43) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R Z6560 u28 28),Z1821,Z1821⟩,⟨(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),Z7549,(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128)⟩,Z4927⟩⟩,⟨⟨⟨Z265,(R Z5255 u100 100),Z265,Z265⟩,⟨Z1115,(R Z5713 u117 117),Z1115,Z1115⟩,⟨Z2151,(R Z6839 u28 28),Z2151,Z2151⟩,Z3644⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5359 u100 100) u117 117),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R Z1282 u91 91),(R Z5859 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2542 121),Z7006,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4638⟩,⟨⟨Z689,(R (R (R Z5455 u43 43) u91 91) u107 107),Z689,Z689⟩,⟨Z1659,(R Z6312 u28 28),Z1659,Z1659⟩,⟨Z2857,(R Z7281 u116 116),Z2857,Z2857⟩,(R Z4835 u76 76)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1894,Z6664,Z1894,Z1894⟩,⟨(R Z3260 u128 128),(R Z7610 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4960 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26143 ok26143)
