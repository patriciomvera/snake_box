import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39497 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 868363) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 9150593965840568942644) (lf 14966579355) (lf 14966579355)) (node (lf 105565935583390) (lf 1130488178260787212) (lf 105565935583390) (lf 105565935583390)) (node (lf 9003074083391570215076) (lf 828747003226963980) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552835717) (lf 8412697165899917639704) (lf 112711552835717) (lf 112711552835717)) (node (lf 15369347237) (lf 16107044918) (lf 15369347237) (lf 15369347237)) (node (lf 7047159889) (lf 1130491477735243802) (lf 7047159889) (lf 7047159889)) (node (lf 140753663541484) (lf 855765300040679444) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321931657363) (lf 9150566931048665137180) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390243469) (lf 136352327729216) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 1130514568553513002) (lf 1745107) (lf 1745107)) (node (lf 17248952513) (lf 972865487422292000) (lf 17248952513) (lf 17248952513))) (node (node (lf 119309428007049) (lf 981879283881033772) (lf 119309428007049) (lf 119309428007049)) (node (lf 12550824099) (lf 9150612004428334268512) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 138004682096744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 104465953521726) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 7822194189957278826520) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 981886979388424246) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 1130525561656688652) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274597) (lf 855785093665898508) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695889) (lf 10201415704) (lf 1695889) (lf 1695889)) (node (lf 15503581351) (lf 8855419042361449857082) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 1130493677161185312) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 101165136936982) (lf 2007251) (lf 2007251))) (node (node (lf 6641530511650192507012) (lf 1116978477548781596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 8855464088253328293964) (lf 7449468967) (lf 7449468967)) (node (lf 48384216432660) (lf 1130525564072607792) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293449) (lf 7453250308979743342630) (lf 3293449) (lf 3293449))) (node (node (lf 102815008792731) (lf 126455380754476) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098979476296204436) (lf 15301689444) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12913153249393756454942) (lf 7010483398720960593928) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342703) (lf 7453367415764194721854) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074117765) (lf 954846689523843096) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 112157300195382) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1859779) (lf 134702523645972) (lf 1859779) (lf 1859779)) (node (lf 16175177933) (lf 1071933684510949388) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940489) (lf 9150395794262824747036) (lf 9731940489) (lf 9731940489)) (node (lf 101166882275464) (lf 7822338327135587500096) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713566560397) (lf 1103475378200330276) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 792718203792261146) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1008900880973873196) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 9150593983432754987092) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777815) (lf 134706147819630) (lf 1777815) (lf 1777815)) (node (lf 3227927) (lf 792726999885283370) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 12080037940) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184537) (lf 1103463281693196296) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332622901280) (lf 7969849198544423469064) (lf 53332622901280) (lf 53332622901280)) (node (lf 1026919677798285323) (lf 972885278631592004) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 106507) (lf 105563317338136) (lf 106507) (lf 106507)) (node (lf 12013887651) (lf 1035951066443415606) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964839618) (lf 1130494776001740822) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131957436235982) (lf 738671709728833556) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10403111059) (lf 7822284264148849655836) (lf 10403111059) (lf 10403111059)) (node (lf 102266259734699) (lf 8486511185782886891584) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040714443) (lf 1130500274633703462) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315284664) (lf 792721502327144480) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 119307280507029) (lf 864785693569187884) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607917) (lf 9150593986731289870426) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769369) (lf 134703731245130) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309861) (lf 972878686393663536) (lf 3309861) (lf 3309861))) (node (node (lf 2214846491) (lf 9150503893848021368884) (lf 2214846491) (lf 2214846491)) (node (lf 1126004372998078634) (lf 138001058430984) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504023779) (lf 5682263784414951669772) (lf 15504023779) (lf 15504023779)) (lf 1008922871206674443)))) (node (node (node (node (lf 286727) (lf 6346382606463792283672) (lf 286727) (lf 286727)) (node (lf 8191210140627843104918) (lf 9150611980239078457396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 1130493675819008012) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 7010483400919983849484) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918828891648401540) (lf 8412724187497681911832) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517413499013) (lf 9150449853951027707962) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1130500273828397082) (lf 1663051) (lf 1663051)) (node (lf 140753663541424) (lf 972858890352525332) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 117108525670547) (lf 1008892085552283676) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062946280693907596) (lf 9150539935839179931724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794259) (lf 1130522265135022122) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 8191120070829955956772) (lf 3195139) (lf 3195139))) (node (node (lf 7969822186296669536392) (lf 8486511174787770613804) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 126458870415456) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033282596890) (lf 666607517010395144) (lf 50033282596890) (lf 50033282596890)) (node (lf 3195211) (lf 972885284000301124) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 774702705905336344) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454623) (lf 102261695397942) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231119024) (lf 1130485979774369812) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7584161893) (lf 972878683977744396) (lf 7584161893) (lf 7584161893))) (node (node (lf 113261375897744) (lf 8264916049926136627228) (lf 113261375897744) (lf 113261375897744)) (node (lf 11208532105) (lf 9150593969139103825978) (lf 11208532105) (lf 11208532105)) (node (lf 119860459299010) (lf 134702523744288) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023603) (lf 882787997316579350) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 7084360466799689891884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 126457528238156) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 134702926594110) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260685) (lf 909828290939273254) (lf 3260685) (lf 3260685))) (node (node (lf 120409073885339) (lf 9150666019036560490540) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 1080990361923174502) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 828753600028393480) (lf 123710025195679) (lf 123710025195679)) (node (lf 1116976278524854283) (lf 909831585313407038) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 13221798021) (lf 1116976278525100056) (lf 13221798021) (lf 13221798021)) (node (lf 2617548835) (lf 1008922871206674486) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 1103489670777962516) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906480301) (lf 675621314945531924) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 1008892084880850972) (lf 11879456905) (lf 11879456905)) (node (lf 58827831877675) (lf 918839884214009920) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 134702523777060) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130791) (lf 972878684917268506) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768329) (lf 1080958476085542956) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494649641645491191824) (lf 8855464092651374805076) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1826967) (lf 138001460625470) (lf 1826967) (lf 1826967)) (node (lf 3195163) (lf 7231979454286396899370) (lf 3195163) (lf 3195163))) (node (node (lf 15944663597068) (lf 102266661453876) (lf 15944663597068) (lf 15944663597068)) (node (lf 34638576115755) (lf 1103466580228128776) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345490593) (lf 7969876220142187741192) (lf 141302345490593) (lf 141302345490593)) (node (lf 1116991671687872523) (lf 118754235842640) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 1155085) (lf 8486421091800106762264) (lf 1155085) (lf 1155085)) (node (lf 55528357404707) (lf 15033172022) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412670172895966150788) (lf 138001058545686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407076245678) (lf 7453250299084138692628) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7748434236364146507923) (lf 864776897476165660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055131685) (lf 8486529200181396406336) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465229) (lf 1130514568285077542) (lf 5436465229) (lf 5436465229)) (node (lf 2056411) (lf 101165807829024) (lf 2056411) (lf 2056411))) (node (node (lf 101715094462601) (lf 918828889097732140) (lf 101715094462601) (lf 101715094462601)) (node (lf 16174686353) (lf 125358956118106) (lf 16174686353) (lf 16174686353)) (node (lf 14564368537) (lf 138003608223824) (lf 14564368537) (lf 14564368537)) (node (lf 3260711) (lf 7231979457584931782704) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 8486457135990288580660) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1130514566271811592) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 6272559594774731063308) (lf 15504007331) (lf 15504007331)) (lf 1117012562409111563)))) (node (node (node (node (lf 548883) (lf 7822122132363240767512) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 1080962874132480052) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362584096) (lf 1103478675124649996) (lf 4362584096) (lf 4362584096)) (node (lf 15504007335) (lf 738667311682322444) (lf 15504007335) (lf 15504007335))) (node (node (lf 647185) (lf 123155503644696) (lf 647185) (lf 647185)) (node (lf 8412526040113556504708) (lf 8855355991966666555450) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 1130511268944838682) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 7969714098252183502870) (lf 974899) (lf 974899))) (node (node (lf 117108525703317) (lf 8486529180390187106332) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 8412724216084984234060) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1130534359763107882) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 101166076264484) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 123156845821996) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557064724) (lf 131956428636256) (lf 3557064724) (lf 3557064724)) (node (lf 1126021967331868826) (lf 675614716265152520) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3342673) (lf 111063023288394) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 7822230218754297856024) (lf 2483134469) (lf 2483134469)) (node (lf 106113677893777) (lf 1008911876090232886) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 1103472078591655956) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 7453340366678639755276) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3288473613) (lf 94568469331996) (lf 3288473613) (lf 3288473613)) (node (lf 12416589989) (lf 8855473085556978401338) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921869) (lf 134700912476192) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 1071939182069088278) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 8486313016404165951532) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 131955086458956) (lf 16040452267) (lf 16040452267)) (node (lf 1098995421161226388) (lf 16443179088) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 101166210678822) (lf 3244303) (lf 3244303))) (node (node (lf 837756402579759250) (lf 954862082686631988) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 531454995955236886) (lf 131956831289446) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14967070879) (lf 882806691161735176) (lf 14967070879) (lf 14967070879)) (node (lf 10469212171) (lf 972881980096708670) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (node (lf 6644097059) (lf 1080980466318344246) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 1103500665894404116) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929871) (lf 7010483405318030360596) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1543675923) (lf 1080949679992520732) (lf 1543675923) (lf 1543675923)) (node (lf 90068884478223274941366282) (lf 8043735284817523802176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 134701180911652) (lf 5436465227) (lf 5436465227)) (node (lf 66528373178456) (lf 882790196339834906) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 48930482233365) (lf 7527109346167288709164) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030849709) (lf 8855473099850629562452) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288981) (lf 138001460822078) (lf 6510288981) (lf 6510288981)) (node (lf 3178785) (lf 8781505956480817807402) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 864790091615698996) (lf 86322065875085) (lf 86322065875085)) (node (lf 34088820293674) (lf 1103472077786349576) (lf 34088820293674) (lf 34088820293674)) (node (lf 1153045214564909216) (lf 909801898499457032) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 442379) (lf 999917871512141912) (lf 442379) (lf 442379)))) (node (node (node (lf 81000833945388945089052676) (lf 112160387203096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10773348923200854310916) (lf 15301640246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1892559) (lf 137998776270870) (lf 1892559) (lf 1892559)) (node (lf 62129856716849) (lf 882806691967041556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004497941) (lf 8412634117704157593628) (lf 29139004497941) (lf 29139004497941)) (node (lf 26391299309604) (lf 1035933474525855808) (lf 26391299309604) (lf 26391299309604)) (node (lf 7583965261) (lf 1130525563401519142) (lf 7583965261) (lf 7583965261)) (node (lf 2105589) (lf 1071957877122252832) (lf 2105589) (lf 2105589))) (node (node (lf 101715631349909) (lf 8412670155297269645356) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691421747) (lf 1080983764853407834) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930389) (lf 138004682096720) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 96764003221552) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 116560312827956) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 1103503963624030216) (lf 34638576148527) (lf 34638576148527)) (node (lf 57181383442500) (lf 7231790286609372577804) (lf 57181383442500) (lf 57181383442500)) (lf 1117015860944044043)))) (node (node (node (node (lf 1335429) (lf 8855139800492854706200) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 131953475846196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691389089) (lf 1130507969470382092) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577781927) (lf 7453250294686092181516) (lf 16577781927) (lf 16577781927))) (node (node (lf 647215) (lf 125354526933016) (lf 647215) (lf 647215)) (node (lf 10847144912192639614982) (lf 9150539925943575281722) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385855918090) (lf 1130525562596212762) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 64877763379250) (lf 7453250300183650320406) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 99516339626117) (lf 125354795368476) (lf 99516339626117) (lf 99516339626117)) (node (lf 3154468903) (lf 9150593979034708475980) (lf 3154468903) (lf 3154468903)) (node (lf 48384216547396) (lf 134701986218032) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178761) (lf 855774096133701668) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 125355869110316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098979476296319140) (lf 9150621013826612281444) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 7231817306008113594376) (lf 1826911) (lf 1826911)) (node (lf 3342687) (lf 130854232637520) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000343173) (lf 810731502924365848) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454609) (lf 954875276826345526) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 1103475377126588436) (lf 14161584323) (lf 14161584323)) (node (lf 60480320978986) (lf 909804097522712588) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 5435957257) (lf 8412526031313100505116) (lf 5435957257) (lf 5435957257)) (node (lf 828759099600830600) (lf 12483117114) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 43985633099788) (lf 134700912672800) (lf 43985633099788) (lf 43985633099788)) (node (lf 2040053) (lf 828752501724708890) (lf 2040053) (lf 2040053))) (node (node (lf 10268893331) (lf 98967589650476) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715651750) (lf 8412724220483030745172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827033) (lf 134705074077790) (lf 1827033) (lf 1827033)) (node (lf 3178773) (lf 882796793409601574) (lf 3178773) (lf 3178773))) (node (node (lf 981886983952621714) (lf 1035926877187260468) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 16643981418) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018337) (lf 999900281473581064) (lf 53332690018337) (lf 53332690018337)) (node (lf 94565113888779) (lf 909834883848290372) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 9731907717) (lf 8486367048604578218008) (lf 9731907717) (lf 9731907717)) (node (lf 15235063971) (lf 1035947767908483126) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1130534358286712852) (lf 125908377247941) (lf 125908377247941)) (node (lf 110620845065368920025317422) (lf 6272631656766815633428) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 8043618171436002656284) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 8265123235300205346880) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 134701181108260) (lf 7449731147) (lf 7449731147)) (node (lf 141303956299993) (lf 7010528447911373914144) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 396334361072533512) (lf 102266124582956) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 12953460909) (lf 9150666041026793046100) (lf 12953460909) (lf 12953460909)) (node (lf 5973385241) (lf 134703328591940) (lf 5973385241) (lf 5973385241)) (node (lf 3326241) (lf 8191264189316566958122) (lf 3326241) (lf 3326241))) (node (node (lf 87971467575436) (lf 8412634130898297126964) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911276715) (lf 1130496974085505032) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 972852293282758664) (lf 6913040483) (lf 6913040483)) (lf 1116998268757737483))) (node (node (node (lf 112710479126669) (lf 954846691000483864) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905692565667) (lf 131948912394294) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436383241) (lf 134700241584150) (lf 5436383241) (lf 5436383241)) (node (lf 62129789599792) (lf 101165002719252) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 46732801187861) (lf 8855392004271011168284) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390292645) (lf 1116998268758081600) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1103478677137915946) (lf 1728595) (lf 1728595)) (node (lf 17249018097) (lf 8191210140623480274976) (lf 17249018097) (lf 17249018097))) (node (node (lf 119309428007061) (lf 9150539918246993887276) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840787) (lf 131956025983066) (lf 3959840787) (lf 3959840787)) (node (lf 1117015867454554264) (lf 134705073422430) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3178801) (lf 882809992917844030) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 119858847760436) (lf 12819112095) (lf 12819112095)) (node (lf 11732412989545260630046) (lf 1103512759717183496) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 125909316706469) (lf 8191020978444014092300) (lf 125909316706469) (lf 125909316706469)) (lf 15301640199))))) (node (node (node (node (node (lf 155653) (lf 16107044875) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 123157382692916) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299262110) (lf 1103469879031496716) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099008066820014244) (lf 7010456379322219577356) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112711552966797) (lf 8855419023669752184856) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148056197) (lf 16643981366) (lf 12148056197) (lf 12148056197)) (node (lf 5973352457) (lf 1130493676758532122) (lf 5973352457) (lf 5973352457)) (node (lf 1153054011731837104) (lf 882786897804951572) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516071190675) (lf 119857237147676) (lf 99516071190675) (lf 99516071190675)) (node (lf 130304007577741) (lf 8265096220299510841420) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 134701583564842) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 1071944679627227168) (lf 17248821441) (lf 17248821441))) (node (node (lf 6789122479188201341064) (lf 9150566939844758159404) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 125359358771296) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 5460866824533992112136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244351) (lf 1071961177267748926) (lf 3244351) (lf 3244351)))) (node (node (node (lf 106663500726404) (lf 8264916047727113371672) (lf 106663500726404) (lf 106663500726404)) (node (lf 123705863954589) (lf 1008908577555300406) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197695649) (lf 134699570495500) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584161895) (lf 882806691430170636) (lf 7584161895) (lf 7584161895))) (node (node (lf 1433759) (lf 9150666008041444212760) (lf 1433759) (lf 1433759)) (node (lf 126455515504802) (lf 9150566947541339553850) (lf 126455515504802) (lf 126455515504802)) (node (lf 981897982156300482) (lf 1130494776672829472) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007219) (lf 1071957876451164182) (lf 2007219) (lf 2007219))) (node (node (lf 7822122132367603810436) (lf 9150666010240467468316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 9150611993433217990732) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 134701986414640) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 828759099599880230) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 1080958476085968940) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307680295) (lf 9150666049822886068324) (lf 34638307680295) (lf 34638307680295)) (node (lf 1576312102422429726) (lf 720650712538939400) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3252619) (lf 882809985938522174) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 1008889885857595416) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 1080976068271767606) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161633475) (lf 138001058529300) (lf 14161633475) (lf 14161633475)) (node (lf 16175177901) (lf 828744804740546580) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 98966515908636) (lf 10805715085) (lf 10805715085)) (node (lf 101166882259080) (lf 8043699256020504772672) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886871693) (lf 1130496975964553252) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 855785094605422618) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768341) (lf 1026915279751790636) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695672337) (lf 123159530176596) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577667223) (lf 138004682702958) (lf 16577667223) (lf 16577667223)) (node (lf 3277079) (lf 972878685991010346) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 7084387492795500675124) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 1130484879457419272) (lf 16711622809) (lf 16711622809)) (node (lf 53332622835744) (lf 855758702970912776) (lf 53332622835744) (lf 53332622835744)) (node (lf 98963160465419) (lf 999906876395864132) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 221195) (lf 7822338305145354944536) (lf 221195) (lf 221195)) (node (lf 15235113123) (lf 123152416636982) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 1130496975025029142) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957436235950) (lf 828753600833699860) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12013723795) (lf 8043645193033766928412) (lf 12013723795) (lf 12013723795)) (node (lf 102266125508770) (lf 8855446067257749012544) (lf 102266125508770) (lf 102266125508770)) (node (lf 1827023) (lf 134702523793446) (lf 1827023) (lf 1827023)) (node (lf 9445854497302812229816) (lf 855785095008075808) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88520954929289) (lf 9150449846254446313516) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833297) (lf 123159932829786) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901657) (lf 138002266128458) (lf 8120901657) (lf 8120901657)) (node (lf 3162407) (lf 999900284157935664) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 112162266251316) (lf 2214846487) (lf 2214846487)) (node (lf 1126004372998078618) (lf 1130507969201946632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789635) (lf 5903624713299868942348) (lf 15369789635) (lf 15369789635)) (lf 1026937269984591883)))) (node (node (node (node (lf 155659) (lf 6641530511643681980440) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 1130494775330652172) (lf 35738356162593) (lf 35738356162593)) (node (lf 65428391780391) (lf 7453205258689818394636) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 918828892453732493) (lf 1008889886529028120) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 125906229502117) (lf 105565599039546) (lf 125906229502117) (lf 125906229502117)) (node (lf 50032947060803) (lf 134702523695130) (lf 50032947060803) (lf 50032947060803)) (node (lf 140753663525040) (lf 1071938082557460500) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 117110136283283) (lf 8855446047466539712540) (lf 117110136283283) (lf 117110136283283)) (node (lf 1062944631225090188) (lf 116561923440716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 1130525563669954602) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 765702103586127908) (lf 3219847) (lf 3219847))) (node (node (lf 7969822190145161560200) (lf 1008900881645305900) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557179428) (lf 1117015860944126048) (lf 3557179428) (lf 3557179428)) (node (lf 122610245066907) (lf 7969660047360073564168) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342667) (lf 999906881764573252) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 9150359763266782461976) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 1080966172666970166) (lf 88521223381137) (lf 88521223381137)) (node (lf 1153027620231119008) (lf 1130488178797658132) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121032805) (lf 101164465848332) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187857) (lf 8486276978811053899804) (lf 1187857) (lf 1187857)) (node (lf 12416589991) (lf 123157785346106) (lf 12416589991) (lf 12416589991)) (node (lf 119860593516738) (lf 138001058627616) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056419) (lf 972859988790345750) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 8043591158634331406380) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 1117004865827848268) (lf 16040468655) (lf 16040468655)) (node (lf 1098997070630109380) (lf 138001461477438) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3293453) (lf 101166210482214) (lf 3293453) (lf 3293453))) (node (node (lf 120407194820755) (lf 131952938975276) (lf 120407194820755) (lf 120407194820755)) (node (lf 65425170161703) (lf 1117019159479009382) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101321423) (lf 7010528434717234380808) (lf 15101321423) (lf 15101321423)) (node (lf 10200743943) (lf 972881979022901310) (lf 10200743943) (lf 10200743943)))) (node (node (node (lf 7231862348606289805445) (lf 10200989720) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2885984291) (lf 1026937269984591926) (lf 2885984291) (lf 2885984291)) (node (lf 5704884293) (lf 1130514567077117972) (lf 5704884293) (lf 5704884293)) (node (lf 1080994217999302828) (lf 828747003763834900) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11879587985) (lf 1026906483658768412) (lf 11879587985) (lf 11879587985)) (node (lf 58827831894059) (lf 8855355995265201438784) (lf 58827831894059) (lf 58827831894059)) (node (lf 129756131049612) (lf 138001058660388) (lf 129756131049612) (lf 129756131049612)) (node (lf 2040055) (lf 101165405372442) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233367) (lf 1116987273641377836) (lf 48930482233367) (lf 48930482233367)) (node (lf 11216124835161333678096) (lf 9150611997831264501844) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 2023575) (lf 1103500668712976446) (lf 2023575) (lf 2023575)) (node (lf 3244315) (lf 7453340383171314171946) (lf 3244315) (lf 3244315))) (node (node (lf 17594132365324) (lf 7527136372163099492404) (lf 17594132365324) (lf 17594132365324)) (node (lf 34638576115739) (lf 1130488177992351752) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345441441) (lf 8191237149027105013768) (lf 141302345441441) (lf 141302345441441)) (node (lf 12080021515) (lf 1071975465952673872) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 24740152582149) (lf 918817893981454360) (lf 24740152582149) (lf 24740152582149)) (node (lf 55528894275619) (lf 1035953265466703926) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276964839556) (lf 1130507970141470742) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1974385) (lf 828759098391920660) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 8855301932278463594524) (lf 1220629) (lf 1220629)) (node (lf 26941055131661) (lf 1026926275271098432) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 137999850012710) (lf 6510223439) (lf 6510223439)) (node (lf 2056379) (lf 972878685319921696) (lf 2056379) (lf 2056379))) (node (node (lf 119307280507017) (lf 9150503889449974857772) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607889) (lf 1035947768177016922) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950553) (lf 16442523728) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 855780693203468336) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 954862084163272756) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 134699301863432) (lf 35738356244535) (lf 35738356244535)) (node (lf 1035953273856082082) (lf 6493920523659648335884) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 14630469639)))) (node (node (node (node (lf 548899) (lf 8264843990133075312664) (lf 548899) (lf 548899)) (node (lf 53330676293657) (lf 1116991671688314932) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738289045536) (lf 1130500272888872972) (lf 35738289045536) (lf 35738289045536)) (node (lf 16577847527) (lf 828753600296828940) (lf 16577847527) (lf 16577847527))) (node (node (lf 253963) (lf 8486529178191163850776) (lf 253963) (lf 253963)) (node (lf 1368103) (lf 9150503897146556252218) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 1130514567479771162) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 720658410730946582) (lf 811091) (lf 811091))) (node (node (lf 99516071190661) (lf 1026906484061798428) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719399) (lf 8486511192379956658252) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 138001058758704) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 972878685588357156) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 8486529189186280128556) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973740181) (lf 136354475212896) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331803290) (lf 7969669054559328321544) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244383) (lf 118759604551760) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630618117) (lf 8264952076524132401176) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938193) (lf 1035933474257109046) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 1130493676355878932) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 855760900383555596) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 810733698457960476) (lf 5435957261) (lf 5435957261)) (node (lf 11879620745) (lf 126456320278586) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 137999447359520) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 828750302701420570) (lf 1859763) (lf 1859763))) (node (node (lf 10256632912558071889926) (lf 810742498040643628) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819226791) (lf 136353133035596) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070629994644) (lf 16845832272) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260687) (lf 1071957877524906022) (lf 3260687) (lf 3260687))) (node (node (lf 981871590655615122) (lf 981883680853508148) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526453) (lf 136354877866086) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708908190) (lf 909828288926007304) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 864785690750451723) (lf 1071961172301643838) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1122313) (lf 7527136356769936703512) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 1117009263874179126) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1130525562193559572) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929839) (lf 720657309608706068) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812111379) (lf 1116978477548355612) (lf 1812111379) (lf 1812111379)) (node (lf 90068884532267570048622602) (lf 8486457142587358347328) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 137999715794980) (lf 6376005711) (lf 6376005711)) (node (lf 8121139304) (lf 84669375315994) (lf 8121139304) (lf 8121139304))) (node (node (lf 48929945329673) (lf 8043618180232095678508) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953460911) (lf 126458065109076) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 1103512763341062206) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 7453367404769078444074) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 9150449850652492824628) (lf 88521223348365) (lf 88521223348365)) (node (lf 34088820293658) (lf 1130493675550572552) (lf 34088820293658) (lf 34088820293658)) (node (lf 140752589668512) (lf 972852292208951304) (lf 140752589668512) (lf 140752589668512)) (node (lf 12482723851) (lf 1071975465952804952) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 81000834017446539126980612) (lf 8265096191712208519192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611185315) (lf 126450951569462) (lf 11611185315) (lf 11611185315)) (node (lf 15436726466) (lf 1103500666028621846) (lf 15436726466) (lf 15436726466)) (node (lf 62129454063665) (lf 909828289731313684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190542357) (lf 9150503880653881835548) (lf 46731190542357) (lf 46731190542357)) (node (lf 26391299309580) (lf 8855473088855513284672) (lf 26391299309580) (lf 26391299309580)) (node (lf 62128917192781) (lf 134701315325990) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105581) (lf 7231979448788838760480) (lf 2105581) (lf 2105581))) (node (node (lf 119307817394325) (lf 8486457131592242069548) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959857203) (lf 1117012562409242714) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493337) (lf 1130525566756962392) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260715) (lf 972874283515314224) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 8265123228703135580212) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 1130525561388253192) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57181383442468) (lf 7453151215494289850380) (lf 57181383442468) (lf 57181383442468)) (lf 15033171979)))) (node (node (node (node (lf 1597573) (lf 9150287705672744402968) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 136351522422836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691323553) (lf 1130514566540247052) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 765688909446594572) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 8855473066865280729112) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10847144912193109417990) (lf 116560715481146) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 134700510019610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 855785094336987158) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 1035913683316555804) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243499) (lf 123158993305676) (lf 4228243499) (lf 4228243499)) (node (lf 48384216547348) (lf 138000521101360) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211529) (lf 972867686445547556) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897477251082) (lf 1035922479409578028) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098979476296319124) (lf 126459138850916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690034767) (lf 693629114774667272) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244399) (lf 118759604682840) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074084997) (lf 8855247886883911794712) (lf 11074084997) (lf 11074084997)) (node (lf 7084274890716363292816) (lf 981896874993221686) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15235326147) (lf 1130496974890811412) (lf 15235326147) (lf 15235326147)) (node (lf 60480320782378) (lf 8781559983183671934988) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 3288604689) (lf 8486313007608072929308) (lf 3288604689) (lf 3288604689)) (node (lf 101166882275492) (lf 9150666026733141884986) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336164282380) (lf 137999447556128) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007269) (lf 828753601236353050) (lf 2007269) (lf 2007269))) (node (node (lf 10671562903) (lf 918828887084285996) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 8486511196778003169364) (lf 1450033) (lf 1450033)) (node (lf 16577716441) (lf 138003608961118) (lf 16577716441) (lf 16577716441)) (node (lf 3195157) (lf 972868785957175334) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 98963160481844) (lf 1286173) (lf 1286173)) (node (lf 136901614280857) (lf 136355548954736) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332689952801) (lf 101164197412872) (lf 53332689952801) (lf 53332689952801)) (node (lf 1080958476085461003) (lf 972885277557784644) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 10268778629) (lf 864774698452910104) (lf 10268778629) (lf 10268778629)) (node (lf 11476983971) (lf 1080983764853276726) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1130488178931875862) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503521126143398363182) (lf 6493992585651732906004) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403094675) (lf 837755299711893532) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 981890278997311552) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 137999715991588) (lf 7449862223) (lf 7449862223)) (node (lf 141303956299961) (lf 7453250305681208459296) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88520954929301) (lf 8043645201829859950636) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879686289) (lf 131955623329876) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 138002265931850) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178789) (lf 93465468338218) (lf 3178789) (lf 3178789))) (node (node (lf 86321998758028) (lf 8486421107193269551156) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911276699) (lf 1103478674856214536) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 999873891047030792) (lf 7181475939) (lf 7181475939)) (lf 12885426187))) (node (node (node (lf 112711552868493) (lf 8855392002071987912728) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229436579) (lf 136347495776310) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159877) (lf 137998776467478) (lf 7047159877) (lf 7047159877)) (node (lf 62129386946608) (lf 1071957876316946452) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 46732801122309) (lf 9150539909450900865052) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318390292621) (lf 12885770304) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1130500274902138922) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 855771897110446112) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349897) (lf 116559775957036) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 138003608305758) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 909831590682116158) (lf 3211569) (lf 3211569))) (node (node (lf 14966595743) (lf 8412724202890844700724) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405487) (lf 1130534357481406472) (lf 106115691405487) (lf 106115691405487)) (node (lf 1099008066820260036) (lf 666609717644263436) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 15301640203))))) (node (node (node (node (node (lf 286725) (lf 16643981319) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 8486529193584326639668) (lf 14966579351) (lf 14966579351)) (node (lf 105565935485086) (lf 1130491476795719692) (lf 105565935485086) (lf 105565935485086)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455))) (node (node (lf 774704907479523460) (lf 9150566928849641881624) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15369412773) (lf 8043645209526441345082) (lf 15369412773) (lf 15369412773)) (node (lf 7047094281) (lf 1130494776270176282) (lf 7047094281) (lf 7047094281)) (node (lf 132507124990128) (lf 972858889278717972) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108257235091) (lf 8412724189696705167388) (lf 117108257235091) (lf 117108257235091)) (node (lf 792728653582860428) (lf 8486457149184428113996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 138000118448170) (lf 14295916739) (lf 14295916739)) (node (lf 1157561459784024256) (lf 828755800930730020) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7969714099905612644488) (lf 119858310889516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 837768498751226002) (lf 1035951066711900256) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51683154083914) (lf 828743704423596040) (lf 51683154083914) (lf 51683154083914)) (node (lf 3277119) (lf 909834889216999492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 8412490000317058220056) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 1026922976333217846) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197630113) (lf 137998105378828) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121032807) (lf 909828289194442764) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695903) (lf 131951596797976) (lf 1695903) (lf 1695903)) (node (lf 11879637157) (lf 119859250413626) (lf 11879637157) (lf 11879637157)) (node (lf 113263389532354) (lf 1130496975696117792) (lf 113263389532354) (lf 113263389532354)) (node (lf 2056439) (lf 855766399552307222) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957885309074) (lf 136349911810076) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702699) (lf 125358016593996) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 138000521297968) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 855785095410728998) (lf 3195149) (lf 3195149))) (node (node (lf 102814874558611) (lf 1116987273641803820) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307680279) (lf 131956697071716) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101321435) (lf 7969714090555602108424) (lf 15101321435) (lf 15101321435)) (node (lf 3187075) (lf 7969876249829001691198) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 1026904284635512856) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 1117004865827602486) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15235375299) (lf 1103486372243030036) (lf 15235375299) (lf 15235375299)) (node (lf 15906676941) (lf 675621313334919188) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 918820090991263772) (lf 11879456909) (lf 11879456909)) (node (lf 1400875) (lf 8265060184905422045248) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1103478676735262756) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 882806692369694746) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 1035922479140749356) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215908654132681342992) (lf 8486529211176512684116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728663) (lf 1130511271360757822) (lf 1728663) (lf 1728663)) (node (lf 3293463) (lf 101166479114282) (lf 3293463) (lf 3293463))) (node (node (lf 17594132414484) (lf 8412553066105004310580) (lf 17594132414484) (lf 17594132414484)) (node (lf 1116998273120764056) (lf 1103464381204840456) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 53332220182560) (lf 7453367386077380771848) (lf 53332220182560) (lf 53332220182560)) (node (lf 1080962874132037643) (lf 1071964470836527172) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 352267) (lf 8265060162915189489688) (lf 352267) (lf 352267)) (node (lf 8338730055520019054755) (lf 1080987063388209206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 1130500273559961622) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957436039342) (lf 747678907372978196) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12013756563) (lf 8412580074508629049372) (lf 12013756563) (lf 12013756563)) (node (lf 102266259726498) (lf 9150593972437638709312) (lf 102266259726498) (lf 102266259726498)) (node (lf 1958095) (lf 138001058676774) (lf 1958095) (lf 1958095)) (node (lf 1121531563521802424) (lf 882806692772347936) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 101715631349911) (lf 105564659515436) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953460881) (lf 8486529214475047567450) (lf 12953460881) (lf 12953460881)) (node (lf 15101272277) (lf 1130534361910591562) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 101166881767472) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 8265096207105371308084) (lf 4228128799) (lf 4228128799)) (node (lf 1126004372998013082) (lf 1103489669972656136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603)) (lf 1117009263874179083)))) (node (node (node (node (lf 286731) (lf 702645108377616408) (lf 286731) (lf 286731)) (node (lf 35736342732825) (lf 8855473082258443518004) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738289045536) (lf 1103475376589717516) (lf 35738289045536) (lf 35738289045536)) (node (lf 16040911075) (lf 828752500785184780) (lf 16040911075) (lf 16040911075))) (node (node (lf 918828892453707908) (lf 8855446045267516456984) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 125905692565637) (lf 7822338323837052616762) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 138001058578458) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 828750302432985110) (lf 974947) (lf 974947))) (node (node (lf 86321931657349) (lf 9150593952646429409308) (lf 86321931657349) (lf 86321931657349)) (node (lf 1062946280693858444) (lf 9150566957436944203852) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728659) (lf 134701583761450) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 792723701350400036) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 8855446056262632734764) (lf 1269787) (lf 1269787)) (node (lf 3557179412) (lf 15033253984) (lf 3557179412) (lf 3557179412)) (node (lf 122610245001371) (lf 666607518621007880) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178833) (lf 107764488405060) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 94568200896536) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893785) (lf 1116994970222805046) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027620231053472) (lf 1103469879568367636) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8121098345) (lf 1071957875780075532) (lf 8121098345) (lf 8121098345))) (node (node (lf 1140957193) (lf 774704904928591900) (lf 1140957193) (lf 1140957193)) (node (lf 11879637129) (lf 9150611983537613340730) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 1130507970812559392) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 82470352060438) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 8264952087519248678956) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 13691076684) (lf 11745452199) (lf 11745452199)) (node (lf 1098997070630109332) (lf 134703329247300) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162383) (lf 972878685722574886) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 136350985551916) (lf 120409073901723) (lf 120409073901723)) (node (lf 65425170161687) (lf 15435907174) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101321375) (lf 7453250292487068925960) (lf 15101321375) (lf 15101321375)) (node (lf 864776894657298439) (lf 999903577189777470) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 73735) (lf 837753100688637976) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 1035944469373550646) (lf 2886000675) (lf 2886000675)) (node (lf 6778626117) (lf 134700107169812) (lf 6778626117) (lf 6778626117)) (node (lf 1957999) (lf 7010456383720266088468) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079361672) (lf 1035913683047727132) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 58827831861283) (lf 9150503900445091135552) (lf 58827831861283) (lf 58827831861283)) (node (lf 129756131000460) (lf 1130507971080994852) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023655) (lf 7231979445490303877146) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346057) (lf 11543167020) (lf 48929945346057) (lf 48929945346057)) (node (lf 11879702701) (lf 125358553464916) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621060246) (lf 1130522266477199422) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3277083) (lf 855777393057972266) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 8412580087702768582708) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 1103469878763061256) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589668568) (lf 882780300735184904) (lf 140752589668568) (lf 140752589668568)) (node (lf 102258474139655) (lf 122052770775120) (lf 102258474139655) (lf 102258474139655)))) (node (node (node (lf 42334217805837) (lf 8855355973274968883224) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894341157) (lf 1080989262411497526) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695939) (lf 1130514567211335702) (lf 1695939) (lf 1695939)) (node (lf 62129856913489) (lf 792714903646765076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465171) (lf 9150449837458353291292) (lf 29139004465171) (lf 29139004465171)) (node (lf 24741897609229) (lf 9150611986836148224064) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965263) (lf 1103500667102363686) (lf 7583965263) (lf 7583965263)) (node (lf 2105595) (lf 999900283084193824) (lf 2105595) (lf 2105595))) (node (node (lf 119309428007063) (lf 112161729380396) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497320592) (lf 8855473103149164445786) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101272217) (lf 16845176912) (lf 15101272217) (lf 15101272217)) (node (lf 3162411) (lf 882802290967740464) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 8855392017465150701620) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 137997836746760) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069)) (lf 14630469643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412417942723020161048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 12080463924) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362469408) (lf 134702523580428) (lf 4362469408) (lf 4362469408)) (node (lf 135805726941351) (lf 7453232280287582666764) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 8855464059666025971736) (lf 385035) (lf 385035)) (node (lf 10846928735012479320070) (lf 8265096210403906191418) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 137999044706330) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 828753600967917590) (lf 811059) (lf 811059))) (node (node (lf 117108257235077) (lf 8855464061865049227292) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228259887) (lf 1008918473831350348) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 1130507971886301232) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 101166076461092) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 1026915280154820652) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517816152213) (lf 1035953265735155812) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126020317460381850) (lf 675614717875765256) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277151) (lf 122058139484240) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 8412526029114077249560) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454621) (lf 1116998268757737526) (lf 123708011454621) (lf 123708011454621)) (node (lf 1614019) (lf 1103473178103300116) (lf 1614019) (lf 1614019)) (node (lf 58830516477995) (lf 855760901994168332) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 7084360458003596869660) (lf 2214731785) (lf 2214731785)) (node (lf 12416491657) (lf 1080966172667363386) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 1103500666699710496) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 7010483408616565243930) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856673923078) (lf 8855247897879028072492) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16040452263) (lf 9150566961834990714964) (lf 16040452263) (lf 16040452263)) (node (lf 14967054547) (lf 134704671424600) (lf 14967054547) (lf 14967054547)) (node (lf 3293455) (lf 7231979452087373643814) (lf 3293455) (lf 3293455))) (node (node (lf 981886983952629915) (lf 1008905279020384308) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288703129) (lf 1117024657037197418) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 101164197216264) (lf 1843297) (lf 1843297)) (node (lf 954857684640038923) (lf 909834882237677636) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1677860873) (lf 7822284261949826400280) (lf 1677860873) (lf 1677860873)) (node (lf 11476967587) (lf 14227767350) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 134700107366420) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856897103) (lf 7969714097152671875092) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812127763) (lf 10469425180) (lf 1812127763) (lf 1812127763)) (node (lf 90068884532267569981440010) (lf 954868681233039424) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 1103500666968145956) (lf 7449747535) (lf 7449747535)) (node (lf 8121139288) (lf 6272631663363885400096) (lf 8121139288) (lf 8121139288))) (node (node (lf 48930482233353) (lf 8486340038001930223660) (lf 48930482233353) (lf 48930482233353)) (node (lf 16174686383) (lf 1117009263874359380) (lf 16174686383) (lf 16174686383)) (node (lf 53332287332377) (lf 1130534361105285182) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244321) (lf 882798992432857130) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 105565196386356) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34088820228122) (lf 1103473177297993736) (lf 34088820228122) (lf 34088820228122)) (node (lf 140752589619360) (lf 999873890375827464) (lf 140752589619360) (lf 140752589619360)) (lf 1026926274868150283))) (node (node (node (lf 112709673787525) (lf 8412670144302153367576) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148056227) (lf 1080990361923141686) (lf 12148056227) (lf 12148056227)) (node (lf 5973352517) (lf 1130522263792844822) (lf 5973352517) (lf 5973352517)) (node (lf 62129789796432) (lf 101165002522644) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 46732801155093) (lf 8412670146501176623132) (lf 46732801155093) (lf 46732801155093)) (node (lf 24741830492172) (lf 126456722931776) (lf 24741830492172) (lf 24741830492172)) (node (lf 7584096337) (lf 137999850209318) (lf 7584096337) (lf 7584096337)) (node (lf 2007277) (lf 855771895499833376) (lf 2007277) (lf 2007277))) (node (node (lf 101715094446217) (lf 954857686116761644) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187603) (lf 14630600794) (lf 3557187603) (lf 3557187603)) (node (lf 136903762026649) (lf 134704670769240) (lf 136903762026649) (lf 136903762026649)) (node (lf 3309867) (lf 8781623053369664536624) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 8855419039062914973748) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 134699302060040) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 55531914428452) (lf 666609716033650700) (lf 55531914428452) (lf 55531914428452)) (lf 125351439925259)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 864793387331960886) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744817) (lf 134699570298892) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129454243941) (lf 7453277316283856453644) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (node (lf 88859811120685952352403462) (lf 8265123232001670463546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 137999044902938) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056437) (lf 101165136740374) (lf 2056437) (lf 2056437))) (node (node (lf 117110136348821) (lf 8855473069064303984668) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 8486529206778466173004) (lf 7449468971) (lf 7449468971)) (node (lf 396363501956268052) (lf 1103500667773452336) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3227913) (lf 1071946878650482724) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 8855473077860397006892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002839869819446395028) (lf 1080989262411546724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034719) (lf 693629116385280008) (lf 53332690034719) (lf 53332690034719)) (node (lf 3285391) (lf 122058139566174) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 9150395792063801491480) (lf 13221568645) (lf 13221568645)) (node (lf 8264866511433774596240) (lf 1008918473160097846) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1663171) (lf 1103478675661520916) (lf 1663171) (lf 1663171)) (node (lf 58830449360938) (lf 76972793921548) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 5436088337) (lf 810733701947621404) (lf 5436088337) (lf 5436088337)) (node (lf 96768164659336) (lf 131953878499386) (lf 96768164659336) (lf 96768164659336)) (node (lf 43985633050636) (lf 1130534359092019232) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007253) (lf 7453250302382673575962) (lf 2007253) (lf 2007253))) (node (node (lf 10671546515) (lf 954857684640120876) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446959) (lf 1008922871877861460) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967054487) (lf 16443179112) (lf 14967054487) (lf 14967054487)) (node (lf 3162391) (lf 1071947978162110502) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 1080962874132054068) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 1103458883646619656) (lf 12953526425) (lf 12953526425)) (node (lf 53332287299617) (lf 7231979435594699227144) (lf 53332287299617) (lf 53332287299617)) (node (lf 11543085067) (lf 999906875724660804) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 10268844169) (lf 8855301930079440338968) (lf 10268844169) (lf 10268844169)) (node (lf 12013854883) (lf 14630469686) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 1130491477466808342) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507192058063) (lf 828752501322055700) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 9150422815860589019164) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 119859653066816) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695947) (lf 1130534359360454692) (lf 1695947) (lf 1695947)) (node (lf 141303956054201) (lf 828759099197227040) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84122774184073) (lf 8265006130714777223212) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686381) (lf 136353669906516) (lf 16174686381) (lf 16174686381)) (node (lf 8120967257) (lf 1130522267282505802) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 855785096081817648) (lf 3195173) (lf 3195173))) (node (node (lf 87971467526284) (lf 918833287144243252) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911211163) (lf 1130500272620437512) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806339) (lf 1071931485487693832) (lf 6778806339) (lf 6778806339)) (lf 112157300195339))) (node (node (node (lf 95118293049477) (lf 9150539907251877609496) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148121765) (lf 868406) (lf 12148121765) (lf 12148121765)) (node (lf 5973254153) (lf 1130534358420930582) (lf 5973254153) (lf 5973254153)) (node (lf 132507192107185) (lf 7231979442191768993812) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 83417800140907063963435012) (lf 116558702215196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304007577771) (lf 9150666030031676768320) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933443) (lf 138001058709546) (lf 5704933443) (lf 5704933443)) (node (lf 17249018049) (lf 882793493264105504) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307817394313) (lf 8265123224305089069100) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148170915) (lf 8486529217773582450784) (lf 12148170915) (lf 12148170915)) (node (lf 52232909905995) (lf 1130534363252768862) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244337) (lf 104465953325118) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 8486511179185817124916) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405471) (lf 1130485979237498892) (lf 106115691405471) (lf 106115691405471)) (node (lf 1099008066820260004) (lf 8781316788803793485836) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 131948912394247))))) (node (node (node (node (node (lf 548869) (lf 16643981323) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 8855464075059188760628) (lf 14966841503) (lf 14966841503)) (node (lf 105015844126878) (lf 1103472078054785036) (lf 105015844126878) (lf 105015844126878)) (node (lf 61029942616103) (lf 828750301761896460) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918820095555379332) (lf 119856968712216) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15369281669) (lf 864793390150582330) (lf 15369281669) (lf 15369281669)) (node (lf 7047159817) (lf 1130496975293464602) (lf 7047159817) (lf 7047159817)) (node (lf 1153054011731837104) (lf 81370840432660) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516339626131) (lf 8486511165991677591580) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062946280693907620) (lf 8855392030659290234956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 1103500667370799146) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 765702101975515172) (lf 3187075) (lf 3187075))) (node (node (lf 7969822190145161576596) (lf 8412724198492798189612) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 8855473106447699329120) (lf 1482805) (lf 1482805)) (node (lf 51683154083866) (lf 7010429355525432049672) (lf 51683154083866) (lf 51683154083866)) (node (lf 3350935) (lf 107764488208452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 8486276976612030644248) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 1035930175722176566) (lf 123705863954585) (lf 123705863954585)) (node (lf 869299194036617376) (lf 1130534357749841932) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642341) (lf 101164465651724) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695919) (lf 136349643374616) (lf 1695919) (lf 1695919)) (node (lf 12416508069) (lf 8412724206189379584058) (lf 12416508069) (lf 12416508069)) (node (lf 119860593524939) (lf 1130500274231050272) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023651) (lf 882787995705966614) (lf 2023651) (lf 2023651))) (node (node (lf 7822230218758660702340) (lf 810742494550982700) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 8855473095452583051340) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 1130534360165761072) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 882806693175001126) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 11543593004) (lf 120407060603027) (lf 120407060603027)) (node (lf 30239992635415) (lf 136354743648356) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 720650714149552136) (lf 123710025195727) (lf 123710025195727)) (node (lf 3219847) (lf 882809987549134910) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 1035911484024471576) (lf 13221666949) (lf 13221666949)) (node (lf 1335331) (lf 13690830902) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1130507970007253012) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 7969669061156398088212) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 954848888547098652) (lf 10805715081) (lf 10805715081)) (node (lf 32438747504683) (lf 8412634137495366893632) (lf 32438747504683) (lf 32438747504683)) (node (lf 129756131049668) (lf 1130500274499485732) (lf 129756131049668) (lf 129756131049668)) (node (lf 7986798647) (lf 101165405175834) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346069) (lf 94565113970732) (lf 48929945346069) (lf 48929945346069)) (node (lf 11216124826914795126800) (lf 1026937270387376212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 2023647) (lf 1130514569895690302) (lf 2023647) (lf 2023647)) (node (lf 3162395) (lf 1071957877793341482) (lf 3162395) (lf 3162395))) (node (node (lf 17594132414476) (lf 9150422829054728552500) (lf 17594132414476) (lf 17594132414476)) (node (lf 1531963) (lf 1130485978969063432) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 882780299124572168) (lf 123710025179297) (lf 123710025179297)) (node (lf 1116991671687872519) (lf 111057654382666) (lf 1116991671687872519) (lf 1116991671687872519)))) (node (node (node (lf 614411) (lf 8412634115505134338072) (lf 614411) (lf 614411)) (node (lf 1351717) (lf 1117015860944044086) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 134702523662358) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080995317645164718) (lf 6494019607249497178132) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161240211) (lf 8486367050803601473564) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1130507971215212582) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410180837560) (lf 909828290536620064) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 119307817394327) (lf 8265060173910305767468) (lf 119307817394327) (lf 119307817394327)) (node (lf 16174817457) (lf 8855464095949909688410) (lf 16174817457) (lf 16174817457)) (node (lf 16711885013) (lf 138003205521488) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 1071957878195994672) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 8412670159695316156468) (lf 6375612447) (lf 6375612447)) (node (lf 1126002723126591642) (lf 1130511267736879112) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363)) (lf 119853881704455)))) (node (node (node (node (lf 286739) (lf 7084252369413516525592) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 126455917625396) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362584112) (lf 1130496974353940492) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526567) (lf 7453223273088327909388) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139275) (lf 9150593950447406153752) (lf 139275) (lf 139275)) (node (lf 125906229436549) (lf 8043699252721969889338) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829174300739) (lf 1130507970409906202) (lf 58829174300739) (lf 58829174300739)) (node (lf 974931) (lf 720658409120333846) (lf 974931) (lf 974931))) (node (node (lf 99516339658901) (lf 123155772080156) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 119860458373196) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 138000118644778) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 855785095276511268) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442067) (lf 9150593961442522431532) (lf 50029725442067) (lf 50029725442067)) (node (lf 29140413874196) (lf 9150666047623862812768) (lf 29140413874196) (lf 29140413874196)) (node (lf 1126021967331868874) (lf 828744803935240200) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244369) (lf 111063023091786) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 810731499434704920) (lf 1409392645) (lf 1409392645)) (node (lf 123705863938201) (lf 12482723894) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027619828400288) (lf 1130491477332590612) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 61030076801099) (lf 7231979437793722482700) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731789) (lf 9150359765465805717532) (lf 2214731789) (lf 2214731789)) (node (lf 12416508041) (lf 125356808634426) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 1130514567882424352) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 972859989864153110) (lf 2056371) (lf 2056371))) (node (node (lf 84022336846697872777953286) (lf 8412526040109193527340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 9150666036628746534988) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 138002266783818) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211535) (lf 999900283486847014) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 918833285130797108) (lf 120409073868947) (lf 120409073868947)) (node (lf 531458844581576742) (lf 9150666050922397696102) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14967070927) (lf 855785093397463048) (lf 14967070927) (lf 14967070927)) (node (lf 1116978477548142603) (lf 8191327250706466537534) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 188423) (lf 9150422813661565763608) (lf 188423) (lf 188423)) (node (lf 3422871587) (lf 116555346772022) (lf 3422871587) (lf 3422871587)) (node (lf 6778691653) (lf 137998642053140) (lf 6778691653) (lf 6778691653)) (node (lf 62129856929895) (lf 828750302298767380) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 85769020948508) (lf 1204243) (lf 1204243)) (node (lf 90067113590792198824411146) (lf 112163071557696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1130514568150859812) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 882790194729222170) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 7084387488397454164012) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 1035944469642133588) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1130525565012131902) (lf 1777753) (lf 1777753)) (node (lf 3326235) (lf 855777394668585002) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397517) (lf 8486367063997741006900) (lf 88521223397517) (lf 88521223397517)) (node (lf 32439015923739) (lf 1130491476527284232) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958062240) (lf 909801896888844296) (lf 123709958062240) (lf 123709958062240)) (node (lf 105557411676171) (lf 130849266532432) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 80999653353768227677749252) (lf 9150503878454858579992) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10773132750418740527108) (lf 1117018059967332406) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1892547) (lf 134700241387542) (lf 1892547) (lf 1892547)) (node (lf 62129856913457) (lf 855785094202769428) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801122323) (lf 105563585773596) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941055082509) (lf 125357211287616) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 1130522264866586662) (lf 6510223437) (lf 6510223437)) (node (lf 2056429) (lf 101165808025632) (lf 2056429) (lf 2056429))) (node (node (lf 88520954912905) (lf 8265096202707324796972) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 134706147213392) (lf 16711884953) (lf 16711884953)) (node (lf 3195179) (lf 972874282441506864) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 9150539922645040398388) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211759) (lf 1130522262853320712) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731139018789) (lf 7010429357724455305228) (lf 57731139018789) (lf 57731139018789)) (lf 1026943867054456843)))) (node (node (node (node (lf 1204357) (lf 8486204919017992585240) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 9150666023434607001652) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691389105) (lf 138001058463756) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911015) (lf 828755799320117260) (lf 16040911015) (lf 16040911015))) (node (node (lf 647179) (lf 9150611964845915668504) (lf 647179) (lf 647179)) (node (lf 10847144907794593103878) (lf 8486457139288823463994) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 1130522264061280282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 7010528442413815775254) (lf 679987) (lf 679987))) (node (node (lf 117110136316053) (lf 9150611967044938924060) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 8855446073854818779212) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1130514568956166192) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 7231979450987862016036) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 9150611975841031946284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101716973625493) (lf 8855473108646722584676) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956382669815962) (lf 828747002958528520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 12348883024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 8486313005409049673752) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454617) (lf 12885426230) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624713411) (lf 1130494775867523092) (lf 13624713411) (lf 13624713411)) (node (lf 60480320979018) (lf 7969876222341210996748) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 3288473609) (lf 8264952078723155656732) (lf 3288473609) (lf 3288473609)) (node (lf 12416589961) (lf 1116994970223198266) (lf 12416589961) (lf 12416589961)) (node (lf 43985633099844) (lf 1130525562998865952) (lf 43985633099844) (lf 43985633099844)) (node (lf 9224480056518695862450) (lf 6272631660065350516762) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256632915856606773254) (lf 9150395803058917769260) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (node (lf 1777875) (lf 138003206307928) (lf 1777875) (lf 1777875)) (node (lf 3326223) (lf 855775195645329446) (lf 3326223) (lf 3326223))) (node (node (lf 981886983818403986) (lf 1026919677798301748) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 16107044970) (lf 12416622745) (lf 12416622745)) (node (lf 53332690018385) (lf 972878683709308936) (lf 53332690018385) (lf 53332690018385)) (node (lf 981879282806915079) (lf 7969903274725300846660) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 9739988966106397196292) (lf 8412580072309605793816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013838499) (lf 1008926169741606966) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 137998642249748) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833871) (lf 720657311219318804) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5570224147) (lf 7527109337371195686940) (lf 5570224147) (lf 5570224147)) (node (lf 102816082665643) (lf 116561118134336) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 1130525563267301412) (lf 6375989323) (lf 6375989323)) (node (lf 8121024600) (lf 828753601639006240) (lf 8121024600) (lf 8121024600))) (node (node (lf 396334361072549908) (lf 837764095804915756) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 132504104607919) (lf 14227947604) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901717) (lf 134703328395332) (lf 8120901717) (lf 8120901717)) (node (lf 3277089) (lf 909820588586516522) (lf 3277089) (lf 3277089))) (node (node (lf 87971467575444) (lf 8265060178308352278580) (lf 87971467575444) (lf 87971467575444)) (node (lf 32438948806682) (lf 1130494775062216712) (lf 32438948806682) (lf 32438948806682)) (node (lf 1859683) (lf 74773770665992) (lf 1859683) (lf 1859683)) (lf 105560230330375))) (node (node (node (lf 95118293082253) (lf 8486457120597125791768) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369281699) (lf 15435874358) (lf 15369281699) (lf 15369281699)) (node (lf 7047094341) (lf 1130525562327777302) (lf 7047094341) (lf 7047094341)) (node (lf 62129789796400) (lf 972878684514615316) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 29139004465157) (lf 8486457122796149047324) (lf 29139004465157) (lf 29139004465157)) (node (lf 26391299260428) (lf 1080969471202246720) (lf 26391299260428) (lf 26391299260428)) (node (lf 101553901350691461298487312) (lf 1130534359494672422) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140754267570412) (lf 7969849211738563002400) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 119307280490633) (lf 8855392013067104190508) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959873587) (lf 9150666044325327929434) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930329) (lf 1130534362850115672) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326251) (lf 1071953475720249392) (lf 3326251) (lf 3326251))) (node (node (lf 10805829783) (lf 9150566944242804670516) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 137997836943368) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 57181383196708) (lf 7969660049559096819724) (lf 57181383196708) (lf 57181383196708)) (lf 1080989262411497483)))) (node (node (node (node (lf 1597587) (lf 7084324427007554584600) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 918836583665713206) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744801) (lf 137998105182220) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500755045) (lf 792710507210866700) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 1116976278525526040) (lf 1433745) (lf 1433745)) (node (lf 15503515811) (lf 981886980462428218) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 1130534358689366042) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 972878684648833046) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283269) (lf 126454307012636) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243495) (lf 1026932872340865100) (lf 4228243495) (lf 4228243495)) (node (lf 46734747664404) (lf 1130522265537675312) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681))) (node (node (lf 87421711769747) (lf 9150620983040286703660) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098977826827436180) (lf 1117018059967381604) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12913153249393756454942) (lf 828750301493461000) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309935) (lf 130854232637544) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000375941) (lf 98966247473176) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773784) (lf 1035940071326974006) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1728707) (lf 1130500273425743892) (lf 1728707) (lf 1728707)) (node (lf 16175177957) (lf 972854492306014220) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 8855247889082935050268) (lf 5436219409) (lf 5436219409)) (node (lf 101166211170440) (lf 136351925076026) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886871749) (lf 1130494776941264932) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007221) (lf 828759098794573850) (lf 2007221) (lf 2007221))) (node (node (lf 86871620378770) (lf 981879282806997036) (lf 86871620378770) (lf 86871620378770)) (node (lf 35737416605713) (lf 8855446078252865290324) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023641) (lf 16845832296) (lf 2023641) (lf 2023641)) (node (lf 3211543) (lf 828759099868315690) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 1116991671687888948) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 1130480481410842632) (lf 16711688377) (lf 16711688377)) (node (lf 53332622901328) (lf 855758701360300040) (lf 53332622901328) (lf 53332622901328)) (node (lf 918833285130780683) (lf 107759119499332) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 83572548509828) (lf 9150449835259330035736) (lf 83572548509828) (lf 83572548509828)) (node (lf 15235080355) (lf 1026943867054456886) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 1130493676490096662) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192058031) (lf 738671708118220820) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (node (lf 95669055742114) (lf 8412724209487914467392) (lf 95669055742114) (lf 95669055742114)) (node (lf 14966972619) (lf 1130496976098770982) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315284696) (lf 7010555469509138186272) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 101715094462613) (lf 8412580083304722071596) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751766673) (lf 1008926170412744794) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288921) (lf 1130525565817438282) (lf 6510288921) (lf 6510288921)) (node (lf 3227941) (lf 101166881570864) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 8855355988668131672116) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 134702523547656) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 5534689831825006821388) (lf 7181492323) (lf 7181492323)) (lf 13690830859))) (node (node (node (lf 112710479093893) (lf 116558433779736) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611185285) (lf 1117024657037197366) (lf 11611185285) (lf 11611185285)) (node (lf 7046995977) (lf 1103469879971020826) (lf 7046995977) (lf 7046995977)) (node (lf 141303419363505) (lf 855765298430066708) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83418980732527781374738436) (lf 981870487788011548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 95119232770189) (lf 131954281152576) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 1130507971483648042) (lf 5704933395) (lf 5704933395)) (node (lf 17248952545) (lf 882793494874718240) (lf 17248952545) (lf 17248952545))) (node (node (lf 119309428072601) (lf 8412697176895033917484) (lf 119309428072601) (lf 119309428072601)) (node (lf 12148170899) (lf 8855464099248444571744) (lf 12148170899) (lf 12148170899)) (node (lf 52232909905947) (lf 134706147213416) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260721) (lf 972881985465417790) (lf 3260721) (lf 3260721))) (node (node (lf 12819095707) (lf 1008905279691817012) (lf 12819095707) (lf 12819095707)) (node (lf 105565935583406) (lf 1103466580496564236) (lf 105565935583406) (lf 105565935583406)) (node (lf 1099004218327990436) (lf 7453160222693544607756) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 131948912394251))))))
set_option maxRecDepth 524288 in
private def p39497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac05a8149211b015c04d908d0e31425e16583330e8e438c125831d00ca07e4101820703be1bac37482e921ce0ffc20483450ef240d4383876d05a218cc636804f212d439e05d80bf1965438e0fc81ff0406081c0ef8cfb190e318c6858ca5062e018c02784db0176026c39687070ef20c5c37583ff08120d2c85bc66f1a1d1d363ce874ca12f0c740328d17199e32bc6af82e90176136c84947478dd6438a165c6ef0dd60b2c3a39097066642dc18390e384b60b92862c6eb2189425e3a382cb0dde1bac87181df212e32f4865830721cb0cbc20350e3a1c6349c85bc6eb216e0ffa871c74719ee0b2c17386ef0dd60cec183832f05ca007484f8c9f00c6438c87080bb197a43046a150e3865e41f426790810152081c6be50e18626014437590dba1be424a3a3d0db03be1d1c16582ff1a2201941808d270622081c6be9081040631f402781f9197a02ec04d872d0e0e1de417383450dd6437e20483fea1b71bac86d90dd8666101a86dcd4321b6427465e50db8e8e0b2c1808d2705fe344467b80510622019417386eb212e0ffc20490b4a1b3073c27650d78f4a1d8a3a3cc270596434c8658cbd015e018437787471a220c2c86b8207040607fc6be8c7d193e436c0a490d8a1b7013c84090972176026c18c82a519ed435e16590d306521bac86b50d985662fea86bd0b7080543563d387488e8f309c16590d3219632f405790970652018417386eb0dd20be41728cdd003a0084018909f193e06fc03787230e0e1d1c86a8403014a081c10184ab1afa31f46b280d50b02066286ac2cb216e434e37786eb06120c3419790cea1a30c34867c25505c943363a487a70e5d432e0fc86eb0652106c20142cb8596350a864c751043142ee06a804f2175431e846875089db1bac37481b485971bac27690c10596349c862c41707fd430e383871900ad430637581f90832100a165d0a11a220b2c1748cdd09da32f415a8bfb009a02ec84b831100ca42cc103820303fe35f463e8c9f2102052485fc0d5217b026c85dc73121731c34855c7410261427e0ff907689db0b2c8508d1100ca1bac04f80a3061e0ccc1948cf71a4e0ba41758cdd184e010404281bb07fe102420c8cbd09da0ad45fd44ed89da05040a7814918b231f4388c0d9027d13b605d909700a2085c3a887570e0e1c44396877f01360d2c2768d70a1130a54843c7430f3a1da24c0c12f00ae1cf43d287188f6f1e9c39d42cb8dd642ac3db82cb07fd1ede37487b7213e4284688809d040e080c0ff81f91afa31f464f80d5210e41fa165c6eb080e10248508d110dd21bac855895313020b2c3db909f00ca027c05383291a4e422465e84191a8542ae85090ab1a2142de20b8d42a157019485284092156427c3758407061e0ccc1948cf71a4e014485ad08b1ae142ce3758406a1631d141268295215f1c543b550ad8bb618da855c6e9040e07fc6be8c9f2153160483f50a78ed6026c38a8734a14b1bac1ff50a38dd61ba484a50a18dd60cbc170509fa12e32f46a1909d8dd6426e20c83fea12f077c37586e903c2078c84b5099849a0a5284bcc7d193e425607081b8a1270d14848c09b211f1de4846c7a50e59422e37480bf068a1de4383872d0136134483f50898dd61ba405d83450ef21dfc38387110e5a1d5c04d90811afa16cc2da821b037642140da8c9ea10f327c65e90852102018c37586e90b0226044a982cb03321d24385872f013602f46b85085837606f40df8c59184e420e01f8084a1031ba426b907fa06a359283ec6eb20f7027404f8406a0f30a1481950778dd61ba40dc50758d5a1a9423984e30a99100635586a50c350ffe20080a307fd41ce37583370cd2029420150718aba41be31686d0a0db1af42b386e284bf097412f86b6a0d70d942175069841e1702833c0790999419636186250da1418e0c881c4a0c31ae437c86e0a0bf1ae437c86dea0bb096401150578d7214042b39056a0b713ec2c35055821e415282cc2130821415e08e852ca0ab1ae41bd83bb0735414e35e85010ad20444296505184221042827c6bd06f6045c1cd504d8d721b7a825c2350ba90dae37583e307ca0e0416f435786d60d5c05445eb803a007c2f5504980f208cc0ec504784c6411619882dea08708c403c81d8a0830cbc16e503f865a0b7a81ec6bb0a5540ee00b801f08c540e61f183e704aa40de19782dea00310f4800503589ba10f425550338d7e0ecc1cc503182b6036409046e78df61b9a817c347205b1d8c815c7a50ef10f9e37583e6a0531b342395027818e05bc02f50258f3a1d0a811c37b0731096612b82590d6d408636684dd08e5407e26f84aaa03b1b2c36f501b818e07dc0b1823aa0331a04345832b202f139c05450158dfa1b9a809c6c90dc9404626884f6a01f031c0fb816304794036063817d00bd402e0b98578848b0364091423f848a027411f50098d721b9a803c6eb15714016065836ca0070cac333500189ba128a7ffcbe90b022fca7fec6bf050a180a7fdc23b047a3fe638186f69fef10d42394ff5851e3fce13d80229fe31b142b086d49fdf1a8437b4585891a16127f6c33105c13fae32486f69fd312342c44fe781ce06ca7f2c6c50da93f8e282850700453f8636a8fdf8d220e2a7eec6510ca6026a7edc3410cf53f661bb83eb07a13f5e12d832d05453f5627884f51631) (ReplayFast.packedGroup 6 0x5ec32c4ab1a202426c3cd805105961364033834321de0c5c37782e721a62ac418382b51a1e2f6433780b72122077c0f190ed21b23292558d0d305ce44043cd82cb09b2019c87790970dde1bb437586e90d561a9419782e5079e007484f914b21c202ec64086830c3632ec337860716da2ac45d4848d01062c9a8a5c1e303d23202880c79b05961364033834321de425c375910118c60cbc17082e5079e0b9c00e8c5d213e02ec62d81e121c144063199100a24b1dbc87bd0f7068d440637786ed0d561a94341861b18f643e633786071751426e1a18c6922020f3c05381f90dd60ffc87c81e903e21ba4646909b1a7543e61a19101079e0cbc37583ff081207e416584d921de33f48868c1721b232341659101079e0cbc67e86330f36136403390ef062e1bbc37686871a6602fc33890f898130ba460450278072409a3cdd0970f363392872c02900ad426e89284ec8f37425c375879b2136328a3cdc2cb212e43bc1a18c61009e136403383170dd602ec0f1809b0e5a1c1c3bc8cf50cde1e6a1e7c6eb221d0d0e8729097079e0d0c8a4d14319d1451e3d38724a12342441a351438dd240d21a1c2cb06860f3c3748607206a358a87cc24d00a21bac3748b7122861c1c3bc879ba1be0d2a1e7c20321460d0c84b82cb079e32143038c9c879f0b2c3cd9097079e43e28a2c0bf19d543e631990f90a9233c28a0d127201d0f3e165879b0c660d0c30586092282160c34c83cf200d450e396876d0136064c16a51418dd22dd289fc5491ad144f62a48c20a1f31ba42c08b748f37080c85190f306860b2c8778317212e1bac3748cdf190e014481a85490f36340468584d903da160404d872d0e0e1de41ff84090696436e3278b748e17010404243438406428c16590ef062e425c37490350a920d0c8728cdf1a16321c68084db00ce1e6c02885491a161bac0f6870b21b51e6e05580bb016e02c46528bd90f36303a385c2030a92342c2c081ed00ce014485182e70e16026c05580b701622f646078b6ba24e44a2385c2e700ce014439787310e161c343a487890ece0a5c007801320fa066424a81bb095a01b40458c0e8687080c2a490a3059643bc18b9097068643e43199139190a2dac678513980ca0144126911305a21d9489bc7a70edd2dae165909721de080c1a190f90c661ba435586a50b02186c5b550f980ca080c2a486e9206a428c6498ce91abe07b426d90e1015602ec05b80b1195e2fa460d879b82c6196601b805e868701942a486e9206a428c18b86590ce219bc1a1879b192633a46af81ed00a2444c26d90a68fcf43e43b3479b8dd218cc6b4879b00a244e43f3479b89b235a4032879b0e1a1d9c8898cf48ffb08d4217479b8e62026c0f68c948cb315248518317226e136431986590f361c343b387fd19e244ee02891128ffb1bbc37686830dd21ff45b8911322731604642513780ca1524374903521460c5c6498ce91abe014488984db03da1d9c3868731013602fc6ad51358dd6446c5d4513399d22fa488980b7205d44c604d8071225f1cb43d28722a25b010c044512b81620bbc1a35129806e0212455c8ab117609b44884ab18dd61ba45b68ab103222472893d12100be058c0ae81d6a24300dc01c81da8e2f026c38b8736a23f1cc404d50e58406439288ac24705c9444e1268296a1df43bc8898bdd016a44546535113a12e0b2c88990e51a26338467d824d22220c8402886ef0dda1bac35586a5056a1a0c30d8d25060e181c14b87670e1a1e6c68d866d133a196488dc2c91561444e87781f9194e02f468d51018dda1bac88050ef8596444484b8ce10642014437590ef0146077c0ff8c8900c6026c398870d0ece34943038297048e09341728cfaa1df444c84b8ce10596449c8728cfb223643bc890511b849a0c84028911b21463224888832100a21d9c3868731223e026a872c6eb21c9449e375806300ca322467d9077065e448e00e82e4a243444419080510dd6026c398870d0ece101c1978cfb049a446a88ec32f05c94456375911507fd43be89190ef222f436465351138596444484b8ce10642014437586e921a6304c850806119f60ffc88b911d2226026c20380a72246329c8908c6521de07c42768d21224b08d42d9512383c2078c64490a318c944868518c89223f07b42a48d20a23b093419080510e621c343b3911b852e44663038d24a22f1bac1ff8c13015e329c88ac4191a25444e03081df03f2026c0578ca6a2231ba426c90351a2d35b6338866f1ad9443e0fc8406a21b019417580b10011442e3a0812ea2131354682510780ae000c09743498692026a882c06f068a440e39290f78f4e1dea84bd097054e1bb437590f703f2440621783fea1ff43ec04d50fd8f461d0287dc74121f31e8c39850f7866642ca1a4c73506921c5638a878080130c5c374834521261de4004804f0e0e318c3b6903505a243d63198c6ca1e7018c0328c86a1e302fc05b8beca12f0ccc3759097080d43be64481e918c943b664381e918c543a68748ccaa1d7074c84150e985d233f2871c7a50e79425e19987470596077c103820303fe07e48718065063a425c6638c5f1906328466b80bb09b642fc0a48ccb055e2f4a84bc2cb06661d1c871831d00ca07e4101820703be425c6538c651a42136c87390e917b942fe02790bea1d30abc68950e7809e)) (q (ReplayFast.packedGroup 6 0x184058802f00de1c9439187a70f4a1dec3b6917f05ca0c3c1988347230735548c0c6711a9145fe60c80611a2a33fc18882d1049a092c6738ccd054e34aa8bdc2e519fd1ce637686ef1346269c8778429085a0ecc0fa90d9061a401c50a83730e7145e657b8c8f22f2268e20489a3200d45e607e8af7191e269c4ca8c89062a1bb437790ef085245e464390f322fe0c1c64282b5049a2f2c16880b720571db48158344a2f31bb44ca8af7191e43bc21483b322f20b14198917b142a45f61b983d6a1df1bac877517b993e322437686ef0dd632543438ab58ce22ad28bccaf7191e265407e86ed230232148bd917922fa10b28c0c74722ff1bbc4d38307054e32328bcc99515ee1bb48bd840908520efc1de9178a2fb07dc62d83a914f945e64ca8c8915ee323c18a80fd22fa45e43b187a50ef20d1405f8c94a2fb26546448af7191e0c5407e86ef0dd60ea44d38bb918b604fc00e82e5190e0c1c89c8281193a187c5d0517ba00e2bdc4d18c8ea2f301443759099052a445464350ef93462a1a57bc99521de45846444af18ece0a524cac0fd132a43bc07e89950dd60ffc20b8c8c932b401c4ca917b134729f41f58afa932b45e419d8d51081e1aac34e82b10dde17f44ca82ab0d4a2584575835d069a2bdc30e917715e126561ac83bf06ce268c4ca8627134945e68bc917b86b2269a8bccafb200e34ac1f58a7ca2ef186c272866481fb03f4803516d9a560a9c1558ccd05d2345266dd1431a8d2db66a384d91aa90de637583788e77095417143c983fe101a1bcc2e305c20074051907681fb03f41bc83d706ee29f21bcca7d06f20fa4173869d0d561bb437783eb15f60f2464682a705620ecc1de8c85191210b450a88a107520bac62d8c0103ee04fc061804121d600740448c2b052203d42fd845916ad0f2634e86af0d561bbc6419033142a09b42fe8ba086f30f241f4869d0d5e1aac37686ef14fa0fac57d83792066285439d83bf17722db40fa842d06ce2edc2fe8ba104da189c66d4b6d877a22843579033142a428c34e86e90d561bbc37581b901b62db42fe8ba104da30cc6504b6d858a108486c8c0918260bb4663473b8dda10ac0fa90d9182e0bb466543798dd21a7435786a50dda1bac1338739085607d437081b9036a2ee406d822d046a0e6c4508b8d06f2285239cc26716d90de62b08fe0858f07d486c40fd87a60f541bc837706e60b1c39d80fd21de2f2c64682b7056a32241748c8281fb0b9c6478be3214631ac8b68c19018244a48b981cf188e32b40a190a318d6030489481cf195a078c8b98c47009e04bc39e87430f4a1e7439c876901fa426401a8ce7055233328b6c2ed05d633341598d148e771ba4375916d191e428c6359177195a07d40dc90d901b6306462380ad028a1cea8bbd0a318d602d40a4873aa14707f4851473ba2ea013417380570e321c6c3d287a70ec61cec84c8ce701fa306417682eb199a0a9468a40fd8dd21bac8b98c4701fa06ec0da81b7013a005c04251738dd21bac8b951758dd21bac01380291832311c8b9c0db03a206da8b6c04d00ca1bac8b790ef22da100c0ef8203040e07e462d8c99190202d40a4812f0e861e74399809b22e3135c8a18c92a2db32341d989baa1df45bc37581ff22da43bc201516f866e0ca41a150ef83fe1bac8778353080d43be0ff90ef066e42ca8b6c1ff0dd60cec1a1916b866e101a875c0c321d545a61b983d2a2cf321c3198c929fff3ffc5e551658dda1bbc273915ca2c70c441898cdea21f443c217516186761bb43778343066e42cc8afc0a522bb1a2c332515b89ae1c328acc0c12251455e06d909ea10702748414c339866050c62f5155840604fa899c33b068530268998c09181d454e3749151a06a34028a7c409069545363d18766a297318c61d8bd9229305140975135816e02c45df513385de0bac66151018eaa43e63d1871ca1db1ba481a8be8a1cb0144872509d8dd2136438643a7809e43b21a1c343212e0e9c8a443438dd240d41a1509b817e026a1a1c343074e34ba1a1c051074e0d0c16590ef062e425c37786ed0d561a9484e909b056a1a0c30d914318da2fa46b1866f0c0e226c0a48caf21820cbc68091352265434e1b9838aa1370e9c877909705961bbc37686ab0d4a1a0c30d90d3199e336c84d866f0c0e0c1c66191351341434e15e909d21a5426e37586e92135434e37490351ac643e433789ab21a619660608658a1f30b9c17490a11a01438621b84cca1370cbc172802109562ac605284068f37450c697470da06a33a2383c0bb016e2f3a1d3d0ef212e0b2c3cd909b156218cc1d380bb214a106438643a785962ac4319910121361e6c26c806721de0c5c84b83a703be078c0f4870705d61c3420c86ef0dda1aac35286830c362bec1a08ba90c0e309486c8c9c8e0f093437582d10eda1c1c3bc90df0689427637583bd07fd1c3637786ed0d561a94341861b21f232ea1d3c051062e1bac870809b05d21cc4386876721320e9c1ff8b6d87660e2c50a4ab1a202426c3cd80510596136403390ef062e2ac48508b6d213a32940f1809b0e621c343b3914b17b20ad46878cc30c0e092414b514b80a2078c04d87310e1a1d9c39687070e32052402b80051a1e181c14b509da13a426a876c09b0e621c343a0813696db428405580bb016e02c46528bd9181e) (q (ReplayFast.packedGroup 6 0x47b60fa91bb816a439e05c8cb299af463c3a991bf03ea08040ff81df009a353c65b8d0b016a019418d8cd701361cb439887a50f461d443a091bb081634ec1558d2099af080437491ca8ea746fc04a81f5040207fc0ef86e90ea633c46a78cb7231e342c69d806506360a9c66b90e72397472c8f5d0351abd472e05280a309b21f3c6be4753a37e02540fa81ff03be0294051804d0dd21bac8e582c719ce328c0a4915b23ce47a466f837905ca0b9c00e8021036e12ac0dd8ce900ce1d4c3d3872500de302c8d38ce108160c5484947538e5e1d4c04d83ef042d47a604a91e722b646fc0fa8ca3029207fc67382c703be0134032831b2119479e0138029181645cc61b515b8dd2456a8e5c0a50146472c8f2c4db0f9e42028f1c3231a2147861558ca6a3b3102c1a551cb8dd2472c8ec91df054e40d469751df8dd240d466751dda31e33f41538cc2a3b307fc8e58cdb231e47648a951dba06a351a8ecc065239646fc0fa81df0dd20c6c87391c6a397463c8df818d01fa07d40ff81df00ce472c3198cff194a0c8c67e82a7239b439c66151cba396473430b91d799ba0a9c6a151cd814a028c151866904a633728e5c067231e46fc0fa81ff03be029405187cf1aaa32f4688831b21cd46fe04a818d01fa428c630918f18c6450c636863318fa463605280a30f9f185c334409583ea08040ff90a303be028c0268095231a31746358c77016a0c7c8db87cf237e026c39887a30ece445605186eb21320a5488a8c628f9f428c0ff918d18d60c7c0fa8c5d016a02540c680fd009a1bb42168c6508161f3c8e1518d83ea014c8e6918d016a1c1c653518d812a07d410090a303be01348e5831f130246240a48c2f196e45cc602806123aa1dac3cb918ca3ab028c3759099052a474688a8ca49303013488387970ed60a5400780051301473604a81f50402077c051804d0dd6472c18f91d1239a32dc0a491070f2e1dac84c829523a744546855107809a1c843a29106a3a3472c18f809503ea077c051804d016a02b46029173234e30bc652814501a24264843812ea39b472c18f809503be0294051804d239a1e743998769052a0a6c0068605013619a48e7c4db210147368e5831f012a063407e81f503be0294051804d238a1f448e6835d0cca2a0465e864f1fba1f9e3f3829aa39b1bac5178379129a0b2465251cb812a07fc0fa81df009a45d465680b50292015c38c87a50e7a04d28e4c6e914b9471e81a8caea38b1d0c0ef804d029204d21fbc09b07ee1ccc8e0c79d0f0946ee0ef804d0dd21bac0a4812f042e033c8dd4095812a4702863c09b218e08728e0c18d01fa07d40ff90a3009a1bb462e8c6b016a0c7c8e0842d2366102c3ed91c3a14607d462e81ff18d6102c1008c77236e077c375909305ce0de463182c915154706851820118ee46dc0ff8c6b063e07d462e80b503be0294051804d0dd21bac8df809b0e5a1e9439191c117fa009c8e191891852036c0db81bb00e212b42538c6d096231c28e1d0a323822ff4013820118ee46dc0ff8c6b063e07d462e80b503be013405191bf2119430e861872ca383428c1008c77236e07fc635831f03ea317405a81df009a028c8df809b0e5a1e9438c9173185200a40a78056a37f01940308c63237b469c5fe51b78dd2135c81a8c6c812b07d40ff80a3009a1ba437583a922ea32b405a814900ae1c6438d87a50f4e1cb439e8725236e025418983191a2a33fc1bc91a705ca0b9c60c801d00de46ee0dd81b6a36f07fc0fa8cad0292077c02691b7188e034409851b989ae026a8dbc1ff03ea32b405a82011a9e077c02691731832018404d91b589ae336a8d9cd15075231928d8c6eb06520f228d7c6eb198e433c67d51ad865619a28d5d1ab193d0be612a82f8a3570f3468851a984aa0c228aac0d922a9469e37582fb05c14696897809aa3471cbc04d50cd879a026c8668196a3430cac34042c7816a02b465182c71815467e06980d1190a428c630519d99f60f3468a42f98dd60be41715189828a46228bbc6ab0d4a45da8cdd0f90e4d466606a812e96cb2d942468b1ca32f01941674af795ee026a8cac153029a30a28c9c1f503b9464619282e4a31f1bac196518d8e6a026c26b9143195d462e02680b503c6085c09790fd0ea946260a78c5ca30f1dd48c2c7970e5545fe06283010e1545e611b85d48e2f1c5c3c8432d84b60cb417251398f2e1c4a87bc017006e07740db4af78f3a1cca0afc6ed02be056c215499589f6156c28d476d8e6a026a3a3cc8f214631aa39cc373071903f637486eb01fa265457b917921461ce468a8c6b009e1db465680bb03c643dc05180a50402353c89c8cff05ca1d1c0108ce709560c4c6a3806709ae42443358665230544e6188917f1aaa19a430291390c2e339a8bfc4db22fd43de851873918d61db465681e3009e345437486eb037206d400e801f01b607748c28cff21ee461c6aa917f099e13642558d46a2ff0c4403280bb22fd461e27291818dda1bbc8ae50f79a2a33fc188806501761ba405384ab1a8e460419a8ce72272093430282d10cc21dbc33590f6a303345467f831100ca02ec8c08d54a30b428c63581e30176013c37486eb06f20b9404180a7061e0cc42538d551a8e019c8c0c4d922ff4604848476d8e72345437486eb03ea06e40da90d9003a036c0dd8c19188e) (ReplayFast.packedGroup 6 0xc7c051804d0dd60f340c88d0b05ca0b848d3824705ce308414a80ad004e01bc8c2876a98570ea418f8c2a997f0b9c1674c2b83f603540ef804d026e1d0c3ce876923a92bc664c81fb190119561d4831f0caa1f4404a81df009a1ba481a8c9309ae30ac04d83a70e62003c3d18af09857025405c8c948cab0fa409680950b3208248e481df00c603541f8819111aa087c111884b14d2166c02a83a687e31bac51742998006025405186e9190a328c1e781fb19ce33c414c83f106931ba437591c907d62a9214cc003194607ec678915b01460f3c6738095190a018c0ef80a5009a1ba4375829919ee1994335865519be0b94170802105ce12ac67485810f360d8467080b7062a0d223cdc6e915b919560018ca303f633c405183cf19ce025464286e90dd60f3432a83f115091956051800319460f3c673831b014a0a6467b86650cd607ec678915b04421954670871d8842339232ac095190a018c0ef809d009a02dc1a482e705d60ba4605870b197d0a660018ca303f633c405183cf19ce025464286e90dd60a6466f83cd154a0fc62c0870c8533000c65181fb19e2028c1e78ce70646456c04a8c8500c6077c052804d0dd21bac17282e100420b9c2558ce90b022b74672842119c202dc849400385320fc40018655218a339232ac3f1014a028c37686ef22ba0d0a001c149016a013432a87550f461c743a080570292077c0268003026119563cd8207029202d40ef804d043a085c0dd8c2b0e7a1d0c3d2879d0e321de4399876900ae00940008005004e195469085bb1a3519560ef80a5013a028c18983450696026c14b82e70cd619540428665184d30ae0ef80b50292085c0dd821d21761bb437583ff04161e6c2178207012a013485c8c83193216e464b8131019e03446158045072e05e409050bb8dd61e6c0a480b5012a028c0268cd70e321c743d287a30e7a1df485c8c8906260d1417382e905c2321a85cc1df01aa04c23cdc207029202d404a81df009a43146468d3b01aa1e6c665919f19ad1e6e04a8c8d00c6052405a81df009a0be467e90bb0632026c26b879a99af013487f43f1a312077c1f88cd7029202d418f898099af0fc404a8299029202d40ef80a3009a321467380d52332335c8c58741181606ec0de87a3186e1e0c84190f919be0c6c4e1c3cd07e50fc610580950532052405a81df014601348df8c8519ce018c06a83a519ae302c1f881bb037a30dc84182e721f2337c18d83cd138645fc65f824b059e42e43b849c3812a32146738cdf079a30dc67286ed0dde1bac2168307072e0e344e150f985ce01348d382ff19c232fc18a802b068a015c87c877c87e3335c6058095190a0a640a480b503be028c02686eb042e0fb43ab83f1079a1e7466f877f05c2469c173834519c1335e04a8c8500c60a640a480b503be028c02686eb037e085c1f68757079a1e7466f872905c20b9c013806e87db035403183ec858f06ec66b821685331bac204829907fe0b1c8dfc3a92311467e38c87a50e7a04c28bdc0a30dd6091c126917aa313082c8b1c12d012a08246a49107890614e46a64cd7a1721d52163c4090dd60a641ff8149012a077c0268c8519ce018c06a83eb19ca214416381bb07db065c85c874a858f0254642820b0dda1bac46f81bd042230dc55581790ba90a660a480b5012a077c02682c70532321403191990e7a1d0c3d2879d0e321ccc1f6809b19ae32fc87fc02b00ad335e05a809d009a015c0128027181645fc0428ce105fe458a3a9c02723110fb6374915b19e2081c67391c9134612443864299829202d404a81df21fe0fb4644829919060be43a98c868533052405a809503be0294051804d0492260488383210f2e327c3b5829887db077c87f83ed029202d402691990e7a1e9438c8cd71826009c02b50ff829202d4189898099af01340a481df23321d0c3ce87690e7a1e9438c80b5014a028c66b898100ae0c84002802b21fe0a6614c86050cd146260df806ea1ff344417c8cdc99af05240ef80b50ea70c644c042c7858e082c04a81d907db01340a481df07da466439e87a50e321d0c3ce8769029202d40ef80a5014601344c0805706260c641908005005646bc14c91a70c0a19a468843ed829202d404a81df0146260418983191912469c64342c7812a06ec0a480b503be01343748c8500c603548cc87430e821e743d187330e96065c0cc870d00c6077c2c08cf1040e339c4d183ed0922026a04ac1df014a028c37486eb03fe08040fa8095237e1d4c66b82c719ce33c465191e723d2337c1bc82e505ce007401081b7095606ec674806721fe102c67091c5234e1e74605872900dd43fe0a491e7058e085c8c58757233e1e7461b872922e601bc6054cd7814a028c8c78cd72216479487f510b8dd201940339150a1ff463c3a991bf03ea07fc0ef804d21fe33fc65280b50292478404d873123121e8c001910aa3c3463c05280a306461f3c6885189a37e07d48c78ca5029202d486150ffa37e07d40ff90a303be013437486eb23da43fc8c48149195632b48f78c2f0636009c06d809b036e1cb40dd87a50e4601bc17591e0a1ff47b43a991bf03fe077c02691f3000645d4097831b21fd4236026908ca3eb0c6c1888d14a3e707fc0ef80a5014601348f690c3013647c618d831d0f9e3552861c04d218547be6029173185d)))) (q (q (ReplayFast.packedGroup 6 0x1ba43a98cf11a9e32646158d0b079a429426c91eaa14b30ac685824d012a326403181df009a1ba404d872f0f4e1dbc16a8fdd8c6647aa615c0951932018c0ef80a50146013437486eb05ca008412384ab1abe13648534753879e000c0fb82030dd21bb43a9842d185643e47ee90a51946339c67490ff19c1429685286ed040607dc21680a30dd21bac123824922f60b948d78ca51a0243fe205858115b9429626d81df009a018c04d87330f3a1e54376820303ee10b488690ff214a32bc2c08348a21b136c0ef90a11a8d43fe852840b21fe0d22852c06309b61ba456e90a521ff160468b50f98dda000c10181f7085a136c04a81df01461bac6428c8f19023224643840b05ca1f6c12390a498571bb4001820303ee1d4c21684db012a077c0328c2b190a323c6408c89049a102c852475389b60f3c04a86e90ea603f464290f9206a459a87cc09503be0294051804d0dd60b948d38021048e300403090a78f061814239475389b60f3c00181f703be0134031809b0e661e743ca8c2b1fba1d4c8508cae8ea7136c1e781df009a018c04d8c2b1fba1ccc3ce87950e5a1e9439180a30dd6429c2c08d0105c2469c17387531835429e0ef85a2a14316042d14fdd814a028c37486eb091212ac01082e522a530ae26d83cf03be0134031809b0e661e743c2800304061ba481a81df0dd22bc42068d4695e31ba437583cd154a0fe455c85810afe18c4674895b87561c2e1d1869885331ba437582991959195e3198a9e879f000c0fb91ba853332bc1e686330b022a7a001c12d000602540ef80a3009a316c6308c7700c60f3c8db865718c61c2c63e832105321e0c05b80ad237a3192385c003012a316c0968c77014a1bac051865718c6318417091b7079e018c0ef804d0cd21994302870b0f060c4c1ae8c648f07429c14b4657800604b463b91b718c20f3c04a8c5b00c6077c05280a3009a0c6432b8c7d0cd2181414b876b0f2e1cd404d870b817231c232bc003025a31dc04a8c5b0dd2450c636840d8b020fc63198b74825b000c1028c61079e025462d8063040e31ac18f81fb18ba02d40ef80a501460134374812d13460d241f88c7d0cd2181414b8c710ed640d43cb8c6d0e6a134404d43f1879e025462d8063063e02d40ef804d07e21dac3cb8735013612441f9d14318d90fc618f82970533181c63d412d8006081463083cf012a316c031820718d60c7c0fd8c5d016a077c05280a3009a1ba409682970c0a0fc43348c6518fa40d463684d901361cb439787a50f4e1c8c3b7829918c60f3431982d487e30f3c04a8c5b00c6317405a8c6b03be0134376833b085a43bc8508c7d0cae42921e7c0a30dd6091c12682e518c504b60268003040a081c635809518b631840fd8c5d016a04b4031831f03be029405186ed0ed61d8c3cb87a50e6a1de41e791b3085a0d2c877866b1fba199463e43cf840a000c04a8c5b18c2081c635831f03be1dac3cb87670f461e0c395829918c60f341fa4299812a081462d806303f6317405a80a30dd60b848d382e70ea62ff2096c063063e077c05280a30dd21bac88a876b0ece1e5c3d187350f06026c1f983cd18c60b9401084ab18da1344638400380060a6420683cf07e20ea44ad80d5063e0fa4096809503be013461582090e16092487f43f78dd213648e343f180060a6420683cf0752256c18f804d016e2bc41f88c2b07ee35f2615cc2b12b50fde031831f0dd60fdc68583cd145d0fde0ef80a501461ba437582e505c2008417384ab212613646af43f1809a0c7c1d480b715e2256c031809503be028c1f890f909b60fda87cc6eb216a46ac816c2e705c12bc605280a30cd21994302866b205a0a6a4adc095192a121464e470b81460fc41e691af0e16108451b470b99fa0be466543cf812a0f3c6478003195a0a648bd812d014642ec578840d009a43e4695870b221a35544ad91b3016e42824adc0a50146199437486eb206a351c2c08a8515b60d74170895b059233fa886c095191e018c8bd812d03be028c02686e90642136c85291b322b60a5c3b587970e6a026c8a180ad1a8e30642c091a715b618cc67f50a58642013405b809b0e5a1cc43d287a30ef21d9c1a582970c9e2bea385c095191e018c8bd81df013a028c02686eb044210848d980b7062642846aa84db21260b9c1708cff221a0ba460c870b1999428618980a5014619a433286050cd60a5c816d02d06950f3e0518003081a0a6405283cf214a462418983190642329c6528cbd21420d843325189814a028c02686eb1956105c65380b70caa32f433486650c0a19ac1a5877d0f461d9c14b911323a146161728ca48cab19341a1440d8006025405186552176103464783cf190142ee0fd820719591036051812d0006195457884090532029437590a521f210341898319064242ec8d9440da2f601348c282970ed61e5c8a18d4709ae10328c2c0a5014618143348d5522b7181c6a8440d80c6077c0268735013602dc20650f9a2f603540ef804d21f243fe85c8294a1f3029405186eb06260c641908d15217733fc6aa82e106ba199285cc76b0f2e1d1409b4af19a9e0f3c65b46558532000c096809503be028c37786eb07d20c7c1d491c90caa2bc461582092172348405b8981028a314c51783cd0322342c46a82e505c2074c12a830ca1730ea43758a2f00c6) (q (ReplayFast.packedGroup 6 0x1cb43d28751001233fc8a98ca518c642a48bf91cc82c30254001918f21e6077c02686eb23920a640b08209231a0b2c18e809b0e5a1e943a8816d07ea31dc86f8cb687eb000c8c791c9012a0584104918d05960c7414c90f303be1ba42c09035195e31b40a490be82db0254001918f21e60a640ef804d23920584104918d05960c7404d872f0f4e1dbc37481bb032205b40c881bb012a000c8c790f300120a640ef804d23920584104918d05960c7404d872f0f4e1dbc3748581206a32bc0de81bf1896306c8bf91bd210505860018299231e472404a90f303be0134374820323a20f3418d809b02c21cbc3d387490ede46340cb800f059e0b5417383f51fba35f21fac0950006463c87981df009a026c39a87970f3e1ccc3ce878500120274051869d0d561bbc375858120fe0fd4204836d054a454433585fd0cb618845574299814a028c37487cf239e472a0b0c1bb0006463c8e4820323a20c6c1e6809521e6077c02686e901361cbc39987a70f3a1dbc3c2918d02c235f40b6ccb7206a06f40df8d5f18a63084319908305ce0b4a0b0d1d106360f34374858120fe0fd40b090350531058637686eb037a08441068aab10a217440b68161188541fe374907ea31b463400151d18dd2353c81a85811a8d47268a985811a15471e67f831d1aa9462e8cc918aa1bf052486f8216a38b466463451bd85ce46f28dfc0a5013a1ba437780850116006c02184ab098d46f604a8003231e43cc16782d30496337431991dea36f14a40b08578a35f010c042519f994a06f461d46318c620e9265fcc6317fa317c841824b197d466602681490261460e2dd8aaaa2db10dc2555151855634fa884c003231e025485ac0fd22ce327a24dc63309350fb604a8003231e321c0ef804d07d942a6001918f194a025464381df009a303c0ec81bf1206342c1f6c20518c605248cc83ed07d6085a481c6e90b02240a840c31b23c5336e0a483ec8013000c05280a30012336c68a87cf212d336e001918f001233ec04a8c89079a029405186e90dd640d468b87cf1a4e10363198ab8875b0c6c1e680110026067424982d48013029405186ed0dde457485a80950006463c3749097081a0eb4001918f212e04b485a80950dda1bac66d83f300123204652842d079a2a2a1f9c4d907e5002604a8003231e43cc84b812d03be013404d87330f3a1e140fb83ad07ea002463183cd18b5002604a8003231e43cc84b812d03be013404d87330f3a1e141d683f50e5a1e943bc871903ee42d466d86ef001233f48ee82a700560c1c1a28057181205148758c3a80130254001918f21e6077c1e680fd0592002266dc0950006463c87981df009a32f468881fb1afa420404d872d0f4a1de48eb82e906890eb6001918f212e04b485a809521e6077c02686e919b60eb464f8cbd235607dc0fd8c7d1afa0354840809b0e5e1e9c3a490a903390eb60268095000642d484b918f025a336c37489a3221218cc31883f3075a42de81a8c9287e71ba41fb84db216d0eb61e686eb0dd22a9485a80950006463c87981df009a026c399879d0f0a0fe41d681f703f60fcc1d2857f23d50eb68c786ef0dd632ac1538ca1060e0ba44ac43a5875a0e9434c5109a1e6077c3748ca5190e44240fd809b1a161ccc3ce87952142454285bc1fb23d5336e8c786e9081b42ec6478d5519fe353c2068cdaa16b000c05280a3214a199484b916d216a102c8c150b5a14a000c05280a30cca425c376820b085a45b485b918f025a025487981df009a42d404a8003231e43cc0ef804d212619463288afaa16f0294051866523060d0487783410dd62a2c05280a30cca0254001918f23560b2485b516d8dda082c00180a5014642943329097085a467c57f918f081645b467f519f8006463c05280a3214a199484b812d0dda082c2168aff081635548cf84d919b5467e04a8003231e43cc0ef804d2121462e6a7820518d545ee1748cfea1cf1cb404d494f88160f344a750a58dda0f3e377868a825b47d418a8cfe8007000c67a848519d5000e85280a501460f3c3348605000607dc0968095009a439c64c8cb700c602d48bd91898dd235a48c2d03509a2357a8bdc1df01361cc43d1876701461bac3c1911323a5439e85280a501460f3c3348605000607dc04a81df009a1ba437590e7190202d48b8910d05ca008412384ab0f06019c649510da1e6321c1268782a1cf429405280a3079e19a4302800303ee077c02686e900c6443488a90e70f06135c8e3511581461bac123824d2309443603190a5014a028c1e786690c0a077c02686e90dd602d481a910d048e003c002824d05ca454c26b858101361cb439787330f4a1e9c3ce87190e921e5402b8199041e1682886c78309a643fe26b8d5aa1f3026c205908fa11e0d2a852c0a501460f3c332800304061bac852831f06260c6467f8c2b1a29429605280a3079e199400182030dd6339c18d831519be3384615c35d05c10f3e0018203079e1d4e3a983210646339a3a9ccf7063e35521e7c3cf000607dc101812d012a077c051804d0dd61d4c67b8c9f197a35546be908100c6026c39687a50eb630ac68882e505c2091c12a82e719ba00ac3c182710c423602615c095193e018c0ef804d2102026c39787a70ede1d2404e86e9079a093416782e7210a42a40cd4753879e000c101812d012a) (ReplayFast.packedGroup 6 0x1e4c1938af08f2716043c98d648797473c03181ed1ab602e4026830f01361cd43cb879f1aca1bb437786eb065e463c1928d4719d21a1c68b8671157a196c1e5860b0c121a62578c6871a2e19c455e495b9ab61bb437585d3230632ba0afc5811ab602e404a80030dd6057c680895b080e47424adc5811aca356c37686ef079a1a043758abd0cda358a3c9c1ed063a2bc20afc0950b0235948e781ed00c6000c02686eb231e0b94674801d048e09541908ccf013600ac39687310f4a1e8c38c876700ae0a540a0813f080e06541d48d46812b1ba481a80951abe160c0af8063009a35a405c84d10f260c3c19a8337066233c46a78d0b049a07ac04d872f0e621e9c3d1876f0ece0b5484c863512b51e4e04a8d6900061bac27290851a1642840f58792a14302546af80030dd61e4c334860509a202e4031804d0636026c39887a30ece1f3c8898cf0a10b199400186ed0dde1bac17080a906c61a2a4a7c4171a751cde00190b2832702dc0568c12812b025419b91d1012a0cd4187857f0b0207b40af80630dd2064c81a804d1ab633a405c84d3049a026c3c1872f0e621e9c3d1876f0ece0b5414a85df12b5064e04a83310b02454a04ac0030dd21bbc272819309ca199404a858100061bac6a3840306ae429204cc2eb129d025600186e90dde025418d809909c2064e25384ab015210dc84284cc813316040f68063009a356c05c84d301361cc43d1876709ca19a430287cf222633a204ac58103da018c04a809922a502563758d01231e0b94123809482bf064c0af90a1066e1cdc6a750a180061bac39b8793880e353a0afc15f0f260cdc8e847938dde1e4c37484e1094e12ac21b84cd000602a4842c0c523011e4e0af858100061bac8b58d468e6f018c37583cd1a16463c198809905ca33c46af8247063e35a402680b909a21e0c169c60509ca19a214cc0c50d15057e2c0819300c61bac1e691c9231e0cc41728247012a0266375833105ca008437484e1095502560268d5b19d2139405c84d3063e024633480558c0a1e0a004c33105c9000e04a8009017232540af86e90dd62a9404c81f9001202e400183cd1a91000e0018009231e02640fd8d0b03ee318c06a815f0122077c02685a30f261e8c02a90aa82bf002405c91431ab602642c08009017207ec6b44099a376002600180a501461ba400490350f9e4422004c0950006463c87981df014a028c0268099001207dc0fc81fb07da0a6404d872f0e661e9c3ce87490ede1e243ca87cf0dd240d4169815f02da03540ce83cd092f0fc46a3415f98fa057c6aa42d3a2a64284685415f81aa0f340ce400981320254001918f21e6077c05280a3009a1ba43758009040e08141f6918d02be40d416984970e921e9c39790850135125e0cc819b01aa0f3463542d381460294001820707da02548c790f303be013424b82d30135057e8c68009040e026437486eb0376057c39b9035210b32fc5b647378376057c8c680a3014a000c004820707da081404c8095231e43cc0ef809d009a1ba404d872f0f4e1d243b787890e6e40d40b680d5033a0f348b1416d98d631b41d6849a82bf463405180a50006002410383ed040a463c24b816c8013000c8c7815f231a028c05283ed05960c7400490c519f9057e8c6800300120a6404c8095231e43cc0ef804d0136057c862820305960254001918f21e6077c026809b0e5e1e9c3c480990dd2421481a90a90022035424d8c6ca15332ac04a8003231e43cc0ef804d01361cc43d1874123894216001918f19f9057e399879d0f2a1cbc3d387890ede1d2487981df0dd208240af819b0332004484283cd1aaa40d424d8d46a10b1ccc3ce8795194a342c2d085bb1a09057e0ef809d0dd206ec0af873719b632b481a81bd037e351c6238c190c6600fc24c84ad010d336e37486eb197f0f345524737997a355484283cd05ce067400782ce82bf1ba4652919f1a161684108820f15ba057c44346318e6e026a04cc0950006463c87981df014a028c02686e9013207dc0fc81fb23a20fb48e4829901361ccc3ce8785231a40d40b08195079a0fcc6af857f200e18c41fc43f3879a1bac206419598ee160463641619afa160483f40998006077c05280a30dd20584103820501320fb40ca8cbf206a1f3c5b683cd1fba336c1f94fdd98fa13646364cdb809a336a65fd18f0f9e125a1f6d1f1231e33fc3e79080832b02640b08205012a000c8c790f303be0294051804d0dd2026c39787a70e921dbc81a87cf05a606540cb800f01aa0b5487a8c7c832b058404c82d30e621e8c3a082070b32077c0ca83cd231632b2169c7310f461d0439687a50ea2081c001918f19fe0fb4652409982c20814169918d01320fce1f98cbc8133000c8c784970132063c0c881bb0012025487981df037a06fc65f84d9228631b46258c1b22fe420c66782e704960b3c3b887a30e82466265fd07f185313446b84497a2a6136468842d382c2081c001918f231a0b4c1fad081238d0b4e0b08207040a46340c881bb012a000c8c790f303be027402686e901361cbc39887a70f461d243b787890e8205b481a83f5197a42ec65783ad0c66125c16984ad00da0b9c0458c0487eb063c0c881bb040a002404a8003231e43cc0ef81bd037e46646148bfd22fe32fa0b6c0950006463c87981df009a026c39887a30e82))) (q (ReplayFast.packedGroup 6 0x1cb43d287230e321d6c55283cd1a0a2a1c17c82e505c2009c6698019003a091c1738cd704de01bc0a0838701e206ec0908c4e82db0fc40b684d509a2467c83f416d82da0fc4031804d233e1d4c6a6449b8f4e1e220b6c3f1000605b426a84d10e1641fa0b6c1eb07e202540318003009a1ba4376849b0b661c2c3a9809b0e5e1cc43d387a30e921dbc3c48741227e094481a85490a72057c0b685d5184a35526b9c3250151126e27183f188620fc42428d5088631ba4269918487e307ac1f8809500c6000c02686e90dd6126c3a9809b0e661e743ca843119e22a942d083cd0b76337c6518c25864a1822218c6e9206a018c0f5804d013602543758431197e1ccc3ce87950e5e1e9c3c481eb012a018c6b9443180c607ac02684310026429a24dc6e9065619a481a86050936458c0f5809500c6000c026831f01361cbc3d38789090a358c24a84b1184a0314054449b8936458e2428cf4a1bb1bac1708af186c602a224dc01303d6018c026831f0f050fc604a8063009a1ba405384cf15e2353c0f6903509ca351c3a9857f01361cb439787a50f4e1c8c3c4849b000e43741f88cfea1bb1bac0c782e118320b9c25880728937126c24a8cff0962063c60c4d738dd21bbc6b985a109de12545879153031e132a6b9cd5f1a1612540c784b118412bc6026809509ca133c03181eb0ea6026c399879d0f2a2bc424181eb099e057c2d18c770a8235ca578c1eb099e19562d18cf0849f010c0434095849e2bc400186eb0caa437404a4655a2c646f432a91bd000646ea8ded1630c9a093c37491bd206a2db28b1c24f012a15fc39bc3370e6d025612780951a91441e29c85d4812b458c1279107217615fc26a91c5212e345418b8094a38b000c88386eb064e101c1279163220e42ec2bf84d507da0252883c003049e441c2bf84d5237a46ec1a151bd8ea602528ddc6eb234f0ca42034095812a093c031804d1a9b152429c8c6b1a9a03540f4814d2179441e04a9163233e441c8aec6ed0dde0cdc8ae5107812a093c883519f80061c2a684c6ed0dde34228c6c6eb03c2101c656518b8dd212aa8b1c4e30129093e04a8003049e02ac05b80ad0172346c54383cd09c6359c8a19162a3070ea48b2c6331451458e2cc86eb1ab6437c67583a90e1628a43198d709acf0c9c0544a87983e063c682484d9a22063c61347938dda1bbc26a8d0920fd093e3749035049d0b5637484ab086e129c37783270f2602a2127c24f03d6025416a84cf109a152429c8c6d1aba053454390bb1aca13546ad4a8798da0c6c8528ce8909b025412782d5099e0f3426c84d10922213485d8d70909b1bac3748003099e16cc426870b217e33dc1d48a28909b0fa42cc86ed0dd614e44d18a87085a08dc42690df029a359a8a8c40b150d0b56127831b03d60254031804d01361cc43d1874105aa0fcc2a48c6d01aa14e4098814d1ab90b56127831b00c607ac026809b0e621e8c3a0809509c644fc8a8825105aa057c2a48c6ca2a30cd48849164a27f013485f853901aa04c40a68d76a2130c9c3e742d58dd2025400184e30b6616d4127831b00c607ac026809b0e621e8c3a0872f0f4e1dbc39687a50f1a0f342cc8251049a0b54246815f217e0154330866b2022437e89f8c7080ab013402a50bf8a9231f20afc1eb00c6057a048c04d012141d6020808c9a130cd48ae4cef89ce35c2127d143217e093c26a84d91ab5093e85f832303d60254031804d01361cc43d18741049e463c2a48c6301aa14e4098814d1a11093e85f832300c607ac026809b0e621e8c3a080951aaa437c128824f0a92057c636424f812a07ac1918063009a026c39887a30e8209442c1824e84a301342a48c6101aa14e4098814d19dd093e191804d01361cc43d187410e5a1e943bc83e90dd6152429c8d1f20ea0b8c1738345068e268c3278783049e094283ac7310f461d9c0268021048e0a5c30290749a3f01348d98d1f18ca053409a50f5828204fa86fc09500060c94305c6e90dda138c30585b29aab0c8c03181eb19be15246aa50bf812a42ac6b28c291a22463c67b83e90ea607ac031854902be31f2855c4e7215642ee19a87cea157000c27381eb0e1642842a48539129e337c6848c6321530534852c3a91301428618a831f19c1421627381eb00c615244a78cdf1aab057c631494f8dda1bbc198915c8e171ba427385b30dda0cac305c5390baa182606580a882bf03541d483a6812b450c0af8095017235a20c7c325234d02560af8d5f031e353c04a815f0686000c3758329129e100a0c7c09502be35f40c7918f07e6342a0c7c09502be35f426c806303d60134191809b0e5e1e9c3b78cf1031e342c31983cd049a0b520c7c15f19e202546be84d900c607ac02683230136160c0c78d210917122c3378d7a89170c8c04d87310f461d9c375909105ce0b8c1238783052a182c304870a831f1cbc3d387090e5a1e94391815f00c601343758325234e0b841728c2105ce091c01383cb00de122c0c7801495e302d405b80b91a92346c8658cb2957b10dc3c9c0c5099915fe1658d5482bf1ba481a815e8797009c03943ab8c0e358a128c09b0e621e8c3b38783053609441d5869882bf02542c0857f239e07b4031804d1ab602e40af830f01361ccc3ce8785079634043c9916f1a8d1e4e2c08d5b1aca1bb437786eb079a) (q (ReplayFast.packedGroup 6 0x347c0dc801d054640d4302918f2102004404880b9099e03f40268d4d00ca026c39a87970f3e3f743198d630cda196a7eec4851b0135de00884e301220fc43a980b9014e000c37486eb1a3e428c0dc801d019e036c1729035075b133c00880fd009a0eb4032809b0e621e8c3a08d550c6633a46368431189535560268c7d18b210c467b43ad899e029c0268053075a337c63180670752026c87d914a9a3f02e426780a7002203f402686e90dd6327c81a916719260be40c782e100ce320c60082e7013600ac258912f00e532fe0f78c7d18da31de3198c6288630ea48a443f18022000c37486eb065610c419584e50cca0fc400183570f351c2e18f8cde87e30cac00880030dd21bac1f88431991e13b40dc80db09ca10c21f8c32b0022000c37486eb09ca0fc464a865589da06e406d84318caa02a21f8c6e916e2139481a832b0cca0fc418d80650022000c026870b0152024421880cb01361cb43d2878d18ee12146b14c778cd62dc400880fd091a40442428d7b0b7632ea5b8c011000602d405680b91966307c86c8c94950f00a439bc14500ad195606280cb03b9025600880030dd21bac647809519fd0fc6195800309ca199486e8d4d1a090eb600880030dd21bac6498d01012b448c0dc409183de07cc63b90a31931004600880b70172346c0488011016a0fc2048c095002202dc05680b90dd21bac68d8d49197e2a1a008c09100220d0c39b801180222dc2128c40b1509004632a8251099e004404880950dd21bac6a48d09079a33ac81a8d5b09ae0eb486f479b86921e6a32ac65516e1334e37491ea98d7102c3cd4b7184a200443748d7109b22a8681a8d5a8f134444693465584a202441fa8cff22a6135c8558d0a87eb133c4a74251812209441a1873704a300446a483f504a116863378b7884a309448c780111a09094600882511a920fd604a8cda84a300446a480110f12018c02685a10ea6026c399879d0f2a1cc43d18741012a0fd4128865487eb00443c48063009a16843a983f50122025437486ed0dde34143438d711542436c16a4aa181361cb43d287790dd61e0c123834905c60b9c1a247cf85c60b9c84845a180221e24031804d012216848fa809b0e5a1e943bc84e507ea02546758d49049a015466986608f1307ac6a445a187ea00443758ceb1a0a352418f833105c207ac17385a0892f186c5b743f58122346c008c0910dda1bbc00884cf09aa134483f879322ba1a2c26a84d120fe10c426780950dd21bac332833122a640d42a48d4719d231b41f6c3cd075b0ea45104011812200441a180910dda1bbc0088687012a125c3f3801107da463c1fa8063009a025404886ed0dde1a1c24b87cf03d6026c39787a70f121dbc3a4818d0dd21bac1d643ed8022125c04886ed0dde1a1c04a8b710022125c04886ed0dde1a1c04a86e907da00443a98cf7090635dc2a0815f18f91f3e374857f19fe19c481a87ce8b43018c02680950692424a1d6d07f1a2246ac1d68aa109e2125224bc0910dda1bbc0088687012a018c02686e91a2a349c24b81eb0646463c04d8ce10e621e8c3a08d1f1a4231ac2d04d1f8a9214e468f45a183d6018c026832301361cd43cb879f0e661e743ca80950b4213d432d4c6b96ea193c5bc401180061bac8b58091002213946844011802230960f581e9082e1c362a48c6a802330942728091012a018c02686e90022339c81a894f0626351c67f809b049a1cbc02a87a70cd219843a48789013e19ac84882e705d60ba460c8ccd0082022404284ad03761264164819a8023024437686ef0d16018c0268c25062a026c39787a70f121d2427280950dd21bac3308d55079a06745508011001e13c402a84950e1935562728665066235362428d0e99a719ac1a4834a984b024403186ed0dde34540f584e5129e42ec67d8ce12142093402a868b0cc12dc62bf87e78ce20b523e7cd470c662dc224bc6e90dd6467455243ed8ce22de216ac6e916f102460018091231e0c9c1f684cf0fce1f3c24b857f09b20b5224bd1cf092d0b5616a8d5a8fcf133c26a84d1217641fa32bc4e51ae10fb6048832700061bac20383ed0122463c04a86098dd21bac6a48cbf1a090fb6048832700061f9c1f681eb0c1246321f6c3ed0122000c19390b287db1f9c048832700060fb485d86570c16353a32bc327231e125e04a80030c161ba43758d0b1afa40d41e686571abd0fb6031804d0fce024419383ed0136463c04a86e919a6309424b4cd38fce44240484c258fce024419380030c121ccc3ce87950122463c04a86e90dd62a942d083cd0b7632923f3c091064e000c37584070fce138c20b47e78122463c27280950dd21f9c24bccff0afe40d424b47e78122463c27283f500c6013404d87330f3a1e5404a86e90dd6168c65f84e31a15105e0f581ed1a9d024600186eb234e02421f8c00306521bac2018417219632aa0b6c7e7013502460b68d4902da025400186e901220fc438590350a923f746b8909d075229721f8c6e9206a43fc6b4409183d6018c001804d01221c2c3a9809b0e621e8c3a08251012205b4001870b0ea616640af90de812307ac031804d02da0fc4048875301361ccc3ce87951ad207ac04a85a2920706fc481409180060cac33290dd19d6341418f824d01210fc60f5816d012a018c02686e90dd6029c27287530136) (ReplayFast.packedGroup 6 0xb9c0dd8085184d18d631a8be291ff0fcc67b47cf80061bac5eb8bc723062fea3c9c3ed216a10c41d6800317b233fc66f8c6300a203541d481370e861e743b482b30e17330c12482948c131ba48e48a5c87db000c19587cf065610c430484e50c160cac39083ec8c6b0adc69543ed80061ba43758bd7178e2f8c7ff83ec8c130cac001879317b110c631a870b216a260430480c9129e18d438590b50c1215244c080c90dd2256c6a38cad23a215fc31980a9224e10c447f81bf1831256e2a490b5079a2af41f9895b19a52af61e6854901921ba43758cbd02c202a4893843111b206fc613494f929e0324552c35301512a7e1aa80a88c13028438586350dda260430484e30a8217348a04a878dd60f342068d428c1318d438585490c12351c6af83cd12b5182637685d30c12353c1f98d7c8c131ba42c0860919b632b42bf85bb0c662d7a4c0c0030dd21bac5f18be917f60f343198a9f0a923ffa385c32b0e16032c39e494fa24e406a385c32b00061c2c3e7cbcb0f27032439ec4e501511c2e1958635075a43cc27286690a9218143858cf11abe32dc6b48051049a134439bc0bd0f051c2e2a4832b00061c2c3908ffe8e171bb42a485d30656000c38583cd17c61c8606480a88e170cac00186e90dd62a74054854101922fbc2db8bec8caf160466d465580062f3c05e8bec8c6b000c5ec82b719f910c60649127069a44a21d6c3ad06360c6467343ad8e1633fa0c9cbcb056e323204ac0030f363ffc15b8d2f00ab160469d402d99e200462c0879a800b45dc3314003800a45bc3758003080e0016374800523b600440028747191e1ba437580030372036c6238145012a064c8ba80fd00ce00b4673918f19fe04b4319857f00aa42340f88d4f0693139c6844055899e42ea016c067002200143a38c8f0dd21bac00181b901b6311c0a284ed037602540c9917521ca1c6c3d38725005a078c6568d4921b230642588070805b025400280110e8e323c37486eb000606e406d8c47028a064c87287190f4a1cf4067804d026100168a1801101fa0154002918f0cae428c65f8055000a463c32b86e90dd6000c0dc80db012a064c8519081009a00b46368c4b1a0200a40a280652186026c26787931ab500b602a8005231e195c37486eb000606e406d80950326428c840804d00ce00b41a4809a805b004407e918f0746013439687a50e3200b43198a87187500b639687a50e3201345438c58800b015404a801100061ba437686ef0dd61d4c01690a309da06e406d800503de07940488c6518fa31b462e84e30b66436429c822f0d0e31c42658bfd18ea19c4258919510d9001604a80550ea600b437486eb000606e406d819321460eb402a8753012a00b431a800506931364614400586f2019c37486eb000606e406d80cf0326428c026809b0e5a1cc43d287a30e321d046aa8431000a479c6308737186d0016033804d01361cc43d187670e5a1e943bc872305ce004407e83472126193c1a48783053612340028249075201cc62f82ff17f910c60268c65187e10c467046358dd21bac00181b901b6033c8518d4d1aed00b60088c9f0cae32246498c8500ce1364016857d83de02441d5c54918b500b605b801101fa0134375809b0e5a1cc43d287a30e321de43b3802d18b60ea40b682950c9e091c3e7402d816e0044375802d003a0b8c17383470ce23252016c011009a0eac66b8057190600940168255004610d464843ab800643d21d1cc7718f904ce68b8cfb0c66349a02ac09509ca3424272809500220e8c851805503de07cc048853918ea120c86f4055812a13941d190a30006064c37486eb0372036c8c08331019e4284026805519be318461b8ce900ca0514098873d0e861e943ce87190e6604cc04d405589ca1ba4001809507461bac0dc801f08e613943748003012a0e8c85181930dd606e406d91810662033c850804d0c0a0eac8898065049a1dac02a87970e421d140998c6d07e30ea409b413389a204ca1d5cc3b0756318a1d1d0a1002232246498c85016e0e8c2a4853918b6325c0f790a8874700444a78c87049a03f431a8067191202dc02686e90dd6024464c91710f06026c02a87310cc21e8c33587672122426416486c707462a942be8698875b33a46368c4b07570ea40a289808327000c05a80b7222e064a096d1f5025a33ea099cb7119d631c4627814521c9025600880fd0dd20fc4099857f012a18cc8ed4095826602541928cfe82670fc400186e90dde0eb4099918f064e195432b84a709562af46b341338dd240d41f88753075a004407e8003009a1ba43758d1f214606e432a80cf01b60c946bb8fdd0c6633a46368c4b049a0ea40a281330e861e743b483ab05393f768518d0118c607bc6a64d77809a31f46888cf703de0ea48588d549a9b1ba437580030372036c06790a3002203f4026806709b218cc66f8c3b18c605141d4812f0e861e74399809b016a02b465290d9181d347e00186eb0cae0c941708aa186b602a232ac6e90dd6195232bc01121690eb600880fd0dd2347c1d6918f0cae34143198aa0875b004468f8d4d0122029c1f880030dd21bac3a98c95214606e400e80cf01b60b9481a8b7107593536053801101fa000c37486eb19de137c64a8d5b037218cc00e82e51a09347e05383f10022000c37486eb09c602446bb918f2102))))) (q (q (q (ReplayFast.packedGroup 6 0x33ec68280bf0e911dc6374859921421bbc375830909961dc41e687931a36307c175895712a612344a8479389a21e4c60980bf0f9b057c89e8bfc8f2713441e680c70dd602cc258815f12a20bac1768c65198e058c3b9c03b00bd1dc68508cfb181e3414058874989a242122bec051214207ac2be8771079a093438e8d6909a21d2238ec57d006e031c38e4749818e018c69080bf01361cbc3d387490ede0b3c173912921d606ec62980d3032d1dc601b80c71a161c762c0873702f6017a2bec6e90dde1bac18484cb0afa0f343b8871d1a3635a4175858112a51dc637783090dd21bac6098c210b02254c60482b50e6f1bb4214879a8e3b1ba437584b112a22a3c17585811a4115f63748c0f1a1634142c0857c8c1701ac04a90a10dd21bb42168161018200dc0ca860989ce10362d985d5033715b402f4195818201440f5806304120f3412686090e5e1e9c3a4876f059e0b9c894840d0376066c0cb80d5032918262188d1b196635a405d91b88863134404d80bf017a329a206c0c116d5082637685d30dd233ec6528d0b1a0a102c2c085bb15b10586376806b085a1ba437784cb03b20584273816d8b66175429e820882c31bbc18486e90dda1bac2e98161079a256c2c088d9151e2a74542895300da084460241618dda174c67d8c0f194a342c68284b1081616ec5624095a14207ac031800317ae2fb45ec8bdd00a202fc26883cd049a026c39787330f4e1e743a4876f0f0a0b3c17382eb05d22efc5e98041012a43ac0618bc3010a034c0dd8196812b0f340f580030dd21bb45e7871d0816139c2d989c30baa0ea429e8bc680d71bac03580a303be02546478c93190a019c028831f02c242d464f82f9031e0b8426c8c8318020b9c018816d07da02cc64a416d896232520b0cc85063e0144649806703be029405186eb0cd2325430284d102da063c1728c01048e05820b6cc93192a134405180a50cd2181464280031796077c04e8431016602f46008c81006e10340b64431863e01448864095812a10c2206c21f00bd05b605280a30ee219920b0c0b30f05025604a800317d20adc69740958dd601ac051816105ca00843528095014a1aac30d847282c301ac3048161012a1d4c375816d079a103435586a50c361bb437786810dd633dc63e8d810752289c3118a2a82db344466f816d0c0e343a304c161012a1824162818f0d561a9430d884c8c1318241e687cd0ee5182666f8c63075218220b0c09500d6027405186eb03ee081430591270e6e006401b82e502c11cde04e813b00bd058639b83cd19b61bac2c08161196e308431981bf11b51dce37486eb1452288431981608e6f303c65289031a15182e0018fff17e62f3c66d8bd9031e07644818bbe812b01ac0ef80a5014619a43328605012a33a46b1860b18da1cdc3758c2b1a011cde1d480d5063e014412687ce8c17356c24085411ab9025603580a5014619943758c2b0e6e01ac05180a50cd21814332806303be0eb404a81fb041205b41e6860b18c233ac651804f01aa134405e809b0e5e1e9c3a4819703761dc61ae91be8c1707ec001860b0752253c5e3460b849a014405180a50cd218140ef809d0d3a1ba435586ef0dd6182c5148a21053a131c248876b0ece10d402187970f461cd43b8809b059e195417391bf00be0acc82985fd08cd05b60fd806303be34146528cdf18c6134405e8051075205b2104c6ef0dd6132c0ec8209079a182c3b983a919d6328c46b8c0a8ee71bac62e8c7111ae2ff2104cd05194a337c6078c63096206fc1d488c4812b1a9439b806b00061ab410480950ee61e6c7ff8037201a15323b9c0a5014619941108361237d02563778793099628ec1e6860b0ee60ea404a4a3b8dd2341466f8c0f239212c41d48a3a8e6f01ac05280a30cca1bac615806b040a07dc03183ad16be0f3438e8b7119e2093439b4b7183ee1bb42c0879b056e10aa39bc051040a07dc05180a50cd218140ef9189196e1cdc6b44b5f8dda174c3748d05194a47246858a1f8b762d8a4adc6eb184232dc6b488d7837e12c446b471d8dda174c00186e90dd63ffc5f98bed179e16ec54e460b8dd21bac5148a21091a287a218c0030c69100637486eb144e29640c888cc83270f348b240958e3a1e6a035c06b0006064a035c95b00d60c9437686ef012a15fc30591d11a921a046a8866d05a90256031895b0dd601ac19282e105ce063c17c82c50dda1bbc0f5860b086202542008681109a358c6748d651ab62af633689818c0e2ec2426c6ed0dde1a042658793109a26043b983a905aa33ac3368cf49303260453e864f1501213667b83a90dd235c44268161096228ea218c00308622fa204ac06b0dd60c94172860b003a1bb415b813f02c610ac04a443180062fec26c8bd700a210c24c0c6e914b229cc2468a3e92b701ac272832521ba199247fc0b3074d1e4e37784cb0dd206546388bfd0afb12c4587443180062f5c5f68bd3177e0c7c01884b101660fb68d2807280d701ac612857d191d01ae879800308620fb485a87930c6a1bac1e6806b19d231b41d48a2e8f9f42e414e406b875a0f343e780c900d623fc1d4894f856e31a23e6ccdb0ee716040ca83a919e101ae1e686e90dd61f345108a2909220e8c319849301aa33dc126815f026e1d0c3a0879d0f461c3c3b9874b002a0b3c0cb802500d6) (q (ReplayFast.packedGroup 6 0x4cc1f883f319f90fc637686ef0d0e07ec1e783a503250f3e6a1800317f60e96063817b043708ec890805e82c31bb43778687214207ac03186ab0d4a1024214816109b2065410d861b1ada0e948a28ceb06961e043cb8735081a21321d2c6ab0d3a0ad437785fd077e2eec5d28bb11502187c1d482518a9231ea10dc00317ae43c45f68051013619c484741958dda1bbc34386ab0d4a338468d861b157a34920c9c0030dd62f645f683cd0c662ad20b0c4090dd207ec0018bfb1a4e33dc6b880c7056a134405f8cdd0326094461382e705d244a46888235079e16ca008c09500d600446b28d1719d21aac35286ed0dde0e92008c195012a01ac0088161043633c435586a50dda1bbc341861b07e1086e35586a50dda1bbc10d4011802235f20cac09500d61aac35286ed0dde06546748d171aca0e96341861b074a358a0cac6ed00d610a401680950d561a94377819507ee33c410dc6830c36086a1fbc19502c21aac35286ed0dde1a0c30d821b07e335ec1d2c66f13010b3e17780b12125086e374858105aa2dd4104c64f16dd06560b08409214207ac031800317f635f40bd82b5239e064c61380370006182c5fd419399ba02c4177825082c334842c08d2719c21ba435586a52232125a04cc2e912a500b604a806b21421bb42168161005a33a468b8caf00a2102c05d82091abe081463683a9146d00b60b080a30dda01ac21680950dd600b42cc82050f360264170816d032a328c62e83a9146e268c2468192832b0b9c3cd8583214207ac0318195081602ec877849104a218bc10d8c61074a28da128ccf70437014484941958f36160c3758ce1236628dc4d18585032728bc3cd819111aa020c52340998dda10b485086eb026602646518ca5197a31741d4819281331e6c0f58063081602ec87784910746013c04d87330f3a1e1404c863302be337a04cc1eb19ee34441d489c2805b1bb4035842d013200b412841618dda01ac2168095214207ac03180030dd205845f48ce91a2e35946578051081602ec30482091abe065410d85b307ee1d5c3ce87330efe026c32891d88437133c2454195995e306c0ec81948413000c5f48caf03d6018c37486eb239e026c56e8a8b0e5a06443d288ef0ea244840ec821701820fd20b0c6ed00d610b404a80030d561a940b082cf005a086c1048ca3179e32f401b80c11956152462e805f075205d40eb861b1976181c2004209a142102c1f88208881b013c2a48c60841333dc37686ef0d0e082467543f18176102c0f580630dd201441f884d901361cb43d28751081a122c1fb85b28917014437580a705c20b9c849440d81761364001815f0a922f1a1f8c0510176102c0f5806300061ba45fd83cf0b660fdc3aa87a30e8242fc06a83f087ef16d40608037043a0fd60a0805e879f014437580a719de0b84173908a8437166485086e903b205b405385b30b6a086c6518cbd07ee3014058815f0a92317210dc1eb00c6102c05d83cf181606fc3d6821a879f07ac0318051043606fc61384d90f99086e374821a805b1bb4035842d012a0fd41e7802c87eb1bb437486ef197a32dc2c086830b4232ea1e7c6ed085a1ba420583cf15ba02ec376842d0022160c26c805103d6018c24543cf9afa160463542cf8dda10b485080030dd22f746708ca70f12004469082cf006e0304271840c8673014414b42cf982602bc0af854918c905b637786eb21a20b820b0c6ed00d610b404a8339026602640b0816d0182138c05442098ce22bfa0b6c6ed01321ba4271816c832b06fc477416180061bac5fd8bd9179e18cc1e69150813301ac376842d041202640b090a1032a195c678413382664674803409580d61bbc375809506620b841728255061a0b3c061873d0dde01ac04a83310dda457a167c0950dd60cc417082e700d642840f58063059e33a468b8caf00a2102c05d83f521250b3e376806b0dde0254198915f0dde0cc437582e105ca095418682e7214207ac031800307ea0b3c27380a901820f3c5ee42cfa14207ac03182cf079e030439e47498d16198a1e7c00317ae2f3c38380510816424a167c6e90dda329c69085810ba6287c68d4095812a029405186650dda01ac1e742098dda01ac2168208812b01ac85081eb00c602546748d0100a209341e68609059e000c5f480370c161c760bd8d2e8c17031c02f44e9817e134c04d42cf9a02345c37786eb0612306c17580b1059e1dbc3d3872f0136356c26584e912a1182668083cd1a2e1bb4375842d195e102c545421b843623a4471875709222bda2bec733013509460088d2081331bbc375830903b209441e6857d0c12160465b80991841182637486eb150a254c20582eb180915f637486eb194e304c69081bf0b022362128c6e919f6303c6528d0b037e102c2c088e282c3000c37486eb17b22f745e78fff079a094204ac06b0dd21bbc04a857d19be0f340b0860909ce16cc30587cf060e0ad4672460b99c2337c67586ef0dd60c242658c0b09620bac4a846098e3a33c20b0c57d19be0f340358ce1012a1ba437686eb085a058465180c1006e102c54285810c1233c22bec06b012a42840f580630dd21bbc028860b0afa139c2d987710e920f3412687cf05ce0c1c3c982cf056a1dd43cb87351a662136268909a8f9f00dc0639129045e017a3c9c6ef060e0ad46894749a142) (ReplayFast.packedGroup 6 0xb1c05d840b0136424c39682e70f4a0de489487510376085a035c06b02da0e8c2058c0921250e8e6098cc719f60bb401883ec867f428c09990a103ca1ba437581b9019e036c19f8ca3194230bc1d48249006a0a541a5c01522721daa19fc6e90dd606e406d84ed037607bc85090a302660b1c05d840b0136424c39682e70f4a0de43a88217842e050c61982e918750b1e0998ce1187e331c8d98249211202620f2d0a318ba319462f81e50176102c84982e705d20de4631419580ce063407e90a300061bb45f18bdd178e0b3c18a804f03de10b43838bcf058e102c1bc82e7032a424a167c06703ea13b40e681bb21b2428c0018bdd178e44d45df8bc3062a013c0f7802f059e01bc39287a70e5e21345f642cf80060b9c175837917b100b68c787d7005a0e8a163c0672146000c5ee8707178e2f3c02781ef08160b3c5e180d102860b1c1008bf309ae42f2163c00321462f1c02782c709d90b3e0018bd917ba1bbc8b98bbf06120bac4b2421b80ce10c404d8d1b017632ca04cc0d1028604ba002c003000a0aac1568be0812300d400a40058022000c37486eb000a07d40dc801d04360eb431a86e90dd607d40dc801d0436032c86c818d01fa428c04c8161067e024437784cb059d0cfe851818d01fa07d486c86e90dd606e404c84ed031e005c065822d00bd026621082b70131086e375919081231ba437581b9019e063407e90a30dde0cac05484cb099e139c04881931a0231b46ad8c1b00ca23fa0c9c1930f3505860b08c68831f000c5f040998f36000c3778bd717d22f1c1d4848d0996291a002c0030c6a00440c690a301fa1bb404c82b7085600140c786ef0996086a002c01101320adc00282b30ea6032419f81411a5e428c099818d01fa0e8c0f7816119ca04d43a1879d0ed2426438543498d4a0b4c85186ad01b641dc100805f02ee153219fc2d300bd0be606d802285a700e416942cf859e34ba169c6e90dd643da167c79b0746123452383a919be18cc67b400580220264064832b056e00141ae83790dda10ac00883ad1a5e1e6c8518133031a03f437780670922123467e8c6903de058452384cb22e600dc67290990ed61e5c1fa87350e8a026c09780d1185e02f4627421b8f3634bc2468c6902c2291a0c9c48d148d05861d48ce48267013c0288c608133063407e90a300061ba45eb8be9179e2f1c028831f00ce07941d4809917f613643198bd906f20be40c782e717a62efc057803107da123452e409980ce014400186eb06562fb432a84d101361cc43d1876701320a74123824d05ca2f6204cc32b05a50046001801101322f2c1578c8c8133004400181330022463c37781610436026415782a9060e34bc0c98349150d064e1e686e90dd6344c69d858112a60ba4665409984360f340b08011231e000c0c982cf01320a9c5f0409980062f7437486ef0dd62f4c1838098859f000c1a48ffe8327000c5ee8be90dda1bbc5fd86870325086e008918f00062f641578cfc82c30044156800305562f82099cbe3055e34aa035c0bb015e304a016c4e52175004637686ef00d600446498c89026600b464a8161193e1a1c3388c9f190a1aac352861b130232720b0cc85191e42840b081fb00062f2c1d28c8c82c31ba40fd84e70b66322464a80bf09a2000c5e580c700a2019c64786ed081210a411a82b5190605840f783aa82c3000c5e59093059e0b9c8948c00805b04cc0088c8500a2324c033806b191e42840488c99005a327c64980671912000c5e580fd0dda1bbc3438c950fce02fc2748671091a1cb459887a509961e3401b900d202216dc64b402d993245c46478091190a01448508c8900062f2c37686ef192a02fc0168c8d02f60ad4641868b04921e0c0b086050146198a016cc8f012232240288c9909d21cb43d28779017e1024016834a82670044649806b191e428464486ed085a32046478c8501fa04cc0cac49118d504ce0338133005a3252099c0bb03ca014487c402d8ce63272008c06b00c600446a38ce71a2a00b42bf8b6d0266352405f81951a56000c5f182b5199a0924189805122b61e0a099c133005b339c68a800317c600b46a4821b199a0ad4695421b89ce018c0af819583d21c320afc249017e13441898051109a1e0c39686050f4a198433487790cd60cc48bd8346805b339c03184171a9e135c6958d1500062f8c15a8ccd04920c4c02886ed0dde352405f87830c0a00b41988748805b345405f8ccd19fe0ba401690908267353c2c0857f1a2a1bb437786831aa219bc16a4095866219a2016c6731aa10046031806b000607ac8508095005a00440fd813317d233a468b8d651ab6014426a80bf0ce2026c39687a50ef2057c38e8161818e086a0afd14f1a2d04ce04a806b0dda1bbc374802d00221a1c0fd90a103d6018c0b083cf032a04cc39b815f13463394699848d00a202fc338884d0e5a1e943c690110b6a094627185b282bf2bfc3388d32826701ac04a802d002207ec0b0800302660e945eb413380d6428404a802d00221bb4377868702c207ec1e784d9026606541f8869d0d5e1a941f980c702f60ad411d82431ada171c36f815f03a60e7c1e2415f80a207ac03186ef0dd60c3417189ab048e0cfc3c1815f0c0e09421f9c00317da19c42a48bc707522a021f8cd6d15fd04ce0358095005a00440fd8161079e))) (q (ReplayFast.packedGroup 6 0x1e624c0c69707ad256e3808367085d255e197840292a7146c34786d492a3084c2e2494f8d1a17c2481c11b075919462f2865091ff140c20048e98352238e284843091b70d4457848d98aca173246bc233044602a2462c573019608ea426c54f0da91f9e08e839e85e70d0417947d781f207223e7c28507311f360bc81d68f5b1af437b47a784aa0b7a3d1c06700c21e8a3d2c06700ca1e723d1c4f309711e8603180610f3f08440e3479d8bb618f23cdc11d09151e6627d858887930cbc1ee83c88f2f129c87084aa8e47438c3914795806e021a3c9c5af0f231424200478b83fa03840d847898b163f9a3c3c0a1013e19923c2c0e506f606c232ac6b704b21952097c1ef075204ba3c1c5090b4a10023c0c13f0a7a062a3bfc0db03ea07340d842d185d2092c168477983f2090a3bac08303b1184e30686130d6d1dc6220843f0d6d1dbe032831b21991dae37384628ecf109437b47638a020f3a0adc1d302b51d8635383aa8ebf080c054475d840a04fa3abc32b06da190433f86f682b7056c11d47538bb217d23a4c0ad004e015a3a3c3cd03d6065a3a2c3fd01511cd610387348e87048c09580dd07311d0602484628e6f1b9c2334735866e405a399d10104311cc625a80708a574094295472f86e60f42396c43508c51cae01084648e4b0c4c303866f205e0ce22c9c59321911c7619b86668e270964148470f89ca3fda386c6bf0d720f12385c1e901aa04c2168c311224a0b42384c43508cd168602b871921c61682383d0fd02611b9e21d84390d6d1b9619b84048dc7015c38c90e302611b8637c90088dbf0c4c356c0b100620bbc317465789e212da32ac2910ca3178c01146358ed2409409b416586220592317c06122090fb603083ec8c1301443c146038072017a300d0210a9917fe18a91d88bfb1ae480e45fb8dd640e22d0c1e323310f2e03083ca8007000c7ff4057809a015a0cbc063032d0a56028829480e7018403942d180ca0b420ccc06303310676031819c80df0184037429d80a20a7214dc051053504de02781368263013c0984135809e04d2097c04f025d125603384948933019c24c407180c201c22cbc4f3096d16563d1875e8b271e9487345918f0e1e822c7c7870f31160e3c387908aff1e5c3cf45338f2e1d82298c79d0f2914be3ce875683c31e9c0f0452d8f4e1d7200ac713002914ae387801483c31c2400a412d83c204b2276c6cb20d913a635c86e6892f1ae480944938d724052247c6bb0bf90e7635f839c873f1afc1cf43e38dd60f8a245c6bd0a5910c63748590882f1ba42c9440d8dd21652200c6e90b1d0fde35d85fa87eb1aec30143f38d7617fa1f8c6bb0c010f9635e853287c31af429743cf8d7a14aa1d6c6bd0a610e6e35f839a87431afc1d043998d7e0e621d5c6b90dc10e9635c86e487471ae437143798dd60f921a5c6eb07c10d26374859680231224008433f800643b216ac6c920bd0b4e35f9022859f00f480642cb80062fba163c00317d90a5e0018be88437000c5f3421780062f72104c003178d07960018bca832b000c5f1419380062fda0b2d02b05a10586363869882bf07dc0b2813e826707dc0ad8710825b018c06981bd032d03f638286f6813719241834099862a02ec205834481231924263406b83f6171c11e40558b6614242ca4011800a46c4374801116ea004402a80fc802300148628c8d000a0ca43758407014a0ffc37486ab0d4a01541b386650021015600283290dd6101c10390c500a900b63c3878a8023186c165820905a900160488d2f000a02446954005805a00440fa84ed039a4364033818d2146024407e86ed000a10a4167879b09221234035918f025a31a402781ef01320aa46048ccb1886305c01a80b107d9026600280911a2501ae008818d2146024407e86ed000a10a401681f521b21bbc0b084cb032500b60488d2b00220014048818f00ce063407e86ed08521e6c248806b231e0aa4096802d025a344c65581ef009e02ec20590e9212500b603390a318ba31940f2840b005901ae008818d2146024407e86ed000a10a43cd8491031e019c375813302c24284035815f014602740ef81951a26085c65590cf0dd602ec20590930136287439882c90f4630ec3a08098842f0d240084195a146317463280bb2385057e851818d01fa42840b081330f36124416986e90dd613b40dc80cf01b60774060805f028231a40f7812f21f6086a048c0050022428c001809117d2351c68b8c6d055e0ad4850804f19d2333c1d48249052a1dac3cb872b02be07d486c84ed183606ec0b6c06101620bbc018806e82bf0044002809100062fa41578ce9056a333c1248d472142428c636804f07520a543b187a50ef2345c0c680fd0dda1bac2168caf0176102c50e834505920b9c1bc8d0081231ba43758195055e0ad404881f5018e05ec0dc801700bd0246851813300ce0634035874719ce32b468a8d51199a078c18980bb0492024483b80a3014a08046a791b50f06181430386690afd0246124831300ce063407e80cf01b6311c01a80910f060a5c247834a8123019c303857f09ca057c6a4406b8dda10b48518133032a019c0c680fd21421e6c2488493091a07940f7833f014602740358ca7194632841d4911523aa1dac3cb87350e26026c05891ef01a20242035c1ef2142428c099806b22e6) (q (ReplayFast.packedGroup 6 0x12b40448019006e010416f83250579423e3df87c3095a137c846c43d0949422e3e19089095a1eee3dd864b00ce018403282f5097618f413384470bae0fca844c6470c861fde3d287f68f731ffc32187b8978f2f1c3df47b588a21ed25e3d08b0f851f5613687d48fbb08d42e947c5835240723e1c7c30c8a1f7a3e1c7fb178e1f1432487c28f8b1e943dc47c38f4a1f723dfc7bf00ce01843e190890f89422e0338061211313c425c47c18c4e1b5a3dfc7bf0c8a1f023e1c63f0f831f0c3d287c0a10f1b2467f508581b2005c00f8a3708cd42061bd83e2a0ff081c2d9506d808a04a27c8cf911f3e18cc7a2503f88a230ea81ccfe1118540be07c8557107940ae408855710352e6631486230c5a2e62610c44d1651009e0138c208b17039c2c54135a10e04d2811c249063e0a523cac0c10f29408601c80d902ba048a80ec5030861406e100812a89ab02cc26a83eca02f1adc37390158bd2008a219c433095e1252809c3e7080d096e12d903e984302b4610805682b707dc061815a9af7137c6bd4e098dfe3822331c2530545198633080a70cc5404617d91ae8d330dc434c46e381a200a405a86e2a01303ac64e4e1580c2019c70a50078ae608ea299c53304e1400e0f18fff81a204c27eec1f102613e261a084149e970ac42474d8183de3602399c1e3016a1cca790c1c3015e01c2766c3f71d6b1ac41d64e999b2215e2399c1490e66015a728c2ef00e5393631f8cfa8e2f052475446318e2e13da2c7c6310b1e167a722c2c91fb1390e89982169c2f09b41c84319863244ea704c6430ded380e00882968d231a441c64d918a020eb26c7c5e1091d360618f90a49afb1c0468a45a181a2168255ac501156935ee2c685b2957b192455e4d7789f614626b8c641094935b631f83f69ad3191c37b4d658d9633fa6b1c0f50a41357e6db814b1b1d35760a18d8e9ab7356c0a4814f1c85356e72781451d19355631a829c9aa336440a18d889a9f06a40eb4d4d81a21c1a6a4c149029e39126a3c64705162bde57b83989a871ac435a82649a77039406e81d68643092419083389a5f13942394d27814a02840b382429a4b028404f86688b17162c0dc43f986460fe2690c04f03e21db268fc50b088a1ada342c6850de61a2268dc1ef026d279e24f879291eb08342084835906a279c40a80f511e9279e07880f910e920d641a88b901e6279a68bc06d0395345637586f69a271b0c368451d889e147434985f49a23113c687c5db0be1342e347851a9a13113431585f09a0b17cc34686d29a0307e460f45158d2614542fa4cff877e330a67ec1d903ae00fc0444cfb8bc20fda67bc62119eb17642f84b6b891e0fdc0248b6a99e30dfc085839e99df193c2ef863699d71924041830899d315cc5784ce79e3e3ca43198f3299c31b246614cdf84fa0c1266ec27d0741336e7a28e2b05d63d92363c6c70bbe1a62669c2ef1c2d333e37e8ccd8d960eaa665c6c90755331e27985be99871bf41d54cbf8ad6402265ec237085d32ee2288518996f18fc37b4cb386ce1a2a657c44707e532b67278e4b037e37b2655c0f50719329e07c838c994b03ac64b4ca38d8a1b4a650c37101e20e3264fc371071932762b28a368aff196c2bf876c9933176c2f94c978aa6254a64ac48d0c6d30ce2aa8c3299270b242468f4b1d320ea47904c91891a18f2647c3c3201132362f086b698fb0ddc1e8419186ee064263dcc7d18f639440e08e0898fb31f475a4c89856610ba643c6bf0ded06460c883d2990b08bc0ec4c8387d61042640c5531fc90e8e365856f0dfa0e8a63ece4d0386380a63dc1bd037e37ba1e8c2c907a131de13082630d6d31d635b826307cd31c677981bf1d9931b647184aa98d70ed4634c1130741319625784b51c61318e06282fb0111305e0658c1698c312fc37b4c5f819631760fd80a898b73e2423c8f9298b338ac0178e7898a71b0c3694c4f8c52113c2fb4c4b8a16151c22086b6988f15943cdc5010f3530fe2b18fe49877176c2fa4c379fae0af2619c4fb0a3530be25884af1be130ae1a0840e98131b2c60442d18ce218cc1684777804e12c403845918b221dda614c045024d309e30b82a2984b027c1214c098ad630222c2c4fb0b0930868cd806e983f0cbc0544c1981ca06e260bc1f901511c1e02790bc832f07a4383874b032d304e02480229817092c176919698131bec8264347a2060d1a5e9c4dd17a5255e0ff83dd12ad30161ee9040980301b425e430386062ff6062808897f7020c0ee4bf789ce400a2bbc57709d12fce2ec85f297df0ee41cd4bed877e124a5f4c10f07352f9e13e839897c7045c1da839a97c31bf437b412b81b606c2092c12b002e04921ddc6a907760e6a5eec32f08092f6628183ce97af159c5784bd3887a11ca5e7c6e90ded2f2e37c86f6978f01840328bc384da0bd25dfc6950be92dc631f868a88d7019c03084ba88c3118400d846a96db010c2608b6b886e118a5afc37107152bde35983f095e3140c2454ad98a060eb2562c28b073d2af604184cc956b11641d64a9d8aba1b52547c70106ce1a0a545c28507412a1e38185cc950b1bfc37b4a3b8d62123c1fb80490872118a51bc501091528be22c83f09457153c2e64a298e0608d42154a278bc60fda510c447079d287e0d48430943b0dbc1c649c38bca008a4d1c06300ce) (ReplayFast.packedGroup 6 0x26ee28184311c721284365850308621ba435e8c770046036c5eb41ab8a0610c487d849f1c6226ec00e81ab05ca35cc76a49bb8dd21af4281843121f638e40c684a1058a1224011826304aa31dc51786c122021bfc37c89bb20221e747a98a9d22fa42724ddc489138a26ea880c6bd179d26ee50989ff137643fe2ae8fe4a1f7127c2508c27835e0b64613802300f643e622d84cc86b70d6c81a50f7803a007c17280a70955431605180a5218943d60ff8402a1e7007c00d8126a1e3158c36a50ef86e20e3a876c6b90df61bda874c50b0045439e162879ca1cb1bfc2e650e19fca29c286fcfe514f943761ae830ca1b708d438185d2a1b3087c05450cf8456049a222c4450955433607c8738811f023c31e50bd888a42f271dc3251c7543261318255091d431617280210955430e0fe80e1036542fe2a7851aa17b10dc1fb50bb9fca26ea85cc4e10cc942de34886d2a16b06347284c81990222ca859c211039542c62ec861d0be13c1e1ac8f068d3313ec34c416186e205827b1cfd705753b767af8edd0b763d8a855c0f901ea2072854c0230706429e28686b6a14b0d7434250a381f203d44074db798a6298a62dcc5b1b6d2f2e35c8bca932b03cc4ca43d78dfe174a1adc35b07ad428612a828d004542763ce8aac86b7128424f808311d20d6c0ed81d90862144484e830d04aa0114011509d864a032c1728d730032087c093435b893e12840d381a301064274186835b1ae5427612a9098a1370d7c186509984fe008a5f0c6b917c1424e051824287af0f5c471508f8c9e2d4a846c25507e1422e3ce8a0aa1130d641864e1589ea2eda702c0490999232e7f288ca98a703e464f43d7858a12240c68e1507ae422c702908918a5422e162901087af122416283d71429385616c81af093e128470a508981f218f434a838c9c2b309c011807b1c2941be808879d22fa2aba808d17d15710f5e31e869507ae27227f6c1f501513d6622e84cc9eaf099c1c84b7d8c4a2df27a9d17d154d204e07a80f910253c8614083f49e13113c61d4f0785020c32508c6c1142241bc5094edb841e215a76ac3310d093af607c85209d6f18a46884e6989ea1712728c211038938ee19886829c73006400b82e5014606c2718c09f013a0b9400e81b09c3b084457e4e19938a285270ac4cd0092383e1ad830c9af332e46bc85bb1ad5382e4fd879d13fd38168be8a9a9bff0b640114d7b8a3632fe34b838c98a745f446f4c2785ae06b40544c17866219924e2c63d0d2a176c1eb89c4978f1b144e04a8b8d961c123fbca1b0f033f944e0476f84221712102c2050f0107ae0f5876e8c5f02c4317416580ca05923e1c61f18a51efe2268cf68f7b00c4728473181661cc23ddc329182d065e06a81968bff02ec2ff443389a210ca3dcc2011af51ece06290108f4b00bc7904789866a309a372c2070dc91a261d98a8a879702b41e5467d80c61ba403390b6836b1ba437581b7003e06d405284ab03fe00122c5c37b069511ae100858a87f31bec65f43a387820e8a190c2010f11024e3fa846b011100065e387bf0f8612b43dc80010f76191c3fb40018002018403387a500ca38643df86430c7e024c05382df04aa383c3fd826d0f79024e00087a501260184000806500ce1e9470c864304b618fc0318e050f7e1bcc04f82df05c209541ee8e0f06d2424a049c06100ce190c0328e190f7e1bcc0498e0f04aa0b7c19883250d11024e030806500ce3864321825b1c2a018c70286f3012619f471d8e390d12181c1928d7306420b840fe81ff0ed20f1c6ff8e3123820ea41fc467d8c7e190c031806100ce38140328e190de619f47f6833107ba02a40fa87b29b5b129c25285030fff10dc1d647ef894e12940108443143e0b8a3d2c7bf0f8612b431dc4dd211914be15b868488d7006400d82df014e1292000c7bf178e18ec3dc87c3095a11ac84487bb00021bcc06185d3018a1ee4844806700ca18fc2978f591eae3b6c2dd87a50fdd14be04f825b05be0b8412a8e1c811f1a4c2c440018f7242243e184ad011200fc01b808b0376023c000809300c6019c03080650ffe3d6475e8dad1cd2073c76d814f00ae1c7c29782190b7612e23ffc4ad0112006412d82df064a12b4044803700820af23f1c1a9082d11ae3df8bc70c761ee43e184ad0fc6028425384a50042006c21b8443086242243fa808d03a20eb43dd87bf0f8612b4046863f052211aa3f1c7b90f8612b4705912d0116022400c801b00821ffc25280a705be11ac3dd47e183521ed621886b507cd11ae3e186f300c6019431f846b0f6a3adc7848f07039e174c76a85bb0fde11443f047b58f6a112c3f147b584da1ed2705d0890f73018403287b88fff006c01f8ad909511fd604f80a105be0084252463b978e1efc03080650c761ee63ff87b90c7e2f0c3fa463b8f7e2f1c845908f1c16019c03280611c321f0c84484ad0c7603141818f57225a00dc7a984791b5918ee03280670de61a24326863a9c17423c3df8bc72116422412d8e0b013e0b7c170825506d2387631f86f300c6019c0308e1d1c0a383c1ee90938f66031c15e4e1d81820af2705c7bf178e4224847908b2126382c031806100ce381410084e31ae5382e030806700c6381410086850fab139c19880a88f67019c0308e311c3a382c216840b0faa1eca849c25b0f86)))) (q (q (ReplayFast.packedGroup 6 0x6b43e284890cb624a4856864d14061bfc34383d7118a1732494c9fb0dfe236232dc5030862063472880eb09160eb42a784471fca26dc30fc62b1a1d16460c6866b09121ffc49689290f3e39444ec80eb215a1e7424583ad1b5a0c742a78447099e187c61d865b0b22302a494c9cb236624a23ffd007094a008400d87ff0ae60be2803c6ff01420f5c80385cc925b24b44eb91b380da12ec0e4909d888e03ac1d649d993b201b449747f78c76190c12c8503086206b489387f7093e1284321909ca35b3944075848b0a9e46b43b751b18ad2225a8d6c4ef166528760758a1ca357327c7f280eb0a9e122a6dbc049008a0eb24bacdb712e942f631f90bca34b1bac8cf508da11a0b7a8d0c64119671c04659519f8c822f2a12cc259206946762288d76a11b17948464bbf977e0e2a8ccc8af2266245a8cac919226622c28c6c04908cd461636a91758d861b1453b51658896457e2a88d76a2b709b47f0514b880a0daa8a4c1c10975450616f834aa27f03e4886513384da3262886cc9f150543be0618084a1cf03cc41f5039945644324a9c64d0d091ed622684ba89f30dc4522425984b2190431d435b86d21a2a12cc4f904b223a447e425983761ed435d8d7d12a618ec3da91270dd60d6c24f81bb0942448437c86bb21de1a2c515917f0cd21334364845d0046142412c435b8f6a1aec6be84f915ae13e41ad848921ce40e2527cfe5149d44861fa848f08ba270a873cb5712f62d0c5ae82110aba2a7434684150c7a0ba47f0503989f227c23dac48906b613e43da4db784da2d7c52747e186ce10a23dac9f116ae25ec5a6826d193218ac8ba8b5c89f30d6c31d87b50fc21aec6be895309f128ae8d0868a89f3448427c491fa35a1a2a27cc35b0c761ed43f084f9121e24942a8891f1b1e099c81c49538dfe173451583d68fc3449c24f81a90fc210c435886b50bf60f8c1f884c108ba07644a98d0089f313e41eb86ff0b9a1ed435d8d7d037628ae45688e30ada06b411d48ad81961a2a27cc7b50d7635f44568a2b01f236dc5808ae70df2154427c820f10c217f62b785fc9b6f28ac07c86eb115a36dc5e58d12a19f153c2fe4db781f244ca640c6cb20bd13e60e284f90a3528ae37588ad1796286a456c7b5227e03e42ab851b0a421a5c2239149071d22a6051823a8f6b22a43da835b190228ac47488bd115a2484136844f229532063da835b091236dc86788c3230622c2454c7b5190222a487386ff0b9a29042a79140a1cf23a44848553228122a664087b506b6122445486ff0b9a153c520915f119522a62448db71152433e87387e0915345042a988a922e623226dbc8e9123132063da915b0f6a1bac2448db719021bfc2e6854f219e06a448950cf9fca22ca640c5db0c7a0b143f08c81116d36de47488b892a701e40ec90cf03b51ed61ad91850f6a254c07c8a2b1c2e1bac5e589a494571bac5e58b9e92a703e44a9854f21ca325c6db47b586b646142448a2b22ca1e7485682c50c9a1a0407c87b5230709b4784516581f2327c5384a2b86b646148c6918301f245945158952a31b03e437f9165193e385c64b8940a30b2854244918523194646198834aa31f3f944dc518da2be282a8c4c5571fc9461637f86f923092a7e1b48a9ea30b286c89fd13f1405460e3158d10a303294c8b989788ea709b43a9513ba17a44ea17bc06d04da42b417b864d22f70cec34251778bb634228a5c5f50d26176428c891b0a9e0b5248fc91f2296243a8bac6f922bd45ce1368b5ea2e3145c61d516788a21e7425d82ed207d42d61338d8e89f313e40c684308f6b1bfc38086f90f6a263c85a8962a2cb325c5c151639fca26ba646c6cd1919457e856864d0d0143be37c86809fdf193454745958b2a09ba489cfef0861233e456891304da2d7c4674a4183523454350843092d325a4520826d21dd45761178126a2b723a445e4e3b9c760b7a4eec06d097524ce49989dd00da071a8a9c371227145461ae8306a29f0cec183514b8aa64192689cc9f14cd187e30f8d12a293099c1fa514586ba44228a0c6d50d1e1b5c7f085190bde246289fc5530f0144f62a78d7aa27712942708680992f03e464b513984ce0e2a899d1331ca144d61618795061944ce0c688e2a25f10dc01151298dfe3452893c511035e10c2892c4890f39448e380868aa2431bac5e5435b86b618ea88cc44d2225445e07c8cbf997e147a88ac0f912a5444e27784b6a22328243ce8a12a21b1384334510985020c1a882ca5d1fca2dea850c8db214209e418350fb880a0d2a1adc35b093e1ed40d681af09424272850c8db00460204184509d91b60c1c184808104e6008a845c3610d1541be108820d111140461ac82bb057a0ef402f4f538212008a76dc1a503b538e641f8ff11381386610785c48fff008c09087fe9c173b6c4724a118aba158c44449bb814a101217cc3cf091610dc17c47f7a06a1af437485030942127c21887f7034e240c011902918ed240e22d89028fef140c21890fb094238e43fb8459075a036c01190a104c60fc23fbc7f70a0610c487d818d058a122483747f78356140c21890fb1c72063425086e9058a12244dd87f71c3211641e783ad0ae638c23fbce390912284401180db0916153c3fb4a118d7a0b14131825518ee28bc705908b142615745084e3181b604824e2c77f0ba1) (q (ReplayFast.packedGroup 6 0x42ca33cc3410cf1233e2f083f2919723a481a48bd976e269c57d8bad1c2a188c7ed461f8c3e075a445c6eb00460e0480b486b8ace0f3a42dc437095120e6316862b17391ffe3628a7c8f8711643fb86b10f851fde22c85918c8a0fda07bc0f720690f064d3825984da2d7c53e41c584da2d7c53140f784b21af407b81c5158e35f431f8565136d071612c80f70dfe140c21881ad224e1f143ff86410b2103de12c8503086206343e280f70d7a1bac24487f70df228848cc885b17c218fc1e081c5107222f44ff820f12650716467888b0a0621ac8d989611052083c0e2486b963e21ac078896891172c544c588cb11150f062ba83c10925216e12c86bd0fee1be48cc8503144210c40c687c501ee122489d885b13a222f44ff82111265216e2818431031a242442d88ce944346943fb496181d603c457885751051216e5eb850315d6216c4b0826d1441216e07580f115e215d442d4a21838a0e3c107869510b617d42ba8a2097af39440758bd6a333190c68a513b8c7e44ea3fbc7f70c75242658a89092366262a8bdc4ef18011fde07b82590a061f14218849f0942449c3fb917b171946564d29187a2e629ea8bdcbb9174218ac2ae86d68fef140c32084590fee39341d684cd007e021404f80c5222319a434250f98bca0fda856c6411a29232e03688ca81ef096407b8bd30ace0b52850c26d1875261e1368986a00f09b44d64ecd807e03140424dad84261702684c05f0585309e03f90f898170f9c81b83e2958f1af44ecc6411af91a3634683789397044476644f98a0213e2346c2c50c7913e61e783ad0a9e0bde075869081ef03dc81a41ab8a9e1d8a07bc2590d7a122428187c50862063407b8d7d0c8619040d582f7118227848d9893685ef06ac12c850301ee1af46be863f0c861f1417b88af122e09b42ed898706e2234a17bc1ab04b203dc34682f70d7a35f4321864112d618fc24489b7089a1594889898e85ef096407b81ab0d7a35f4320868d091209b417b85db0a0613e44c3c38f213a17d2346c50308621af46be86410c7e190c0c68997164601b44658897164612244db85730d19232e07881c88d1b2e0427784b8835709643e2868d0356230a462c3cf088e343a346c0f704b206ac34647c3909a0f3a346c6bd1afa18fc32187c5123218ac8ca41ab81ee096428184310d7a35f4320863f0c860634244868d0bb634240d5468d964a46cc4cc461f81d6327a0d5cb25148e18ac65140f784b2140c21881ad031a449c3e280f703561f0c3ff868d124a2e4c30f8b008d1b2ccc5c989ad16021a3449247c384b2140c218849f094206ac07b91270fee1f1458089250c7e116428183ad0f8603ac218818d1ca22e4a456c5e50f3f09dc24741ab81ee096431d81ab08b23934281879f079d1fde31f81ad184e42820d5c2590a0611641d680eb079e153c0d586918d221b520d5c25908b2393428183ad01d60f3c2a787c5086218fc0c681ab0f861fdc728906511751fde83289fc8f870f5c87584cc8357096428187c50862127c250863f035a449c0d590a08f3f2bd4361884c8edf1b0c594461f8c7e394407583ad08be10dc01182f98bca09e424740f784b21f143fb8503224e10c40d682f90f8622b446588c501ee243447688af04da466461d844708f611dc1e785c5042615a440d40f78f8a140c21881ad118a03dc572896304da44cc61d844708f611dc1e785c5041e15a442f40f789121f142818431035a2314256818d078e03dc4c7826d0a06187a07bd0ad0f3a0c743cf8e5101d603dc24583ad0a9e111c3b78c3b016609b4605918700e5232e45682590f8a1fdc2819127086206b417c87c3119623cc457895f84da113461d48cb915a1fdc17c848911962b344af89629197096428187c5224e10c40d687ff115a1fdc17c84891196263c58c895f80da1ed2465c503086206348d648ad84b21f143fb8503224e10c40d682f90f86063448b88ad0dfe0f5c2e6820b0ae6225c07881c4915b2bb43e289170a0610c40c68b811ca203ac07891b109151f0e0c68489126e1f0c45688c58c821bfc2c8c3d70b221732456c8c11412274c5009111042207140e380eb05da22ae1d6844718751f0e46089d3031a1ffc4f08a010d1b01b43cf465b8d9a1ada30fcc3b213a0e422c8c573115a08ea17cc7f704b2164432d861f04b21f14281843109121a34462879d0f86153c16283cf088e116c61d82f904ce22ac1c0829f0bd20992346c8cb0a9e157487289048c3f187c57789650c5644ca30fc50309121a34494854f079e111c30f49298c561b5a346c5030862063434686ff07ae1734105854f0ae6071c0e284151fc203c417788248d1b140c218818d125203ac245854f0d1924a60e48e5107220e344c3869505da18f2346c6d513322e0c34682110f3e18f417584148cb709643e287f70b22196c48c88c50a9e26da462cfe104da22c232dc7f70b22122412c8503086206343e29127035a1ffc32d88c50bb6342456748c5958e46cc4af465b84b2122432d90ad0c9a23144db854f125126de28183cf15e210dc496c04708c924a67f0826d13212316108917b0829196e2818431031a122432d8b112366261a32dc50308620634108879f1ca21054075848b0a9e3f8417789988b2309643e288c30fee09643e28503086206b489383c70b22275432085030862) (ReplayFast.packedGroup 6 0x9b41c551d38c422fca8e3c551237f113c6bb451d81ea09b428e50bf81ea327a7dbc26d207d38de2288d0e944f0ee4169487181d642fa128c2510a991fd62258fbb1f6e12c471b461f83ae076401f81268b87459443844b78b8606a48e387f50b8606a4474898b096e2f7435a85c18c76103225bc4b711d217040d491bf0d761bac36583a30a1216bc35b840d0706187a3faca270b860dec0d485fb21020f9c19782d30fea23a44c584048feb06a437583fd083233f405087f500aa1f8a8e0c55512a146ee1a091eaa35b0edc5f4515f876a2fa26d6c5551b59423626f84a69fe70a141f94b29813a2f72513c37b0c8a47540d28caf23820fdc24784551fe9170e8e985c316523d6451384551fe6280c5948f59144e11547f985c3096e27c45948f59144e11547f984470b86457c4fc4ff38c8a46b41bd83e7034a3fcc8904b299652170c84689e29653170c25b84ad165242361bd8caf096e47840d291c1211a118c7fa83f2a11b142c35d86eb0d96470435b4caf82320a3c1cf4ca587720eaa594ca0313f226868b289f08c3f129400d812723bd170e1c385c31aca187a465d1df117b010c0ed476f89de2c5230fc5c1096e187c0d488e9237e262c8e38bdd0d6a1aa41c1840d09be329425286f3211a006c21b83ab209a05fc46591de8c3f187c2e084b7117a48044d085e10d921dbc5948a5d166e0dc45af838d04ce03d424788870de62ec61e183aa965317845948bb1091a165c22383f304ce2d7c2258a549763291c5858b5f09f615441338caf0a312ca65ad91651661268690088bd0c3e12dc8dd91ff240613ec8fb8bb11652268457a8a7723ba0d040c68960a3ef48141b891f6a40b1b1c8fbca8123ee291a901cb0f16f22dbc4c28add09e6193c33c4a279eb219145135201a406170245ec61f0b8212dc45e92010edf17843228f590edd22f645e92038dd62742900cb57165a45945ba51ff96162cdc5a98b5b23ef1234677513997ba02740fc8cfc97bb0f9c5ee83e29f5b0d0433b44bb85da12ea465cc2907e51f360bf87cc8c3f17046b2861f15ce26444658b91068225845344ca5a37e47da465d1bf0c7e4754247836f22711e7e3278b888c3f06a40c684b70c3e2e345a18b1b23ba2d8a3b7c79f19f5187e4658f590c8a069426384550ede3eb22e0c5c31436187c25b91d30352170c474859913e232942e051f98de610ba2e0c9f10aa61702846c98b23fd187e50185c3a37612dc8e9908d11d2166430f8b9303522eec59984f30b86082c0ec850900d2103424484b88c3f12dc8e988e90b3246ec84691f9035212dc30f85530b8232961058ca503ad187e585920109e6170c52a820b0c3d48062ae91faa3f347e48c48a68a3ff33f404f914aa11b06a431f88e9211a1ad420690bd23fb137c252508d87ce0f8c197908ca3f73f9452851f9896e2d0a8fbcb6b147610328fac2c50c7126f67f289bca3e73f9452e51f18c7e363a8f7c63f07e947b61de818aa3d7084c20a51e79fca26c28e9d1bb23a5479622591d6a3a712dc8f291d323ce47a65bd91651665479e2a98fe514ba154c7f28d770896291a8e9c4b723ca474c5c951e596862d742ae91e39fca29528f0d1bf0bf6302c00c802108c60fca8efc1d703b6030c04451dd89f63fa2846d08d05be476e00c802108c5476601e82bca3af1b543478518a3ab46fc2fd848ea3a72d8c8e785571aed474614383f4a39f112c58d479f88aa1e7c7d651cd8ab246c28e5c55d1675289e87c8a271f59472636286c31499471e7ac91bf0c8a0fdc247845517c217ea8ddc6451eb2470424783f708aa46ea7acc64500fe3d628e2c55d1685470e2a88a6691971ee446551c18bca178c7d651bf8d66179460551bd8d761bac5f086b6a37709dc7d651b98c8a44828dad1b5140215444f751b58aba155c4f251b38aae29228d8c88f0aa221f28d6d0c91f5946967e48f010b763f42882cbe1069542d613282db01511dbe13b9120896f441425b845708be1404365876f1f5912de882845f08ae12dc1bd811d073e09ec7d644b7896e414c85a49b39fca26ca89dc5df0c9e18e2889c6c50da1441643584b70a02414c1d6811d216b286c71c8a02a1672eb41f1901783f2075a7d7cbe107c53eb65f08ef9804616f60d28c0a8b6f16dc7d685bd1df116de2dc85b71de9385677b8fab0b763eba5f0c3810706008a5dbc5e504c92eb60eb81db0186090a50ec32505bd12de25b8503035210343e284df173a0eb41e7853b0ede28746054b9d88b226de21b84a48edf1aec37583810bca1ada27cc48d0cad12de25b84f90ede2e744db8b7a973b11642238b9d136e2f5c5994b9d936e2ee23b7c4f910d614041d680eb221913e65ce84f9088e11642ae876f0aba2edc5d68b78976f157422c8447176e2f5e2469112976f2cc45d6c62d0dad1dbe36782f70ede441424684bb00d2076c0c686d50d1e16223b7c63f0ede42d47f0476f8ede1b525cec55d21bd2c562af89509443153c1f244b78dd62e345b18a21088e116458d848d096e13c45c889d11726414c448856315d73f945344a2189f221ac5c949d18c7e2f2a4e1c5e31ea60eb24dbc45f08ae1aec37585010ace28dc08489c30d96008c1c086b690d71404435498b8146081c1b549698d2a0e2a4b0c371071a1054075820b03ad24ce2278ba0838b07144c5490980da))) (q (ReplayFast.packedGroup 6 0x154c4ba89ea900b0dac86f808e86d71e7c1b786b50f8a0dac402836b0f8a261c2a98b1512f5261e1b587c50f3e0dbc8ea89d686d71f142ae836b0f8a1e7c1bd8987045a1dbc4b349878f8a1e7c1bd8e38900b261c40244918e020d5c217436b8f8a1e7c35a836b09221a54402c55d13ad12461bd855d0f010dae3cf836b0f8a12444028985136625ea402c4910f3e0dbc8ea44918f3e0dec3e284910aa627c2248c80513e10dae1bd836b09212b6e116876e8f8b1f14047879f06de1ad409689ad130f176c4c347c58f3e0dec0968a1a86d7414c1c183810d6a1f140d4840d0b620dac8a5811b013e008c12184a10112076256ac5010c56343c84e838c95971b3435b88ab8bce40523cfc8ab0f3e2b2a1e0c26d07812b2e4c8917314d122ae565879f1156280c568c54f0f3522ae56588ab0f3e2d0c501855b235a2242565c8ab0f3e2baa500c453075922ae3cf812d14021e7c096808f17160474455839e928f09b41c88c3b01d62b2a414d05310511d667f289468b07160c3ac479f8f3e1574494879e8fc31c043f04ac983522b24474469584da1a523cfc08f025a1e7c50d8501200e1a561c8838b01d61a5461283ac9597111c1f24ac98b622f723cfc79f023a0e7c56488ab146e153c86f48ab84ce14044554ac9825a2ee42ed811d073e099c2de85f5088e0eb4561c505149309d41418022944f18ac89991131381275e7f2894c8f3f1e7c04749678f822862402c7811fca275c4a6479f8f3e154c494479f92f6478452a8ff1235a21fa047c12d096e023c5d345af83520f9c2fd8c0b04b606a41f3826300420f8c1fe88e90a1216bc20690b5208612923b7c3bd12b5023e09689ad025a023c4d0812d144e023c8c18a1a892306a435a8383143e10342d8914b013e1dbc3cf863a811f04b40478b9285eb1904266408f944e023c17a812d0921167628585e70cb512465bd837b15960ecc1cd42f586f62922047c12d135a04b45138a831772259c56490810b160634162837b037620144038b0116f62204047849120b6167456183ef15960e7c13382f505e230ec058803322612b2e075810f1866229a564c3e915872b0c1338f0895870dec1cf810f114e4164580496786f606a484083e717ba0fa4162898b082e12243ce8966949306a42fd9032944f04b45ae49f3a30227ba4ebc26d1c2e45c47f049b38aa63f846bb85ef0dad24fe7f2893e9357456c4d949a1a30e284a4bfd17314891e66228879892fb099c61d496795f2104410991ad113d2586141839e90e30b143268638878330ec28b8390825b0f0409684b717050f061e0812d17190f064b38871078204b44b0899110d6111c4bf8c3a92c326444b0897d207e220413689f292fb275c8b98a3c92c325844f2496790e20f04096905520ae26844be8967104625bc2ac919c93432d8c5a1888110ca113c2ac8d7690e304b44c88871025a25fc5348b5f140521c61e0812d20ae0dec375919f0d962d8c4d08b3f09f60ee41cd8871074926865138629193116f600e85bc92ff09b4501496d80fe07724b0c96f0b8345cc52443c18dd606a447485af0b6201542e086fd07811e7e0d484a1240a2f823b7c2430c3d194e3cf8b90825b359409645c3831a075a2cdc567146d0f0631d904301520fec1bc8d73077e10a2179c383181504b625b85c1025a0bcc5778b69164a45943b78b4d20a62262179c59b05e60f0450a42f3825a2bec2cd82f30b86194c4d586f90b7245944bd465385e604b457d859b0b82170c90786f90b72257c4d045c393c62cb4598896d04da1be461d85b9089e2c2a179c5c10b360bca2dcc6cb0ace41322cdcafb025a166c32990570d9641542dc876f0b8621fa440c48d22cd16e62dc8b308ff304741cd46538b36415409685c120ae194a3ccc521207e03ac133839e8ca72c3c4438b3709de47022cdcafb025a166c82b86531592459456a46538ca6123488c46538d962b2c2dcc6f91949166e2e0812d15862b6c82b8ad108a2289c61d425984b22852179c98513f209b45af8a5c825b12dc375919f24222e9490884b7095a1704440897f15de2da482983c7174226645058b4d068204b482d818d12c229c2096c4fb06821fec3fc859d0b362fbc3298415042a16e48d1851b21aa451c09687a50f3218cc1794bef868219e42dd841492ff484425b8aef133246ec44c4881a42212dc2e0905520ae2bbc4408b4d20aa0dec5f78898910325fc8dd8880a4231bac8cf85c115f6483e5bc89ab241e28641368b5f1501483e1bd905520ae22945f78b5aa41303d46bd4afb8d96482457d520b8ade1b2c90351e193e22c561368b5f14a92bee57d91e1162a20b28f0d1e115f646ec41f826d16be212a8f0c5c115f6482c82b91e1105a415c4bd8555241b084c73451e186f63e24105821310fe13ec8f0905b031a0f9c0ec82c500d20bca8f0c5b923c1482e4c291bb110d2bee3658afb241315bc903c3c307492bee2e08add15f62594903920113a9481e430837b20ae2b5c5f7cbef1865289e1338a26984b111c2fa436b83ae2eb405181f906d517060d48c250a121702612c1a90d721b2c47485090b6210342508c7517c201fc8a59205184a076263ac6eb18ea302a902c10d00fe076a901c90308a62f82900c62922652c5627a8b14a3ff176c31c51f78032007409351e18a362fbe0758beea3ab) (q (ReplayFast.packedGroup 6 0x7437481b9213e0294551d18b000927de4fb90d315452e2e2ae91b296eb0cdc3344b3589c611ca561cac313592cc655f83eb15052cb610385b3014e100a58ac1b903ad2c3e25084c6961734bc3424af98a22069c57c8afba3fa103257cc431034e008a0d1c1a30861059e4d98109034a03a40eb816721652bae54c90d313dd2b567fa8a27020e0e6a568c435144d0816102818295872ee41648abe9503123c359839894a7123c35985e3149f17941cf8a41820e008a513c37d06fe008a4f5c45713d5288e4c7855112f1287e50f8183027606e20cbc3cd032d287e09c8182942716b41eb49ff8dfe2a143419073000927ae08e89ea918b23145d649f3a39a46c42af8b4093d733c41cf837d0045276627784bc93af04741d043318c7e0cc486482e493673f8c0118109091526ae0ee81db043e06e24c1c983134f155c8e249a588962d724d0cabf22fa286a4c5c0830995261e08783a0930b470c529498396ba15445c9497f9efe3d842058eea92eb0fac428496789de2cc24afc0dd01be1ada4a3c0a1014a090a115c22b21b123160fd81d690530dcc1b88a228fdf036c0ec451d89de14723a2c07703b11a6628884308c4f081c202453589de277a28ec44b0aa23eea25dc3fb0e8912462ac888684b3023c096854f05ee09621e0c3bf07f10966096854f011e096437f8641215a17542e686a304460f045ee81cf09961e5c24e901e84b304b428e8259092212ec2b18828897718ac25d4491825a153c28e82590a6a12442b19053114112ee2a78501118912462a789470ac6414c41f42598a3a1fbc12c8491134e176c4bd8939129a2614362869884b31fbc28e812d04b2155c25d862716b523a62b188308fdf0dec28e812d235a1f8e2ab856310fd147628e87ef0fc623a450d47ef811e1bec867812c8a3b0dec096851d0fde2d748d68559114d24fe366861a8fbb1c0c11a81c58aca1752096c08f038a1f7409648e9935a48045dd47dd8aca023c17bc703209504b617b81c50d6a23a4245811b079e04b42d7c43508c90bde47481c5011e0bdc37f892b19390bde3ee81c511d216bc17b8a36927b1b1454045af8fba16bc4b3493b83521032495c9330ba91f762d787dd11d224ac0e24933844607345ee492b8fc614041e78a1b088e401c61d47dd91d2023c37d87dd0d5241323eec08f0df623a40e287dd193a07342ea48e9838a15940474805813e027420247e3934226923eec08f17ba262c3e0c2230ba51e664e9826d12c51d6611785d48b830b043b982ba8b7b18845d745af8a3a071229ac37b023a0e7c2de8ac309151476623808e838b147486f81c48a3b071428e8a2713ad1476047851d046a14d42c3c3b312b514d60e291e31fca3adc540451d838a14d41bd851d06de1d6485d451d8a3a14d41bd86a3038a023c2c386ff215a16bc2e08fe104da24fc6bb8fe508a224ea2e0d16308a217046bb892a8b8322044d545af811e1a8c37f90ad0b5d161e29a837b038a259c8ad8fe50f82252228ec53506f607143f1851c8a6b14d40e285c1149e161c04786ff0d7e42b43ee8b75126635da2e0c535038a20143cc85c1237e24fa3ccc805237e071429a88050b8226ac04786ff0d7e42b43cc8fe5148d20168f181c48fc7456c8f345c183520f041f385c117b91f760d4913907c51f1619484048b0f28548ad89a68a6b071424885870a69187e52483988b0f1f048df8b788a6b1f048fd451d9fca24f2248c535011d071604781c50d6a1a8c1c1837b0a3a161c37f90ad0fc6187c24887dc8c3f25e45aa8b0912be27ba248c2350dfe06a450f85a90b4e187c3e284908fc7023c35186ff215a0dec2d789f30fbb1f748ca87e3135a35dc228897e8fc7260c7db8b0c8b0f071428e85868fbb27845098937110227da2c3c08f0a6a2d743f1808f0a6a161a2d7c37b07061ad404781a9143e10342d485a72296129404f801b19fa45748ef451d811e1bec3548804897744cc4f841c5811e14744ba8535097616bc5b984fb038916be28e89750976023c29a91bf13062c3481f826d0f3227da25dc51d12ea023c4bc8b0916aa14d459a848d0bb6113431e84bb187514d62d288e88a3b25d429a89870a3a2d722c3d1bf136514ee4d4826d142d147604787030b5e08d42de87dd0baa16642b6861f031a416c4c189f70a3a221229ac9870b5e14d43f18b548a6b261c5ae85af0d7e27644d984fb011e1c0c11a87dd0baa166429a853b18ea06342c349879592261c5ae49b39d6e2dda4c3d1bf16f525d6604808e900b15ac82647ef811e0ee41fc47e3a37e2dca3e2c7cd0ba9170604780a50b521fbc3f144b78342262a1e0c641011e1bfc0d48a4107c60f9c82485a70b52307a0e2cb5519762caa096c6b52405023e1e0808f096e07140968b810b822b444fd8a5f0f3f14048d545c18782023c25b81c5025a2e042ab8b38838b07142ae83c1896e071404790e086d7177c31c41c5896e023c0968ba6811f0dac3cf837b011e07144ff408f900a1f14047879f06de2b52047c805011e0dac1e0836b13210f061e085c0900b0dac3cf837b1405023e0478aeb06d71e7c35a812d06d620144ba854f091604442ae855f113d25d63cf836b12ea261c1b78759871609b43ac498792ea0dac09689a5100a1e7c35a869492eb0dac3cf837b025a42ec509480586d61e7c1bd808f100a) (ReplayFast.packedGroup 6 0xd7e1ae827d05850d3e1af834f0151272e023903b0245270e1408d8e923f011c231478186fe0e6a3b5c56d0b9d1d5e16b83788e9715cc24544138682104a3a3c4fb01e6146a2a5c32b18bd0cc648f8680843f155c2ae8b3c833f01dc84d41978146029433240e38c7e038c142848f0d66178c6578a4e81c718fc19880e301060a0486e40e38c7e0cc407186ff0d160da451586810d76195422e88ad0a96067c32e821f032d152e31f86ff0d160da42b686ff0b9a17541119018843f1bfc345836914561a040cf84e10f01067e46b8a130151038e198845d0c7e22b407184591385038e198863f01c639345e984c681c7087c198865508ba18fc45680e30bc217e40cbc3c5032e027c1aa8d08832f0f1415190f906d20aea071c21f01c60cc431f88ad08ba195422a80230d321aec59a81a70d321ba436685b112be2eb2071c63f091e099c10f808f1396023c31f88ad05c6067c247833108ba195410f8455004615e40dd86bb0a961434366819701c60f143b541978a1a40d42a68251165a02740fd80050ee6257c5f783c51d923d0c74f81971efd152e047863f115a067c198845d0caa087c22a80230af206ec35d850d0e8e0364071875707fe00142a586b68e8f18fc24780cf0c7e22b417183c507fe3b247a18e9f1efe1d1c3a590fd1a360ea479682a51615067e31f848f04ce087c047819f139746d44f990d31529067e047863f115a0cc422e821f08aa067c011476b9a6e1ada0cfc0e701c2067c0c685790ed6094210fc3310c7e087c22c89ca843f0cc422e863f115a087c1fb86b10d66178c56a821f066218fc81a84c6843f0cc422e863f115a115410f86b10d6627dc56ac0230202069c56a49f7843e17e419884550c7e44844fb81010d4e1acc358854f027209440cf80e893ef087c2f08447230a385a10fc33108ba18fc45684550046040410f8511034e10343abcb6d03b5087e198845d0c7e22b422a848f011e195435d9035004632cc1ff800509962dac03c81390a1a040422381cf043e03a435482510a9e0b3c4fb87570f120b024fbc2670d0a0a9430d918515d635dc4fb4b6b87fe001409c850d0202075c69d8b6b030d32ce15a84cb196604e42868101039e087c0bf80e90d520942659c3ff000a04e4286810103ae34ec0c28b6b831a1adc2a7876b8d821b545b5445d8c7e11748e846558c7e32ca198c63f115a1aec32a828106ba45141fa848f061a1aac35986a70bc6010c8918a850ed6059c19886849d2303040444e038bc6115c1fb49ff846a256a3c0c9ff150a0acc1528e028cff0fd424785e308c5195631f86550f02393422b90cb115a26cc8648655213a1974748865f1c9a1e0429485230c7e19fc8918457219622b42f086bb23be43d4002802301ca196a84ec67f0d09195633f863f213a18fc45686bb0c7e1e0433f868b0dda432c7f190a707ea0fdc1d686b30d4e042432a50a78f02432c22b89b30cfe1e0431f9123219614a482990bb03ba429c04f9128a19718fc4d5c45f23a119fe31f89ab1b1e0acc158818f054a178435d86f70cfe24fa51dd0cb000926ae88c82b30562063c31f86bb150a446413b82870f0218fc4d589c387ee1ac44e149aba2320d9c15882b304ee0a1c864835506d21e0422b90df1ea602244d58947147544a604491df03ba07d4121511986aa0da41b387810c7e0fd4247845f0bca0a8c86f90f9878a017c15f50dfa0a61e0285dd0070111427637f868a935707546c990de8f0318fc4d591d107ea0fdc2f186ab04ce43e435d8a85217642743c04b6b958626824d5c9ab0dfe18fc5b5868aa223185435b50cf846a07725b5c9ab0c7e1aec86785f905660a945b58e031509437e0ea8d5b031a2144450882d1a5e20fa867c9ab134b18fc35d848f0d562a123c0c9a51fc21e0251dc0a92326076a4d5c9ab14760a1c3964a3b8d7618fc6c7848f0d561acc35385e50ed600f415e82a3066a1a124d5d03b0c7e28ec86486bb06d20d544d58267050e17e413b82b3056242ec2318b6b070a063c37386c1219e4366200840d0f26080405449aba1920da4896836706aa40ec31f8a3b0d76363c24786ab0d661a9c2f185e50ed60a8c01e8047057e26ac5e98b35080126ae4d583c4a19f1b5461250c98c7e1aec85ed129011d059e5f08166a17746d45af8985971626124f5c45f13d5059e7f18167004542d604f9092a16707d40dc50ad83ba076406d8c28a14f251c888509f808e049a84ecaf900452cc65988b00a0e714fc3b8505b804606947d74ad5827203a226ac0271b5d00ce01984d486a30c2c186835105c90a3e1478ad4a0ab07e45ee4d858b4a238a6aecf151c560bb47a24d5b9ab6367c6ae8d84842f458410b504b85d2103a821c457202b14141d64f3f8d9a429a782c63f091d334e79f8cd31e09401e69286849feb06e40ec45b38b661ee47f8c20707c53ede0d2810703b51a660d386989d6f0c941704e91a17a129216ec32505b926964d28e169cab3c4c71482ef1ec1391e7ae8e2105de3c3a71cc04907ed385e5ae8d7716f51cc601987309b4b0dec1cd4d9383fa038409f4d8b83fe06e2697c2c922f932961bd915e986707640ee8baf01b6455c023912f00092a562ae8557152930965ae91e917252fbe5f78e551b16052472349a5934a2cca5f7cbef1b26053c7484bef828605146d24baf8042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c04b8df7074e1db438a85ff1bde37b412682b51bfa167c6f243a789a60e9a04bc4811bf5002e0338df300c637840328de9012e0c4c05b8bd30c0a002c1e48dee9aab0f242134d21864e0a8a2d1c0e501ce31f2007c00f1bcd0a561d482948afb15ec25545318afa14c42d14cad87c60b9263ec6110c321ada3b4c60f2221167e0068de309ca167c3028473086a31f22cfc3130176078c12483390ed242bc29885391bf2134c69085bb00ce37cc81a857b0b3d0a6e37f85d4826b0ea409a829a98fb37c423b8dfa98270ea4811472598ee0b9205bc0bb016e378c0068d82874f14e46fc429d890a37d2007c2af1bd900360068725007a182a006cdf11bf611dc6fa400b83de013c1d4800b223e0e9c8a6800f0539002e005800d1aa91b9e3738c129673003c14a472582f637b2304cdeb056e37b2126c66f0c0e09340328063001a37a46f0872507ba0cbc816424d862601443049091048e093417390371bd12bd603b81dc93e727cc2ab85630aba21ca2b0c55b0ac22ce2559c89f109e31f442443758c860d741ba427184e232b253bcaf515660fac53b4aaf94e22bbc1f58aae92cb14fc29b86b692b325944a683eb12b125d6425897510c148c633182c2a45f3bac6cf814d1d1948b64a58da7993e24da410c8211b4d48ae461887ea45309c46698e5b1bd9489e66a880b186104a60238128a44b010c8ce5223886e119a910c1ad2101439e1f381ff0695089e11385cea157205c47b80f51175230e85590e711852a6e52a8a9b07d62b5a1ceca490739487e00c802108cd32562ef8c94a43b140432d521b8c7e0a14540521987d60f4290bc28523e11a4607886909e0f191c7835215859247fa72dc2ed05d6396a909c6f91999484677181491d35483e0a28e6ea40b14a423352038d960e92900cbd3099547ee010801f070947b632c830ca3d309f44c351e78c862f2a0c4c105027215a40c451e3861635cc18651e1803e143c0d8c40d036210028d9c2fb06520f9c0ff80a8a337461c16c9104a30f008c0d78faea30b0e0c614502b818a021a1bac27d060d03b61ba80ed07193b26378856d0ba90f2e8cd83ca9acf031c3b9484188f2478a417c82f108203e44064b418de21bd434549f7817202dc68c48e99ace186a405c80b2366478428b88e901ea155c35c86bb112e343c44f48e98aae461a405c80b0abe478440586b90d7a157443e480b90161af48f086b91682158c439480ba3c21af443f880b23c203ac0a3815102a627dc32c88e893ef1ae435f90cf03b60f146c98c6691d31ae435f8bdf1d922f32405d1e10d7a1ae44749185101603e4815480ba30a1afc35c89f71015461635c86bf0ab603d407988c091d3478435e86bf230a47a48f388e8a3d3461435e85631021479e8f091850d7a46cc0788ca31081478e6ac8049233947868f0805b233a46cc6ac84751ad547868f091b3090635aa504c6bb0d721afc50480f9122d47868d98bf4a3a3032c18651cda2ea1b4a3b7c2370edd471637882270b5a17428e1c90d01f22d028e0c6bf0d721af48da86bb144609b48ddcb4b0aa22e02515c55723751cf637886f50d0228ac39e51bb8aba2ce28d9c481090e11ec35d86bd1aae2fac8d8c03d0e11467635d86bd0e11465635d86b90d7a2d2c3148b58a327225c31488a2a30f1ae435f85591079461635c86bd0d7e27bc43e80f111f5460e47d80f5118145e611691ec8a97152c3405171818a07728b3cf311d420ea47c0514f87d63f6420782c5229d2dae19d8b6aa2c7257c011501b881a406c2004d0584da3412254c48d09523ed28b0c2d907cd1cae00c872aa2bb09b4869484396be210a8adc6470619452e14091458c8e123a89cc0c7047944ce22c83ce8a97139c2a54ff184023fc2898c40b062a1ab2894c02100324412748c0371d21300e55184370009270e64e85650bbb011c1e744498c8e270a138cc03225244c2009c2ef0026001c3b291470a5a1ef413885dd089217c263fc64507e9300e0e1913085370c7c14d45718df615c48264bff980631fc0e18bfe980707040de8c02a263381c0de8e00a25307047595123872e10ba890c3370cc9357e6af815502923a7a88cc01d024143e619982bca1eb257c09050df81aa06621a2c2eb06220d12864c017219106c610081b0838b1c0c0e250c9803e119285dc021003e0e1437350a78ae6175284ec64707ed385606381f7048516de2db8e14975b2eb40fb81d6a13700e40935087818e090a81dd03b15ce218410788eea07740ec487820d112140ee109821110392a3e31f8a8e8a571bcc18343b1876204c4027852aa05f169c2e65019822e0e82801c3350cc53b2611a83c49d6b01241484e1787720a141cc86a90d660eac379848e875f0edc1d7443b944e008c081839a875f18fc14288ad1ffa123c1ce843b008e040c0114131875e0ec40f781309afb1ad4354854c904335f441185531041369e4bc898f0aaa20aa6bec5610ab625ba69bc03d00bd0efe84383bf1ec52dae2ed8b6b0be5346e024912e9a13190c6be4cb383ea06c228dc1f11ffd105679683a91efd02fe05f841481af035c068851a975f05140a18da696d747fc13382c5060d2cf63238eb507e12cb625386410f2d2bae0a1900295ab191c7904a2f8c8a28ba3dec0b10f790be632382f8949f1bac5d74a138e0645e24fbc0f3205d) (q (ReplayFast.packedGroup 6 0x14360cc82ad007a0aa42388343886a202430c8617233a14042b48e01020a3c3484b8c0283330ab401e919d086a0aa402f8659013e027405080c7205211cc30b8611053e008c286834318fa3f2c7008ad10a720662700ca3710110d0e1a18c02833310d4239880900461434814919d0a9a159c0cc86e90b4610c2404c46708c607563228d8e833310d4011850d205215342948199031a03a45f0921d060a380420381d5063e31ec72388089c030c140ea83e9084e237c9148958833310d40118473233a387c1f48c03084e168c7258e011d7e3acc0cc8eb89c3f10d401184730c2240a48ce8ec108ca387c6c74ec18956008c30884cb1c3f1bbc37985a3215210bc1ff8ec2837f3b8470f81bf1d8149b67f183aca4d714442878022a4cb1ac4932506d8baa07ec2e6412fa0da04a41f840998752026418a812f0ef9483e9078daea2c706bc28880e891df2c142278b1c91bf23bc46f4f559f8a3d543198fb89f9700e48b14f718a1215327adc5bd1f3520ee6c1881901f220ea72dce5b001538f67ad8e3d05d63dc27b7cfcb0cde3dba934c3ff24cf2f845ee499f933e26a430e8996a3c347841a28a2680af00a405a814f00ad1d663798758a35f1bfc899c68b09960314831512b8d6a14142838a490fcd418e26591af098d28be32484cc93cb44cc3588a2e9067418c44248319062157c2ac89e4906320cc2a88830a2071ef4881912aa45731dc1825099889226e21f6c0b307d923f61ae8b709187230c91588fd01e227c2725c3c51c953a4e139909891df3a4c47744d184be0e1463e43ed896213441f65183922e18a4491483d907a460c07980f113dd20f643e881b01f220f24e2c565138a3272932c0e91155285e50b88a29b031acc49f41ef816a360209ac1ef02693a4e1f588d49cdf112c27785510a4217140e184bc99570dcc65549cd9cae2ebc74948b993f622e410889cc863f39bc77181431d350c6e18f831b1e3d2176446885d0422206270ecb8f1c3a248a931cd850b4a32cc2e949c59b0a16944e2521d8d521a8c35786b50e4947a635986a90d5e1ad463b832d0012186a8f0c0e5036d0456082811500450a5618f8294a38b1af490e434589424782058c0b106892be600e8af898671bac61942598bda0962096c5ed02593c2e3808f0aa1b305dc3015095876e47a270ac56d2389058e0b18e149c37074c70d49c38a02270a0fec1fd212916ce26f85b29ae3142486c43518c860d425e5cd711795284e2b98a1295f3005c57c5015886a4052918d23105814986061824ea0bb1404829840103652ce6022905c8aff0894213412fa1fa453459c812e883b107437b43478b1a407a037c0b1068e01ba0f9c1f30afd497e08d81091155497608b8728a4b718ec47f52598ace48e292bc6430f594956926808e9ea7191422c8e031ada1ac42f283ad12063d4a929c365046210ba65bc6bb196d494632487ac8b8703ac2e14fdb8c523f6a2cac5950e4d493e364904ca49b192468a4d698d7635a26fbc2771bed2a1635e8a84a423111c60051098c8e0d648844f67a47e3f5c1a54f478086132a716cf471c5a0bac7b3476597662eec3278bb881db48446d7401384920144177803100c21d9400991470a5a07840b680ed04dd492e2f482e48a97152c34552498a52476a902c0472409491e2818c9d0aca16943c184370c0204cc2e740cb8196090a8fdd1fb0ee149162b783a4a4873b5c74a81491b51490615c923f86660a8a91ec1ff080948ee1069062a473140451b83cf246f011c2d7496992d217ca91ac44f0a4125c607a8970a467139c332522f889e113458348e181e203d4470516d89be45b28edc04721e6119a8b7c06905d6334a896c019003a048a454c09f1151447e00e802123b646e423351118232041c45550ab808e1cda614c397185120de855911101e603e441b511190ee03c44f450e98e06345286ec1d9007e075a857c0450082076a845c2c9227540de06f90e8a05b16ac2e75023876e2dd608b839d89161ad428285070739025604a8b7506953d0637c84ec9e1b097c0114f0b8c864402775c65105161c52765c0db0365386e0618e11807e021a6fed03b047e3baa5ccc6bf144e2a8c35b45bd973216f43158625172d16f65cc85bd1745068e2d481a28b7b17b45cc85bc9bf700841714c8f8df2323a6fcc3b7130d37de32883f29beb13cc33a4df38c822a12144c119051137c6321827f21b937be08c800c9bdb1c04321908a9bd7289c1cf4de987e61acc1cf4de788b60eb21e6cf811e8a0f347654de58c920c32144c2890019378e2ab86d69bc3190c3454ddf803e006c0904d839b0603cc07a88be9b0723e407889ec98bb137c62e40b7816e387c70882e91c35285e49180f1142d357e379842897873a7473a81451b69262e30e86748edb357c917438f86e609b469782c9178607041c7474d8a0244ca394c569146d100e375916f08051c5632383f08c1318ac2fb45ff8512047c1cf459f80463f8c50044958c92023a1d3c6f3098d0a7637587ac849b19244c54199838644c2003c4d3016612c42c081990e9e1d340168729092a001c03840b7816e3d041768f0c816f0bbc1758f0a812f27cc73b400f898244b2006c37b073d002e6fd800b053a360a005c6091bea003c6fd800b1bbe15042408df6801700346f181e3062601446fd8673016e) (ReplayFast.packedGroup 6 0x158c240855d10462194600890e94a33f9448c87591c9a111c2f087f70d9e038c52849ed93da2462528ca4714d223548bd894c93db1d648f885010ad2122c31f8e03020a4ada48cc75912324b1c2a7854b12ef11bc945491992321d64444c889258d24663ac891913da18ac811897693db246431589ed14224b1a4f6d25d0eb124664f6862b123225de963854f08f6158c240854b14a2205248cc75913da25dc31585730a963f9423d848112322946315899918022c924f6c7590c5629c4963855d0f3e27ea4ded2c3015122262ae85630c56414c44449778c5629c23acd2cb08921d6247cc9f30da91d6696589bd255e18b43ac828514a21b144bb88f91bf243c443d48f98c5a0a146c78645160e17847f9844714a21b1447c8c0109021b523acc9bd255e18b452889ed22a64b2c95789bd0c5a29444bb8b3f119e363c2238645160e4b6447c8fe50a9e158c3ac887aa5b330042408fe4967f43fc59f49bd937a4b2c14292cb0aae4b620eac28503a926f696e92af0c5a155c4de52dd8aae4b2c7f0826725b14b6e092800aa5b34b5c46752afa55e153c96591f11c9a01244d3854b0e594abe96591f1050a4b2c8f892d904ce4aba96cc5572596393496bc44723ad46b637f9276840b0edc35f91ad021e1abc10252d58c5618b45d252d38d7e09f47f383b706ea47a41cc4b2188962c82968ca4900194b3e04f82a10b814b361db86bf0dd60dec1698da504ea0a0c08188ab0cb54b2e94392c98aae4b1e31590e0a58b3f9453652c38cba1a12960c5630aae21d295fc235011d4af6455861aa57702841b649738c4a25ca95cc32b0581164622a8590a563257c09151b98c8a46e2506c62d0c4a28326f4c2851bd127d695883cf0a0a141c95b49df93be285424689f4a56f0a1c13b8022a56b363c456828700454ace7f1874a81bf037c84f52b187e61ac41e74de987e637a42f185e525051d2e08a874aa5134aa470186bb07ee1ac435586a725113b5616f83251da9401e12780c5200d4abe7f089f0a55b40d429c8698a397155c8e552aba3fa03da954c3f5091e117c3284d6d8046194422a8d6ca3730fd422a91b8a54f380c22c8ab507ee179408a52a58ad21d328d7c6ff214f0d746f050398dfe08bc8534b95902a219c03688248d031bfc3408641207246ba5bec62b16f92d965b28b94a5472a7c15e45539112154c43a52a198962cd294fcc77060d4a7600b8088a53718945cd44dfa03a137c80d52998e02357c341501b8a06406a94bc04303b94a5616c8306a5271ac42f3848b2507047c9415291a522122c1e7845302294a462828fe3022a116c1f2528f8bd21ac42f3811509154a3674e81491b691a0637f86410d014a2e4e1928a8bbb1774245454b8dfe1904872854b05354a2e2328762a5132ce41d651d980924762943c62b16994a1606d81b68807100c55152838216008a93cc5a721b52dfe3168b7ea0d70ecc6d2837b206609d414192790d7e1bac81b865b1596444408581032505196e81b865a8a17142c5654239847241aa941c37b20660ecc940c2830bf6369493fc0db024549f603e8464a4f70ef465e527986f60ecc5f3420586fe081293bc6410d1549d62b287629ee316947b84205845e07747048df31d2208141eb46018c0211bc5e94f758766337265ec7031979067e1d9909519ba09f41ac8f7502320b0c379819f00bd1cce2de8f80805700ac399527398ee0b8a938d257011d408e2b990229443111c0758a20a4df140456552299fc6122a0dfc341037d38961a68aa09c47027c19a805f057912ce05080a5047512be2598e25096212bc7114e259f0a12d471244b39c4e3e3c2598f869dc33b840ed519d9b1610b28bec11d1b4938b61bd8e2ca2df42ec2324d43853e350a8b4c2bf212e0aea854c2bf057600f484bc0c900bd2eb66c98bac8e430aec39082bea02f07fc80b505da25a0e7a552c3651549022e062808aa09738240964fe786f60edc5f34fc3a49a09621a4c63b06913ee62ad86d69f530634162917c9eeb0ecc1ac827d1ee9170e2e191689f231afc7f54b6b8c92020c185467796d619da4a7c94f0da53dd666e82c3204e10ba768cfc31f7216047684f4f876e0b4a786c1030c3d3b8685981dc9dbb07d40e6823a9d87114c1e74a4182322902760c01d05b242ca75fc2350e06153c2ea4a818516191c5404eb9876a1c0c11b842a9d3f19043d647fd8e061ff2725c11d0759128e2bd84a29c8f191c3d64e2d84fa1f9a70fc3eb20963f62706c0f5197d35760418de4882b105474f4be3823a0eb435a839a970b0a1415c47458c7e3ff233ac64f0ce908c61188744917b011c45e4abb8a063f9a41cc56910712ae63148b8e95231d947d94839822e2f8c35a848a8cdb13bc27a8a908c673ecc7d486331e9d194e35e895f0a4e2ce2113c56d044d143637a86f10d010f3633686731ee90d0e3148aba84bb20e45cf86291769066615782ad0332097421a803d055211c42a083431c02017c04e871084bb00f421a82a908e6029c050805f02ba0a8c394911e833300f421a82a9055a06642868fd7166a11cc5e9870f1616029c05282a3003a097488f905d0a0215a4829854d20261b2c1f1872902de40b432984590b7a0f347c88ab88ca71cac3ca82f91c1a26446ae8e2d0ca61d943128b849c1b109c2db8edd12b245bc66982e91c19))) (q (ReplayFast.packedGroup 6 0x6b43a584170d6a3fc23a5c1ad08191b5634786c50d86472451f8cbb14d50bce0d782f28ac30e0c8b145538ac2154a19ac36705860b04331833506664a62348c12b0735136e340828304ea136a340c3990742046451344db9482289c1cd41f389b607ca312c37b05a6189491e85fa8c4b0dec16987a706950ebe05182df075d162e1be905c875f0ff42c541058eb20ebc36785bd020a18b43128a750d022a041db86d48d031d641d7862d0c4a29d408286cf0b7a1a0452886d48d0318b41d786250eb2267453a86cf0b7a041448e8691170e1a045a890230dab30fc44d46818c5a0ebc3128759020a1b3c2de8681164e155c8f246918c5a18943408b2709de39bc6008b51088e37a2340c62d0c4a29d41428c7f08b246245a843af8eb204142a583af0d0218fc1428a531e0a1acc65746818c561d6431281050a9629ac1d78691040a1e7a2a5c64306ea09f41ae8fd7061a0af415d83b70cb10ebe1d781050d02152c31f8e03115a4a0c64e4681875e041434882850c7e33c495443af8c4a04143ac86810c7e0a147fe8f05088e1acc1d786d50aae158c43b46d58daa475c8e446818e961a04312862b0eb22d144888993163a112c58e89dd09121e0c5b2474b8eb21a043a58105050a3c1435986cf075e27cc3128fe5149a233451f8e6f14c11d2e312862b168a244458e8e6f16f91a063a587590d011d2e3a586c50c821a4408286cf08ba22b46b6837f075e23e23a5c6410d22189408287590d9e261452692d71ff91a46312862b0eb21a42074c1a520b6076c1f381d701d201dc2e5841f1a4e340225ec44713b9041647b87590d9e18ac3128105141a2814071862b0c4a281431f84bd1e42116441344bd8c4a22ec498874b13b601b43e1847b090212f23e1c625231d1d2e312862b140a26e436287c3152d0416312862d11ee1d640828a750d8a1d2c36a856320a6226a3a5c7590c4a18b40828a750c562e5c47b874b22961ac48d5474b8eb218943168105123a29d43158b9711ee26743a5854f08f627d496c8459164d1d2e3168625020a1d645474105820a1b3c071810511ee1d2c81c86250c561d64535879f987e224a3a5c8f7020a1d64444863f1c0626ac7a9874b0a9e22b44d9474b9356380c31288ad0046042457c926d088e3f945308a73147e2f5c52c410591ee04143a586ff11fa189431587590f3e29aa3a5c7590e96205c413c64306ba3c8414090070619205e32184591e411d2e312862b0d2329ac87f8b7c820b23dc3ac854b0c7e04143e186911356380c312847b0ac612044568fe30e96205c4348c01104d1a463ac88f70a9604147f2863f1356380c31288cd115a3f8c3a588470ac61a423e1c6ff0c7e116493b84cd22fe47ba082c54b0c4a23dc3ac81050d8a1f0c49e847b09021574483898918022c4a49ec8f70a961d647f281048f871f0c47b41058c7e380c31288cd14c229cc4a2855d219622b43488023108e04149538a3f09de01b460084b9088e123456c8a588a9718943158759132629ac48886c5153a2df4963854f08f6152c96c8b1c8cff191c33f48f78eb218b431288f716a2155c54748f791ee1d64367893d13d2263455349e98dfe18943158ad313d223f45a24ad38c4a18ac47e8a0493d31bfc47e85570c4a18ac88a8910927b23dc3ac893d13d22a9e32186250c562d141ae82810cff3574186807d0cfd27a6367898d81c64b2249ec8f70eb224f44b9d14b06ba178c58548f793d21d64315862d0c4a26342a7855708f615745a28973149a2d4459d86bb0c7e152c85e8b0525b223da4c6c6250eb226348c74a97953a27f24c6c759131a18b43128a8f9fca29d24c6c6250c5627a43758759131a1bfc65b8a8e931b18944f48759131a3f94526498d9fca023c4c649e9960e1d643168625154e153c2ab847b0ac612044f48973152e29345a88b4f10ee152c5828c0111ee2c5c56d8ad2962f0dc490c4b078eb218948e58aa78c4a1d64553918f0c4a18b43ac8fe5149a29d47f091d704ce111c8f74aa78c4a18ac547cfe514d5263688a88cc927b18943158911168a2df464b8a049233115c81e4823993a377c94547f786f647142f492928eb3208c3ac862b0c5a1fdc49e854f0ac62e9445289f508ae178464e8105022a4ad495b829f0de624fc2388665065617540b882ba8fef246422489190eb217843fb88230c5a24f423d8563090215744c6888c93d70a144f58de894a30a146fc49c588ae0df4941493d904618b449e86d4931b263458b90531802242a48cc8230c562dfc31690ff14d9208e41191af10461124411891904fa208c48c875919e22714375837b0bfe27ee35e926e938b208c48c864306ba0dd4969830d065a196415e4919938a208c48c875913f64294411827f0eb211bc28086eb0d7a2f8430949fb86ba190c3678307061a0b644fd856913da48e24fdc3c50cb20b0a4e2c62b104624641ae86430eb21b3c4e2826721c215744fd90d3154d27b62b49290938b0c1c19682bb057a0f140c08175146d24666f688238eb2246441189c51c9a117c31f8e0323e217843668501193a11c432991bd07fe300a4e2c7591046246431f91f10d9e038c35e90e90e761af431f90e90dfe393470191f10bc21b3464e88d9138a2a3c2388653250a16b432f86af2026300a411c9191c9a111c3ac85e10fee1b3c07189ed14a2) (q (ReplayFast.packedGroup 6 0xecc1d08399123e289c0898dd89c172cfc8e2837f06fa276a701c3b31c06382c724868908c226ba724c3b31c1e0a14230923105820ccc213900b1b29382e70183b31c161afc7078045072a0a1413a90371596040c2bc89f31bcd383e1d982c29c070ecc41c8e03074209d44368e0b87420a0c53a839a9c07380c1d983950585380e085811f10720ecc1cc89fb04ea21b26fcc9f515a11e060998781027d0b2e3cd89f3059537c64858dd98af23652506ce89141a37626f4c53924b5373629489ca81a7034c00341ef9b9a3e9c77f8f390e2e07ba6e8c4352051371e2c08dd0939b27340a781491c9136c63968d959b6231ac243847b0902371a657ccaf1b29379e2308c6a9b933cfc28580229b6331ac6d8847d08ea375a6d8cdcd09063efa1d7c703075e16942e94d83814a1c426b6c01f08cd1c5e77f87171b9931fe6b38c7e9a8f0b4c2034d43840e1f024d5c11d1355349e69082c29a17043c8bc4c6b98d6342c23b84791bb1342e6e9847f1f912ebe5d78d9499773a7c23243af86f6302c1d78eca995f3ab423c8ea898031bcc8878d5e90db0b045e59231247e1c0c600486590da22342788864965712bc5954c019802109a558ca27156121b627784f510d9325e796814d1d2932267cb8f8d096a38aa55bcfd1234a38fc7b98fc91e763c040f384d300c20c4c0288ab68a3b3f545978b590a3a2e3a63fd027074131ae7e08fbb090a37225cbc04708cd0ed617f83e682df0ed438082b302de10bc2148da5044a45ac3424b7387320df45cb49e993d23ba255bc0af218d0eee1da8493198605dc1dd419192422adc0c88b7298d313342534c3f803e006c0914c378e860e82600c09f014608f257bc64508aa2bda5fec7650cc23f4a5ebc9791a22265a13dcd1b086e09ec2334bcb858248fc21448fd91fa174a5cbd24108512dfe3118629173526be4d78b7f090a11dc6d84b7f9b7611e47c64b7d8ee6017c08f83a084731c0c11c4b458a5226ae2298b448a0f141c1e7848b08a6042c30fc9ab0c3d0f361e68fd31ee619c47e449418d7e0dec6d28941167f1acc2f385e915634a0c1cd499da2362672553c8a71726083c4924a5f89de2cba518c0a7156127a623c8ee4848b0e641cd8045048905be0b78c88936b011c902801f024526be7cb8db508fe3e1a4a0c5250d6d0a2e6a3828b124f2a9c1d04909889e233628c86930be123262818afb086e10323ffcd5d16d60c9439246d19aba33ac55e824d04aa012421b8d1b20b61a6487b45ff9a161b421b1c7ff131a17fc1a8c1050dae155c52a408786c6021c1a845ff8bfe2cfc811898d020a17fc4e09009216d1b0e3678b7c8bff17fc4c686c28bff2cfc2ff92a5131a2cfc08289310aba297c6878447161517fe4c685ff0d872e2c49845ff93d2263459f810520a61b0c08b85ff0dae153c46446c3820a2cfc4c690530d861b5c2a78a31121203ac464caf107ca111c466855d1192250452b848d13b9242685b89b5135e22cc48489268d87041459f898d13d2414c4988b7f0d8623362ae8a3c8d87153c57886d30d861a3c1f284470aba232452b848d11992dfe07586c38da642dc36190989463157451846d58daa1b424f4c98d020a1b5c2ae89e922ee28f25bec9850dad2d968298b3e8d231e143484b51a48e49d2585c5690ec5062e930818a8bff045c2ff4ac5850a3d3a08ad05b1616008a088c11116a204522ffc28b0bfe2b14821845f144d2d461c082d907ce439c7654b4f80420d74749864325292d164d5839a95f7140c57d901c967f2634425856312612cee2f091c4964b08344754b1d97c6115c1474b17a03e03da470d0a311c22152589c11b02121942585c1a5202e49a2583cabd225e09321b1c643013e0d8c90e8306960b112414086471ec60c1a41dc83b1b0621ea56fc4f50ce925de2b2897694a718fc6578a52921744ac72548eb91d6084c48545ff99e23bac38a86b30bfd2396472906f1c162b7a4d5c6b5135523e61bd88f895f31bac9384a238d4647a206fc52701bd089e2d682268b23178c2c84a018a0a2802254c57b095107b600c911e800f07b40034841890a21024b7c96f14451a068c58bca851f0a3c34048e591ca2054109890495a71bfc8cc496f8aae15744b74aa7808e1d0a54ec645091d2a163218a84952f0a841a682b8951f192403d8e0e904f047c4fd465b820e4444375865b104e2b2a546d0e721f529d62378a2694d70c34535830a94e72dac6ae8a6b869a0b9226fd01b094a029409584de88d3011c2344a59889e11344314a4d850631a23f1c7e30dad2906227844d151928fe35f8501193a270c0858aca92c31afc85589610e6d289675b82ba8fef1bac3fb4a0d828a3aba502c6e90a122b2a4fac283008e0e824f4cca314bd276e9418a49074126e61bd86bf0e6e42ac141800c93570df49418de7144d264e94082d28fff04143ff86d2920f0edc5138906931b041465149898a9e24c2283c3b30d6a141c4a2c5050c3d24f638291009263041436b43cd879a3dba48ec2350fde433a444c29f1111241e21d801d0c3d23f610391a686030c045fe48f9876e3c346d248f7850631aa466d1491fd1226e0b785d491130b641324877904e3f8a434c795186d211e1ac927a904f0b646a148179d3605346d747c3a222196a3cfd0d316be28923accfd7060d1d2e03e8df0835b) (ReplayFast.packedGroup 6 0x2562390c37d08de027c15191688dfb0e641be8cf10dfa276a38ec09f05451bf61d0839906fa047c1d9c46f07651a2605392ba8c132cd46be45878d7e05bc32c80c9013e01722bfd2130af114f653b8621155d08a611f8d5b12ea21947d18e3304522e52283c9e91b3d13b6051809d06d910ae0d98bdc880f364c8aa83e2836f25d41ff823f036e20b463d880f103220544328fda87c30e6c7f18ad10a820f821ddcedf0ce63bd21d9cd2722d10e8e5da8c9917450b761a280228597206c419884e851f12bc4798b090e8e2c3211bc64f173507164928aa71a2e2cca087cb2f021e2e8c2288b58833f10940ec41919b763bbc0a48ea0821f2d646bb8b7680ab063c35b4041821e015402083b3047205bc41c8cbd0ada08dc15982ad06a60bdc1d08399204235f481685ad0e4105be3b9805f00720e82087c6af0dda01041d9903307360acc813912280ab0ecc02a405d8e4a0c1202ac05d00aa017402084db003e05bc1168ca50776043c4c38a51212a099c159842f084e077423786f31d2216f40eb8a311b161c745878447168a45d43048b8320e22e920b7c4db0036010463f805f013e02741b284271a8e101c13e808e80bb161c020902718fe05bc1d0405580aa41e414286b31bf20fca02ac05500821afc13e8be706b23dd435486b306fa409c0cf8fca80ab010402a82a9056600ec8ac8275199e01746d2839b0d6a0dbc354837f144e11bc2de8191107207141f490411bf22f4c26482cb201a0a3c7cd42cb999e16f48ac8bd3099210240d882cb030e153c36a8c24859705040b58549156e0a3e4b785070a3a38f20e2c4270afe403c806825117a606c20c8c041056600ec63f805f20f6109a02ec04100aa333c13a82a9056600ec8ac84090d7e409c1ca9037084e0fa40e286cd0b7a0a3c0a0883900ba05dc081843b08da2f4c625870909761c740d88ab7223a25bc4c28e3d032211d47aa428f8d9a017c050853f08e6007c21a83cf0245087e7ea8a5f172507160208055007609d41ca86bf038a1dc421d41c58d7e010402a803b072a0acc813842700be027c04e80a1080e41ac3b8847280ab010435f83a1073200e435486b300aa1bf41d184ed256101561cc8041074200e4513837d204e01540cfc2bb084e11bc91f405585a60e6402083a10072289c1be915901920b7402f846f107205dc0ae85bd1afa3e6c5fb8df917a613247cb851d08ea3d5410f4041838a01041d98a290e06350c0e283b300821ff45148329047202a42d590da80830ecc0e280410d5e457c1cd811d199e15e416540418082067c0e240418082385c0e283b300820a3c58e842b044208b43c08579050a41e43448af71afa0734271863b00a910ae0e283b300820a3c2158427004211bc91f8b84885707141d98041051e0ecc2378353050a392a14bc46f0cc101060e283b300820e6c08c811d22be333c2bc82258e1236520c1cd1f0992192a020c225038a0ecc1bd8297045a043c4c38d0b0306109c0ee813b0a7a01040eb8407144e287c04f87910942022214bc1c50766333c6fc8df0844b0d9c14b842b044a07141d9839b0232041c8af86bf09b6142c66789f30af23d6a112c29708560892431d20f1d350c065908b48845348bc114844d089e13d45e18862844b0e541bd837f0d5207141d9835306ca0a0c6618225045a060c09d81dd01520c044f38b14885707141d9811d17c645f41cd89f51356119421b835306ca0dfc1808d711dc10ebe5a3844b163d0a5e1d981c507321aa44eb898719860892114c44d089e2c0a112c9f30af237e463541c58766071435783990022450c0e2c29704fa0a5c11283b3038a08a41cd837f06fa1c0c1d98a4908de2f2a114c225038a0a5c1d9870304ea36c45e541c5838a0ecc112839b04720d4c14b837f149208a420d8da50e0623f2114c703085608a423680a8838b0a5c0228225050a09d454a841b038a2dcc23383af003e469c113812296e70ecc4d74a9586a608941d98239050a01143818eb9085608a405485ab11b229ee091801f08ce26ba14bc22507660a5c1d087031b622dca14bc3b3044a0a5c20d83530e06174c2d68d4691ef0f44436c9970c5226a2152c34315590a5e1a983b3044a08e4381842b045202a42388e4a844b0ecc0c78224842f1ba43778005180631a2008c005052e085c1528010844b0ecc66782248323087c0c84507843e0f4454a43a7832229ea112c507044a21b447b8bd30766383c142827505061c241d38bca91ef0ecc23788f707420e6c1bf8a489b631afc1618045072a09d46e48611058121b611283b310da0e841cd917f06fe37e4264843d149121b6112850711ee2f4c1ac8ecd10da0a141418709099123de3668507044a0ecc35f81d511ee0e64855827505063a246ca48f788de141c1d98df9144e23dc6ec4b458eca3e7a436c3b31c06383a283c2250a0220e41d986bf0a0e2d1429f8e99021636c44368b39072a1dc2436c83907660e641be886d1c070d4c7254db188de382a112c3b3199e0ecc701835306ca39247378e4d04ea0a0c1128db11d131afc2bc8965088210ea112c3b3072a289c2368db1015215e42a082250305360e59a84731b061532737c3b31cde09d41418ab1086a26ba737ce491c060d4c726c3b31c970e6415f837d054539261d9846f1c16392414282750506118421d8dd89c93)))) (q (q (ReplayFast.packedGroup 6 0x119c1b1846f16621cca122c5251efa3e0423b8f7884530e748c9405580aa0dec6d282d3050600440208229036e048c06d8bdd07c63fc40fc85ce845301541bd8da505a60a0c5f381b10246036c2fd40ed85824b3c7b34055802206dc076805517ce09f466e837f187e08a46be85ad09c62cd454b8aa1058508a620a824480ab01541d08283050a06dc384822880ab03b40db8c3f051e0a141cc892723de233c02a8608851f06dc61f8b9704510a2e5aa83d1153109ee7d28dc108fe3ec2114cd9501db06dc02080110a9e08a45f3827d19ba1ad43578743124e03ac00d803f01da082c25985c70b961dfc7c8843109560d8c1fc828f059503b600883f905160d7c020854f07fe150413d80ed07c20e8c44b43e187c218ac8c943e18746242443e4229836e0104008822907c20e841cd828505060fe487785c70d6a0dfc65984310d7e172c35786f709662b44209441583ee1e02209c415082514961b18b308827153c83a864b06c62cb4147887d112e46fc44243e187c2010411484b3036e104c1428743124e006c467847288270044114877f036e36148758413136a105681a84c888270044114877f036e361402084b321d6153c2308363094e0a3c595887d1056225c4378881110908a611483e187f200421d9c5d90be21efc2278a4114720fac56043a596621d947c1422980820ffc2a08363166203b411443a38dae0e76316862b112909ee5578929166106de0d8839d0362042c08f827b079e06dc2d789c50f9d09ee35a8944848b1d742e741b788a6187a0d8c5650023004413e81b717ce1abc35a837b0d52161c0d841b7802233745f3837d2506047c357827d0d6a0dec354858717ce0df413e83b2802300440db837b132506de00881b7048a0e6c3548041074a09ea122c04107fe0d8c11f824502de00e481080c90e860aa41d186e113e625fc20a8a3487470d8c3c39203072b27cc1e68bba848b010412286e104f727cc6fe424580820ffc1b1823f0d7e01543b689750452065470b8497048a0a0c09185eb0d96257a122c3990e86006c3044229956620aa0dbc011008215e42bf8e17036e0e841cd826705060dfc513822902de1964064809d199a091423786910de60e54266827b09950e5611f83ff038a474c2ed8a7718f6246a114c283144e0dfc020822923c20e8c042917f013e0e521ddc909193221e21d1c23f07760e8c6ad43bb87fe08fc4ba8c7b10390e8e2bf813f014613b41cac46f246108a62bc8e170afe01041ff8461011a150411441b7802215fc2bc8e1700821b2c1ff86bf036e05bc32c8039019202843a1821704ce0e5495890ab199a175c37984cd038a09161ff823f11ca2e9455783bb1df507162f98629245e17d20dbc01103620a0c2bc8e1714f506c649389ae83071bcc266405580820914388839509da0b0a008c04106c608fc02a801106f60b4c6d285fb0c4a03ac203818d013e2df40c186e10eda206c4478e5110bd060e020837b0c4a0b4c04f8b7d06aa09d40c18f6705810046008839d00aa0044370804107fe0d8c11f810b023e06c48ac80852106027c09f82e10eda25d4415881b109e223c42f889f0592084476c41b1823e042c075804100aa004437083ff06c608fc35f81b704ea0e545248fe31d8607140d8876d02de0acc0508685042e184c69241b7823e01540088399036e289c0b7809d021604fc35486b504a210f480d41c586c6213c4248377074506c61ff823f1b261d747a0901d038a16dc55481b1111d06de08f810b01d601041ff8363047e0e6435a836f0d52289c8308ec3074607143b68d930eba40742db8aa903632d84572923b121900460208055036209d41418ab100220e6c1b786a920c20e8c02081b7047e15046ad43a386c625d4415884f07a2227a008c1b104ea0a0c5588055002206de0b782b30d0a11bc6924011872a1afc21e8441002225920d8c04107fe01541b1823f0d7e0e841cc8cf101d6047c29285290d5e1aa41be8a2724e641840d8816f0cb2027c04e82f5027e1a440e28a750546229c1b18f7d087a37a40db892111ba240446988af192623ca0dbc3a318ca06da1d1ca93161a48ec56641b798e238ba0d8c3990d5241841d0852901d601040d88ecd058506c61ff8363047e0bd40e2854101da229a02ac0410d7e0154375837b05a636943128275050a0a0c0859283013e028c7f18085085606c47618bd90c961b9c5459100836314a40d88d1f0942192c88086d90e0906c6264864b0ace24f20c1c6eb0d9a250202ac04107fe1bf41338275050a0a0c7f18ab1003e01540b78659055202843c3821703063b0c0d88d8113f506c690181b0830701540b786fd04ea0a0c55887870552196414282670082060c1cd8a011b02159c0d8c3630b7a3e5c7ea83a28307028435f83950a7e0ffc10b877080ab1bf413a82831562015413a82831fc61c8202ac6fd04ea0a0c558801f1fc60a14020823f030601545008d5b011a06dc56c912f0361015602086fd050a09d4141818300aa1b341f040558dfa0e54020828504ea0a0c0c18fe300aa0f862b3823f082616f40c840558d7e2cfc02a41839562007c1ff86bf027e159c1f08543014a420c38291b7072a085c0c186f68e4310d41e7441392ea0d8c415881b1146223c42f821108251bf61cc837d19e2276c1d0811f0dfa1c840b741c5838a) (q (ReplayFast.packedGroup 6 0xc021cdc00907f20b2c330804106c60ffc1d243779e923c5c1768e2e86930d7c8b4871d02dd0d16053912123210c064518897189e21f2171c4771e990b2e008829788de136a004c00906f600445f3808e846f48bc1804177814e26ea004c01109b60104008800902ee038c1b18237088e11bc5d38cf7176505de83081770d521fe211bc04106c60ffc5f1874502ee2cc45d3846f16ba113c5d986211f4d05de3709061059615fa004c43500120a5c008834508de01041ff859102ee2e9411b8f8282ef2f8c01082e31bf601041ff834902ee113c7d38f490c4218a44ce8ba8869301041ff8f82868b00445f182970b2211bc0208aaf153629dc227853d19e908de11b8ba085c709f453942cb8d522fa214bc46f088210d47f9801117c601041ff82cb000a10fc0108009068a0b8c5f3827d212a0a5a171c3ff05c60d241bb8b7f17490dde3148621164e48bc5c384ef1f450d267d38fb30c660ebc2278176868b01041a443439cfe361c23c8e7c8633187433b42978d52161c1af400980220b2c00484db086a0a5c32084c68013004426d80110596139401084350f122f8c14b80090dc2418435486c90736349433490d925710026010800906ea01041b18b310042002421a801b09ca0ffc07181731f423d242378d250cd202241958fa31c5e3da425882eb12d50b2e21e84da84df148428a8518810f2aac57383eb14d1017604f80a10ccd004602e837b0dd61afc00888f90ee210fc043801f1fce010431280a30856151c2004227945646ea0bbcb5b211e2d5a043c08700ba004447c801f1fce0dec02084a10c4a028c215408780220174043837b11f210f400f80410f06089c2154087810e484c008805d158a413c7f38a4d011a369407588f906f61bac35f92cd17a61dc429f8177130611843fa852107a64194477417788c2260c0bb928716b905de7e086d502e5021e0088087020715bc901408780ba004447c802106f605dc8278a4d05a6099c56286eb0b7a3a247ad898506ee328c8dd405d82062f9c359914b0022040c5f386a9248a040c5f386af00820ffc35f808700ba37cc1b18b3102ee09463b286610b7a3eca0bbc011149a11bc483405d820609f402e835d0c8644d202ec08702063374075801104fa406402083ff08c2044c1b1817300ba16f43b286611f8901765f3837d0d521abc35a8cdd04fa29340a086bf070e181402e826f1e2d017689a817704a201720bbc6f3152e05dc44d426f85ce0d3481582e51c5e3d24018824b04de1d6c29690d70e360c643a48f35055a36f2128c7950585021e0818cdd002209f45f3837d0d521ad45268087068a0b2c1ae8375065a0b9415c80a302ee057412842cb82062f9c357808700821c147c8428b8b7a2a42089caaf15360ecc91a40878022040c13e901917ce0df466e804107fe29341b1808716621184089817387a20f4c5a541139f4614747ea81731c3a3bca081c0110206044c2bb921b0226040c02083ff0022293435f828b1be6190448386e9000a0d8c24e8797166245640ca428b80820044081839d074611840208363166200445268103073a0ffc1e8890700420b8c7a483631585044e0088a4d0596044c1428af7120d044e08180110aee0104008836302062cc4089839d06c62cc4145826717723264784862916b50a2e1d0839901d60dbc145844f0a3e1a4c2f8825d11ee0d0a165c01102060e7402083ff0596385c14283a107320df41b182e31662104c330876515863d42209c8cf086a247a1f0cca314e10b2e08180110aee010416583a3955e0d8c08942cb8022040c1ce804105960e8c274836317722d742de8e3716650ece598855715350e8e1658011149a0234081839d0082125c1b18b3107fe11841e88e2f0746099c1d3c5f7187609721d1cd450d7e0e841cc8f1701d61ad41b786a924e60a2c7a4851f05da1a4c43685f0873b15cc5ba43778bee328c1e842cb802215b4081c1030596480a1afc2c31a420afa1a4caaf14ee14f41d942dd8bee2fcc61042cb820615bc0084113955a29bc5cf83770739040e0818283050a09d41338041059600441788b3102260b741a2c34508750b761d38ba71e122d72089c2cb0206099c14282f102260a0c13a801108de10ea089cba707a2474c61d8baa82070d241cc837d0d660dbc00883a10226040c075804105960ffc1af8f0505e22cc4171828b07460b741d3839d130648d21d1c461011a0f4c78b8e2f1f4a0e8c7a443d38896113c59143d1889a113c58443a385da25ba1a4c54f07320df4359836f00220e84089810301d60104165835f1e0a0bc4598834905ba0e9c1459235073b2ab41e8899685170a2c4bc434980820e841cc86b505e22cc41b780eb073a0e8c0c6853906910e8e1e98aa911ba3944544439d85960bc4612435f80220e841cc837d0226040c02083ff05e22cc41af8bbb073a2bdc011439d9faa3df21afc2cb07320bc40208b3106de2eec5dc8ba70c522f5c688828a85e301041b142cba4ba0042147c66f05e109165b38b49132a24520dbc5cb190d06c640b8f7e80b3083c1068ae480ab223c108885e80230104008805502de31fc04e8059100a06c40db8c37050a0a6c27482cb051d06c602a816f013a010402c81b1186e0a1405088050cb2085c00883f905961afc1478df308c20912165c37b1b4a49fc5ee428f848a) (ReplayFast.packedGroup 6 0xedc1bf81ef15a2010c4b68ee10b9631843c141ef86fe1aa42378467117a010c6c98f711dc106460af8011023a11bc5cb415f802200241db83b900821afc48581ef04fa0994006839f07fe1ad435786a906fe0d8c3ff8b3102e606447d38e7d1b7a0e9c0a2848502be3a9a132c01100120ee402086bf07260d8c1328009002207bc13e811907261afc32d41ef83de00440208363121600241db83b90d7e09d41ff8b311b2a06441a185410d9a14dc147825d06820a9213ac0410d7e1bac1bd800d04ea0a0c2fd8115034a142a0f7c011008200241dc839306c61afc0f7826587fe2cc40ca9111075d07be6ca8363023f153c0968ba6821f288c1cf40118012052400881ef021e327413e83b700820e4c08f8529086a119454783010dda28fa114c633177107be0a4801105e2043c0f78c9c844b029c0bb914083df00241dc8041072e0e4c08f810b0a4e07bc1ff8b31032a28fa0f7c43500821afc375888b076631f4455902904ca0b6c95d82bc838b0a7c15e41bf85962e9a0dbc229037d043e0a49275002306dc23081ef021e004413e864903da0e7c535804315a100460db84470082043c00483b9076e0bc400888a7038a0e820dbc1ef0082043c1ff800907720edc178801102920644238846f205208941dc83b704f6150429b819100821afc1a1828f04ba0a941a0827d036e37ac37980170776498c14b4341832a49cc43682c907490a5e3148394836f06546ca81910a8206dc1d183a7073211fc23b8d50838b0714436428f995e05146e14191845206447d342258ab22d720f7c00907720bc41db839b01d636542a78ba7246a2d720e2c39d174630ac576410f80120ee417881ef001a09f4158828304ea099c1bd86eb00820edc35f82250a9e1b346e4846f0bf626e42eb88ab1b260a5c2b08471095607141a582c50f4e027c45480850746132412e886d021e0a3c31c41c587d2201404284c9038a0eea14bc1911146217c415834104523db20dfc81b1146217c0df882a83df00241db837b225a0e6c61f83970dd601041dc82f102921afc6ca84710a6e31f415e81ef045209741e983e30696036c50e837d1c4a05cc9108b7b052e2e8c59184f109510f4e1f483bb073b18a41ce43bb922e23d457641ef9b2a0dec20386eb195e0eec1f1834b01b6287417e837d036e05cc0f743bb9b2a14e440283290f7610140ff836d18da46cc26481730e2e229a122c2290c5a18ac12243af92ca36521d3ce7d1b7a053c77943959246228c5ac874716ed0df632484cd0102008a16ec24900260ce20c8c897089e21f20a4c009076e0ee402081910b7a052432c82b7056a0abc16e837d0af2047448582cf03b90df60dd83870f3627cc78d8e3f1ee63cec018816d05de09242ca42dd81da0b7432c837b001a33c401c805f013a2f742158abb06fa14a46f48bd309910df60508bd90b5e3b0c23942dd874e0dec006803900be49fc594414980120ee40c8804101da00241dc81910b7a064c35f80410e0a05241db837d0f360474485837b24aa003439590c904ce1b9c360884d05ba2e9a0a4c0090772064402080ed008200241db83b9032216f41bd8395001a09f41b185fb1b2605221cac37b0b7a101c1b18149847e19843b28f031bba3ac40a4805580aa206a1bec5bd13e615e40d9c36317f9064600483b7077201040c882b7056a0abc0d9837d0fce0eec485437d8cb20df41cf8d8103ba065c843437d8072017c2bc83630f0e0e520d9c04100120ee41db8191056a06cc1d38cf1075e0e7c35a837d08de008c01e83ac877700f456843af83660e9c67883ff0cb200e41c9805f014222ac10b91c4874f08fc1ff89f30af2004477b8fb111ca4b541dd41b38e0a1afc1bd800d0072017c04e8bdd0366495408e846113e615e41b183ae8367036c04e8a0503650e9674b81451b550e8e4e68baf1b1906460208009077206441d3836307460e4c5d38d91052e0e921ddc6291c390e8e02083ff00120ee41b18b31032a47142eb85e90bce4a0c1cf826704fa0e8c16585f2874f06441d38e2d011d0e9e1bd86eb032200241dc8041076e0eec2a791c50bd2179c1b19283001a099c1e98d91088e0e9a1e9cba311ca39a45c043bb8fee06421d9d28325a1064600483b900820edc1d983ff06c62e9c5988bbb0c5206421d9c00907720edc4f985791bce010438286bf06f649541d9839704fa099c11f857913e60d8c2fd8d9317de08a41dd8896876700241dc80410e0a0edc4f985791bce1afc92a800d073631aa1d7c51d02e63eea1d2c44706c60e865d38d0f17710e7649188f515f90e6e61f8b9687333bcc23f8da086b700f41a4c35b00bd0c06836823b0ba9044e1b189ad06c62ee455f8b011c8a2a0a076c66106c60ffc076401191be2a6c0088112859718ac14bc6291775081655682c9132d06462bc89f31f6105be1b1866101db2cc4145401181e625d2004c0410d7e00440048191052e2b4c312837b05a60d5404f8275040a05bc07642978082004400486bf03220d8c1fc8b3107fe081437f82970c8237cc5e78005032a136c24e86590f2d0a5e020800907f20a5c142801106c62cc462383ff08c205cc7bc4297802200240c8820507320df41d08119052e0d220c8c2cb07360dec1698da500222fa42038041001224cc142826717ce45f41b18625013e05bc1fc85bd0322))) (q (ReplayFast.packedGroup 6 0x3ee44f8427d9a0a09f213dc1051bda4734004806d0ede25dc13d42bf8c564a6a13dc06d024a230c13d84611cc23a0c13e826d089a278a142c5e905090a9600c8df68537141476142978dd240d451d800509c641fc3769106852b0024268428f8656388a145c0090e2507ce19181f2850b0e0444441918aae0642009d2790025041e00f81071bd50a0e3808af884fb20b44a6897b0ab6444a13dca712582444a13ac6d31a0a2f1a122c22909760912132c357097610a2086c10d252d097615f8327200909263588b13075909166c58205a53a0812114c23519f908962118419000a391a10bc46f0045012e0258022840b08d448e8ff483df0d64582406d83aa0414036898d20a61b5c2b1884a83ab26341a840e997c226cc7f180230a5203a20dfc71516262cf20dbc0c9061901b61b1806d0c8e4224884844906b221a20d1c3e90e5d01b6498806d020a155c6518a54832b2f1c369419181f217fa036c3630caa24c40c8806d131a1574532406d80120644498854f06c6041410b806d1946290a036c1a3194629e4468894914b60654036848d08ea12e20d1c8bf126a277c25e9274832324c40828205037e0024498854f020a081435d81b70dd2140c5788bd90bba03ac22b88c909be06340d78be10346327c53e8acb03de193c33a8df50321068e50a8acb03aa068c677867509620722102c2051946291a10bc7030a062bc48178bd90bba2e74464901b035e284c090420589e2328c46a894d242249d20dfc55d194628f20dbc105036e04140df848d19de07bc46784470cad07be651855d14c107562ae89fc837f328c2ae8a56836f328c2ae8a628347285445b8adf117506564ee848d14b6284c6508882832313c458d415f89ce2a1a0a4c3cb0e9104ae2b483e482331acc9324113889e09ba087c35b057903b61028b9e80b335246a840119cb63962006c5630aba2242004c04100120ee400683630022064402c82c506ea2b0a04ac3631601016655f8fd9150500ae02c810f04262432006c00d002200ac2a5400d86f60044076800d050a294a006c01101da023c37f86bf00560dec3758009077201040a4904b0a9e003404a84e70b990036020800907720044076808f0d7e1bac0a4904b0a9e044c095800c82270044076808f0dfe0dec020892a81db00ac00483b70082044c1bd8095014e029411284e109ce046400e80ed0b1505261b18ba682270024008811302570ac4342411380120104008852f00560dec1db86bf0226162c010801d0dd6047c21580a508e5044e7b3822502264a8a08fcbd3254223fa087c85f00b223b2015c37b0dd6004435f810f005609f43a581950f860032015c10f0022485c020836300120ee4047802b0cbe197446b811f0535043e008837b0dd600241db86bf021e04ac13e835d0c860c340068659007e0af430a87690c1e21dc958412b80820dec008810f0cbe2a3400483b70dd61e9c16f9047238a162a087c011214a00ae020801106f600ac238893f0bd2043c089c0a305be439a087ca9f0d09004600483b900820d8c5dd804100120ee41b1810f00220a1408986470255043e087819100820d8c00483b902be1d945d98bb9034626b40a481b3858a44ea0d1c6231f59057e0088285001a041c4f58def06f61bac35f815f119d043e0c88009076e0ee40208363114e24941068bb9021e1d945d985df1f1226b48fa8148832b0b640a4410f80220a14006837b00120edc02081d50bc2233c22489cb005633c4087893e832301041b1800907722c020afc50b1011052613e800d06f6010454683e7013e0d3404d830503a23842095cabf1602453c54141198f4e2a32087c345032e42e491980ed91fe10aa015c2a104b62a32009c1a30151004600483b70772010400885bd06c61984076876506f6004c0068e8b056a09f42fd88a703223772009c041002200241dc80ed06f6004c1b187650cc206ec2de81490b6a0edc1cb81191266101c78e8f031d6200ac6ee8659056e017c7208f77100a44c4145401380120ee400885bd076e01041b1866101da1d941bd810f1bba196415b82b5055e39047bb800d1e3a3cf420380390492004c758805f052a2014145410f8082004400483b901da0dec1db83630eca19842de810f1f8a04ac0d9815f001a3a2c13e85fb114e06466c981451d61057e294839a8257120c7e7410f86c61d9433084791f9d00460a48009076e0ee402086050022196415b82b5055e043c1b1812b001a07741cf83ff166208cc6c08a2300be13943328305007a0c3c0af825d054a21b416482e306ed057e79b8f6b1e320b7471a412b8072017c3c39111127d043e0048011056a0adc1db8659025600340af810f19bd057e020800907720edc00882b7056a0abc1b1812b001a2cc41ff8659073e0dfc6c081970f0e1e1411d813f18f606dc8c18e811d4a050c77d412b808200241dc83b70292004415b82b5055e196401c90270726017c04f809d014220143c3821702560c3437991070ba504ae0c8812b05c20d8c5988a3f127e3614222815f045106465ee8a3f24fd057e12281be8023052435f801102be065413e8191001a0e7c35a86af0d521ffc4bb8460832b05240088c470322057c0088009077201041b1827516620ffc0ca81ef0d9a25820f7c6bf029200440af8191008200241dc827506c62cc41ff819508c2) (q (ReplayFast.packedGroup 6 0x3cac2948f2709ce11e486c8da8800f3cac00381410cb2001c28f8ed70282139c6718ce51b5204fc0a38e631c36074c875864902b6325c0358091087a13747fd81f518d9056e01f81d302b601048184091a1d6024470d4147828e36a209fc0070a3e3b5c2738ce319ca04fc7318147828a054c2828e94827f10d40a08e1b03a643ac2628ffb03ee325c2948b9715020492003c51f1dae05046718ce50a463c9c09f8e95000e02940fc81471b52325c0a28e63008e14a421a8b97205211cc29b85e11732257c23541478a463c9c0a084e71a6d001e09f8e950a3e3b5c0038f2d192e051c6d490271cc5001e2918f270a5a04fc74a804f1c2602cc28f8ed70282139c6718ce50a4e36a40a28e63008e0ca479284150476032c76e81bb0b8e172c75d86f71e5e0354269800703d63ca478f8437064a0bf47d782e0882b139c0a0851f1dae148c793852d027e3a542938da9028a398c1948529082a28a428e44158a5a147c76b8425027e3a5467184e70282148c79385271b52051473183291e4a013c70980b319ca08f40dd81cd0dee3aec06a85391e5e134c0f58f1f064a0bf420a43298652106c202413f8a3e3b5c0fb814109ce04fc38880171cc61504796815300be36a2296c14109ce1702291c4771e61147e2918e950286398c28f8da909ce052c86c8f2c8a47148c73181510a09149e01e916905661702291c1410a3e36a427386028a3f082c02981550a0a490a28ec0090249145625682748a230024093450b88f236a2282c5411e59139e79584e709e33cb4274c4811e61139e79580a119c63394798848508ee36a479380c90182031c21a85391e46384c76b84730a8214dc79786730b76079c74a804f09d20c5418b83111e4a3ccc78f861307b2139a274cf2b09a6018405586310b1e12b4258857b20023ca2273c31520f63c9226fc47f1e61136e2438f3089a321cc10888108957315c62a86f688b3317412644559f52076a20cc61b09ca305a1e9c591256e46e21ccc41910b905260a08148846708cc3ba8bfb01b60a048dc423384660f4c041864705020be41cc8a6b02023b6a1e9c4550bc64272119c2330042007c1cfc01b160d08ce00482810466007404186471eb20e7c5358be1034a0eca119c0830c8e132c1e98f590466127c55e845904f2008c1028b6b1d82076a119c2330446191c35d8797179e172434c827923c50f4e1e9839f128e093435d84ab0e0a3fac2c8918a895709342c88399073e251c255918b073e020c35d81a70a221a640ed81fb01ba1b2c55e80cb0d6e17e46ae43d381c60f4c8f344bd8dd6431483b42df85360f8c16f8fae897705fc11f43b58912165a083c28906f606947db83b5020d12e616c82588403080420844a98de601dc8e88af48403082c100449d906a0a7441e446b8a52427a1bac52308cd00461ba801088bb006488c44458d9e09141e2401394fe004c53640978af2025a220c5bd1cf10dde1bb8936887f3f7c369443b847e393a215c5010ace1b2c435848b08ae360a146c5e1153a01b213cc28d04f2008a211c1dd03b2036c84d441991d6083c5928ae2882b023c17044139b6636e42c08d96880f1a8c1f343d38d56452a18cc64f06310eee13683ba87970ffc00243bb801226fa1dcc3db07090ede1ed8c1880bb251c02e90930ccd0e5e0ee839703b50ece82a83e2875f005c6b643a79ca6368c0a28e8e874b196484d90270fdd0e8e0ee81db03ea421a1d0c73b14490e7e1ac82811ab90e7618886ac87370b645db439985f2008c14691b8872f07d406543959d260c12114c22915790e4e2b992b31fc62462045d159011641d4161436b97722b0c1b58bb286ff18fc456845d0b22008a1bec435256d042e085882686ef25e407c88ae86eb002c72d82ef1ccd0d6e45780f110550d5e4f9857902e6118410f8fba86a7377c5004351931e20ac10788ae868b046c45e83ac82cf240c0b34343969e008a1a0c04505210c061b6900522e10bc616c912885bf1ad42ee42dd99322852164c07f1c090a7612283628453020c5fd822903b109f60d283e6848b0024009c105002506560d2810103ad004e00981910fba065211ad06700bd08a606d909e8027004c0cac6d70da61b140ca4205a13e1332009c191002608140418649046a211c8569088840b1b5c2ab89f11a0a25ea100c5c30e71004e00986d704020644829800c8403328c5c5401380261f740c840138026211c3f1401385be17b432581910e06004c3d6829d2202436c84680051462081c83e82448027064416e81910e06436c13e836506a608a4100846b0026081213ed27b04f9080610087c0840b08a410281b884fb09f416442df9bda0bc216ecebf025906562ae8a6883230d8c0828009032a0b7c65186c3032a0b74651819085bb0b7465188c7108e3ee440642f1832a328c17842dd85ba06520c8c19114a90bc6682894c85bf253c36b8a21216d09d61b1810504ea01b41f04275820a24c413a82df04ea24c42ae844d05c7343c5c642df8aba2c6a165c867089621d213dc565104509d6004827b00da09d416586cf12ee16f2165c27b00da09d416582df0c5a2d2448a8c5314d90b7e3168a06859718ac13ac06d239a25dc03683e100da0b2c13a884705bb341485b897b01f222c213ac8470012282c13a893885970b2c00488c3216d0b2e00482c9907e) (ReplayFast.packedGroup 6 0x1c0407b85b109420d1c93340e181021904070817d02d506b635d8c8c82fb1ba40d486f70d4617ea0b5c1af02fa038404086e90c82321c0d680fd068e05ac12a8e3a82fb02040be41af81021ba43208c8701ee05f20d6c6e9196d066e37b86a3069505f6320913281c305f4040864101c244cc0d484072179061e1dd8a6e82fb03843748641190e03dc2c6816b880e1bda0aec921142a329c5aa40e18c8203840ae86e90b1a1bdc35f80f682bb020407086410942057471d849f0d160cc4131826100321ba42d88d73018a471440482f482bb1ba448940e18c821ba437b864109961a8449d80810c820a6483140818c82057407081ad01020d740b5830d060e01ec3ea868682d7038432086e901021bdc0ae816b05fe132a0b5c35d0d461904184834b00f61cd4341408181c206b40be808102d606bc0c3819b11b6026c0e0859104f107060c380e1035a066c374919f11b6026c38082670c82131c2238363174e30ec5dc419d93da0d4a0cdc0e10f25061e070817d035a01ec16b8793015105ae20686b522c249aa070c15d0c821ba42c6849f01c205ac0c386f682d71a8c1ae8ff107c60f9c60f807b02d5061e1ae80e109421904749830d0a5602046ff40e182ba128424f858d0c82007400b8383230e3fc41f38c1f11b601ec18682f501c21c0493440e1802e1ba465b80e082bb057489384010a1e05f4040834282fb1904265416b8c820c2418682f505b2346a0aec00901ed051e1e48308827b20f496d40f381e603c44d841398cb2108a05fc215017e1712097c2d707f60de2091c22d010607641de83591aaa33aa07fc08308aa2daa07ec02100360a42070ccbb2319033e0fc9138817b25a416e409196623b8a042c09f065623a2003cf2b1e62001c2428da8800f3cac2788f2b000e3b5c16785231e4d00de1ee911c800f02440f38f2b0b76001c05e81871c2603f479384e7010a12b412781bb04321d5487e80430112166410580371e52033c7318ce5086a048c23288ff1ad2075c0f581fd01c22f840748279073502160c38e131e560214027804d1d2a36a432c816b09e102160488f2b0b7602f401b8f2909ae079c03380cf1cc6001c07f91a30b2644dc0dd81bd1d7603f47938f2b017a00dc794809109ae079c03380cf1cc6001c21a80851a9a3a52042c4e7030e384c07e8f270086021417380e121861e2c011919b078e0f7412391971e3d03fe0c38e1301fa3c9c02180911e5616ec05e80371e52135c0f380cf000e139c6718ce5061e03fc74a81391e660c5c18e8f231e3e04bc3d9866b037613dc2c18218827310d438784e50d9a1834054875f0a8215145cc86b7027a38045f08257070903fe0c38e1301fa3c9c0488f2b0b7602f40f3800701fe3c8c09c90fd0eaa086410e81bb0f660c6c2074139819e2bac731412f861e061c70980fd1e4e010c2738ce319ca0c8c18e8f251e3e318c17d84c5083a0db207fc0cf1cc6024479585bb017a00dc79484d701fe13dc097878e81ff033c73180d101223cac2dd80bd03ce001c19e821d0eaa43f47ee40fd8a463caa048c0911e5a3cbc10584db1b52061c70980cf02ba1962048c5391e5d00de07f8ed7006e061c709403781fe3b5c0ce8f2f03ce05f479580ff1dae067479785bb09a6051c05e84c3095a024479381c3000e139c6718ce5043a102409c878d08f213dc6d4866b006e19640cd856f01f9067629c81c282fb070c29c80ff1dae3cac05e80911e4e001c79781e70b76051c10c81bb0f2a142a0a3c1390ea103fe79580911e4e070c23c8da902fa03fa09cc1c321c614e409c8f2e81ff03fc32c8e1281ff051c0e185411d2a14e479784dd01223c9c0678e6301fe070475d8f2b096a06720e1cf2b1e5a11d40488f26833b134c11d4187819e398c0e180fe827f0bbc18b866f00dd03fe07f813e82bb15240c340ff9e56057405980cf1cc600bc00385390a823cbc74a813901a21cfc8a387b70e6201c407f8f27095a144c01e872c82bb3cac6d484791e4e02cc04885391e523cbc3bb872721fa04e60678e63000e15040ce412fa1fa2baa048c0910a7204fa048cbd3086e033c731800709ce3cbc0ae8ebb05a604bc25684bf098200f47958e1300be00bc0e080b30e5201c42338727256a43f409c809082bb18ec5e984dd086e033c25684bf09823cac70980b309a608ec74a854102ba038451b803d256a119a11dc061019e398c00384e701a207c43838fff061e1cfc7f691470f4a3b5a097cda90476033c7318029000e3aec16984ad09823cac0ae8e1301663a540e0812f00e10b4e4719000847714e426d8f2c83ef1be466541eb95d63a520cec51b1d29048e25684b108c6010c7094045824a048c02282d2819f3cac27884e7019d05767958da9090614120a3c0b31e5504be391870a8203036401c815d0a21033e86c8da9019e137c79340cf808e01ac6718ce50e1210d423184ad025e3aec0808147003a033c06e80d91d2a06742f08f3e833b07a421a800717a611cc59a870f1e52029c2678f2f0e16160439f90d50936067424c83c705ca339a0a3c0090251040627381470202180c6d48f31090a3caa0a3c06b008e1c2421a802306fa07b2097c06b008e1c2406d8651086a118c322812f03a24ad4900412f808e1c2421a84630c8a0024097406b80d604fe79684e91e5502463858e9480d7))))) (q (q (q (ReplayFast.packedGroup 6 0x4224084846d1d2501ae1c282e50146047c0dc405186ba01b408481a70c8604740e8818d0612255c14186ff0df201443dc80f705a50146036864303a204241788309034e255c14182e720a61be415286ff0dda255c08d8109004604740e681d11b26063435e82d307be16747b3806b00a234942e0405186c60a94335805106463a8c77883a9015d0c8e1b18bb3054a181c77782a522ce02be51a88490426299a028c0511d3638847bd8f5d1dc63e0c0f18061015e0c4c26c909085a70d8c16289a085071eb414a8004834f1af4785870106c23424169406d8a020eb421a806c82cf0b3c02f80c103b901b60b38501075a166c64e9053034e0d64141846501c60a043238d9322b601b402a81cf043e229c17ec059074d0a0e0b3828306b214041d6807d1b6e00f417e41a782ce0d6428089030106192414182f10046069c67590f704990a0e0b385010d7a1bac0d282830c92240c0418bfb0b3e1d9c1784283834a1bac0b38c9d0a021af4141807d012e008c323827905b2004c20e830685070774105859b193a059c14185010916153c4988b93043e17120b3c501075a166c64e90531b260a941b19015065a1bac198816708ca025c6db839703ba0c34321821f0646229a0b3cc9d20a61404324808302ce0e5c178432d86c6166c82982a5193a0ffc5988d2b06620cb4324808317f60e5c85a90d119d50cc62cd8c9d1c8e038c382432d87fe166c82982a50a020eb40dd82e708ca025c01e8e2110c61352015c02b03222392195c2a5135d0ca69288d6924b10c8e2458bad059e2f0a178d1a906190b4e859919c81230ffc04841b780462f848b041ab8e02495a067cd3f056a064a05bc2b10611025e93e83ac80ab19640db805e80730e2c501402b80560152009c2f1011d0046157801100260ab4380842f018e10a419981f91379004e0088039055a0abc00482a917da004c15080b7119e0f9404b82f7093a39dc738847b1cf1025e1f288cf17da033c04b81390939025e1f28096819f06ac06784290cb2060a0d5c0c7157a088405492bf0cb2017c0ed801713ce42ca05bc03d0c16196401c8011053e0ab4157801323f20c8c1548d8f007a488c2654013802200e415682af00120aa45f6829f00263a440d581bb05ee0c8c16986f31abe494c0ed8c05065202dc1ab43298812091403685531ec23c4c714839d1e850b4e19182f71d22363c16982450aa639dc72a882512e224ba169c2f717da363c1ab41ab855200441698d8f04ea0ab4157800900720a7c0098e9117da06ac191849d027a39ac73b8e5d05de20820d5c2a90022363c14f8039055e00245f6870303560c966208c430ded0b4e15482ad055e002401c8011053e004c8fc80c70c9602de69b88ce802702dc009832305ee02dc5828bed020a0d5a009cb0517da44d43ca8d5f23f20c1419180c703f2340424e91391cd6057c73d866f1432327c00940b7960a2fb473c80b703570c8c24e40b79f362fb417b832313e5004615682a91fae004432c830480230c940d5801900720abc00482a917da004412280b704ea0bdc1698a111eb502de1948a37048a2fb4220849d0b7a0bdc2a98f9a80230c940d580191fae00e415682af00120aa45f6840900220ca432c85bd016e1102194c7010c820d22008c3251fae00e415682af00120aa45f684091d22004405b82d30b7902de05b8e2b1eca3d1462c882b126e0c44078862e85a706ac00c82af0c16256a008c0111b4e0b4a192c1ab00320ab415788ad0c1647e20d5c2ad055e0aa45f6923f054610a46af87e1013e1c0c02f803d07ea06ac7ad432387ca00f49144039855a0abc81391f9055247b4191824505520abc1568009204e10bc01c870306520c9414c8138864b409c15682af00120aa4217870300720c8c12282a90cb20c92194c1250cb20a64192ca111ca90c8e00480eb17da0c868868a1a863b344c501403981d62fb49168039063a0a6409c8742863b09144cc431b86421774718848a85ff118423380431bc903ce41780f3118e03d445942fd860a0cb415e42f58e722aaa179c621132d011606d877f039a0112170c4d110a90b7637c90a685a7250c122894a854b00241e2429993ca01b20a2c1451d55070e0e192aa852b1ba425e428588720dd2131c0e50771047e35e811e84c317848a241e983d2437a12ac2730509007600e82a4849f07fc1db42478c320a520d5c1ab13e5047e374811e84770d648848281077d08760a28eac843331dc18542158a06103425f88c883fb20ac49b80f512f107ae47088b4830f061c4a541e781e224320e1c03f162d05f632c902703b105ae364857082bb42ec49640e187ea0fdc2f192b6818b38e424740818dfe18fc34589a505620acc0c78cb680eb178c1f8403f81c2020437f808f018a19040b5807520c6038437f816b010205f401f8009011e0dfc37f80f700360d1c37c870106c60064605836f09122e4c0d783e906f20b141b18ba70f3a05720d7c363124a4144580407580ea0bd20b5c00902d500fe00480c515b205ac01f82f482d70314320816b098d031632081af1e8e03840d780810dfe023c0be86f10c82132c83180c50d0a34940e183811409070e040817d038310d401141af801202040708701093e12840b580f70032012401e8347035e3b541bc41af840e101454f90f882fb0074179416b81c2) (q (ReplayFast.packedGroup 6 0x1404787d300c6019403383d4800b001401b805080cf1f6c3e983eb0fa10016002803700ce40d424a84ca80cf1bac0394037806e08cc03380650ff61e744004073a3ce01ca01bc7f30dd2479c01b407390061fcc3d187de80a31fb4031806700ca16244c087d2800b001437c87f3010600de3ef87a31005001635c800500a21bda002c06700c2019437586e90cfa001460780731835001633e8a4f0dd21bac041910b006e0b9400280a7094d01ee70d85d480e743dc14a406d836a19f2035cd65100d01460048000808700243e440338c56378a008c367028200444ad87e107fa00cc6f68685011e08f489c8d250c2e0b02019c011028200cc11c895b06ce33842499061066a1aa42e0900d00323d9a019c141002208e44ff80810fc20ff44ad83670e0237b48d68685011600cc092849d1cf239d413281050cba13840af83351ce60b3c6178a45193e2782019c3671bda08e44ff8081193a11743018341058500be35e857913e634d2008c01106ce1c040a0802f0d064b3c600402f80220d9c380865f18021a2a008c3351bda00bc90983670812050432c80430022359c4ad4011828219646f6802f24260d9c380840916e20aec0088033020a0bcc669862101d900ce0a08f651c563d1466d80b10ef6451c78a8033132e1ef40b68937095a06ec078844d1cf237347c64043976604147b28e2b1e8a336c18880b112aa266c3be877b059a45348a38339000e0aa4019cf150f7a05b40dd8514805f096c1d0402d85ea280a015c02b0aca1d3493a8b510102111c1b18b3316f62eec27c8bb8805749d42b28b51005643948b6803280572d4481a800300462d4464e802f005a16b4765856513860a6c93482df0b5601ec015864906c62cc41288043251e0a94301806a80871b344e18c9d0a021af44af8b991c4a01b2016c02324ea159414d800316a2327428085cf02b6153401686cd096605dc088816e805f008c32484ca80571bac1e54023805e48dc017802b204e03ac011800324ea08fc2b4811702e22f6419081912002316c257855d162100ae01780eb00560a9408b8363064100ae0179237005500ce35e8a8515a60f2a015c033005e008c0019275005615a45ec9001008612bc027c8f3159a084458c4043822e49d40758003032209d47ab88b8806700bc77492371dca11dc777402f8046000c64e8a370ad20a940158003193a15a411f82e70a8214e431d8ee71d1a3bb40f88e4f01a2013c703802f00663ba405983ed09620c3c039872721fa3ffc09b8043247a0c7a021c3ef159d00ce1388e4f1dd23bb47038eb301a63b9a016cdd10a99008e00187950046386c0198043246e49d40164043804648dc585403380061e541528569246e3652011c0230e520a92011cc9d00061e540118569031604aa011c795047e008c016c02b0a0d008e864872b00860702001c0330006076c0418501075a075c464885b005a0144112802280a300b40f780030a0200cc0ed8083004500b62808003075a00cc0ed808320a6122c1a2816700a20a940c783310047405404b4003815e000c82980330a020d14016805100460a941b188a707fe2cc47bf8daf0362055409980908047140400183cf086a140401983450212000c01183cf023604cc066411b8a0200cc1a281090006008c1e7811b044203363ba80cc8237140401983450212000c01183cf02362bec4f3821501060d3c178411b8a0200cc1a281090006008c1e7811d0c02046a08ec50100660d14084800300460f3c80f811b849a033617c872a815f1404001810900660d140db85010e4101ae7bf8daf090e3e02001d053006614041a2852900d6000c0d58051005a0caa035c529157a01ac084850100660d140db80510aca262410f8529021211bc33087651f9e16f4323928880d701ac05783fe80d701ac057c003006608c42808345023a042435e853f23f6008c59c825f202101b628086bd0d9a47141c28257253d01ae2949053006614041a2802d00a20a941b18b311ef236bc23c8f7c805b409c02f80c103b1000e01990530a0201ac294806b02fa086c0f286e90376150429c9035067e082400181e90e9e0b1c016843280d71ba43529035000a41f48aa86030a9a0a5c39a8e4280a3014437685b880a321ac829859b0a021b2c21a810920ae00cc1a286bd004606dc59c8c7716d60574130842a8067140435e806d023604240e881cd00661b2c4358c33086a0ca40118b390de60862019c06d023a0744084811b20a6140435e806b00661b344558051212e063c8e280cd070a095c63b87ff0616191c8b783590c760d8c2578b3280a301b40e881cd00d6046c0848033115601441b180af023e1bac5988d2a823f01b408d810911561b3408e81d10a021af48e280cd070a095c91540cd823611bc5f040afa2ae0ffc1ed91c480a3109c8fc8146806701ac028806d039a074408d90531b260b9c33080af019a425c58285bd1f3e3a847158f651dde3e346448f97009e078c18b8032819b02bc03589ae815f01b408d80af17a610d41268464815f01b4084864708ae09e4954406ba0a60a9403681d106b204740e6810900d60e5418480210dde1bcc2168263086a140435e9073079d01ae82982a500da07441ac811d039a04241e4842d0de642241788e93056a11bc03581a105ae02bc06680a8815f01b482982a503a2) (ReplayFast.packedGroup 6 0xba468640c980923f5c02b802f019227dc02486f5060e035c6918cd91a1a047c5e98d7f05a2358206bc6bb0d7204144cf408580ae00bc16140638d761ae435f808515d9015e1538253009200bc35186f10d72400c91f8f6717960d8c0318056819303241538bde819301245fa81050d721aec0178bdb17d619cc5d186bf0dea2f443ac853a8093032402480d70c2e35ac6bf80fd19b20a9c69e40fd8ce20c5c35d86bd08f235642309225095a440c61140d780922fd2064c049005e348a024c02f00922f6c2428d188093012433786730c2e35ba024c049019102ae66882a71a61012635d86bd00b612146ab87090c2e118491280491ade12b460e80ab19a1032635d86bd17d619cc02d8be508c248943848617095a2ef40248bf917a202ae18b910280cb00bc0328c11180e0ba460640978d7a269c8e0408b805e0af2042c26d13a5018e35c876480b711fc23b8bea80af2cc46a9402f805e046c080847100ae2a9408080630d3e065c49f402f80ae0d9435c82b71a7a016c3018085005e1964867405b8d761af402d87091a6211dc69640858d761bc435c86bd0dea1afc092815680c70d9c02bc1010c0a0cec34d86b90d42015c1aa836908e202a40ef806305560adc386846f0282385409d8363011615340bf8179012e05246798c791af2021204bc6b9179a2fac5e28bf117aa16ec042c135081e2b92031c3630202015c1ae836906aa11c4054808519920cec09586b90d7e018c3cc408580ae0d7435d86bd0d7e0acc07e918d135d018e35c86050d761af403180ab010a050470a813b18ce103c2278983026a09bc65f851901ae00d40c3826b07121a3c27e8096810b1ae404288a681571ae435e9180810b1aec37886bd0dea1afc07a844f064a476c69640638d721afc50d405780ae0404276806306da032405590050d3e1bc437a811705561c3449f81411d9219340428cb91ad62fd40a3848319ae35d438c854102f2438c63c8aeb0955021635c86bf010a04a414e853b171e46542a8811282531aec35c86bd1746089c96240858d761ae4314862d15da265c5c084f50cf1018e34f869b0109015e37886b900c604a40fc820700ae0a942e9802e80af040403186f10252081c101846f0d361a842a681ff03f2077c35d86bd0dea385402b815d02b634c41928477026d056e10381ff03f21aec35c80eb202e34e46548c8b02b634c20aec1410d761ae415b87cd02f205245e48beb179a2fc45e0815b8b7606f4486862b120905262428cb1189a1b8c637405782821bc437a8cb9193631e43858d3d204a0adc0bc871f17ea015c2554137972e34b2094c34d0809018e03181010d3e0aac49f8471032e3892045c10108e21aec35e8c5f0a7236545cb818480c7040469482e70d3a1bc435c86f506c62cc40cd82fb182a04a40958063026e2f7c35d86b90d7a022c01784ad029104de34f869b055a1062094c6b90d7a2d72031c6bb0de21ae435e86f50d7e113c6968461075e04dc0948063064a15b441e41378d461bd456490350995021605380848203056c08081370d7219843b28d7e82b7473409bc101023b1aec35c85bc8203040409b80c90e79040609b82b7023a04020abc49d0649047669e86bb057d040608e8137056e0acc1b380a50d722ecc1ae86bb0d7233240038d3d0c0e350469881870202319c1d48d290dca1eec69c8ca907ae16ec3108b8082031af4080854100c5051e66c82b11a7904de1b386b906c62ecc286812b0c42047a095c6bb0d722e9a08fcbf51ad61c3c23c8d58823b0ab408dc2ab022f2f7c69e84851a610056125801480e701cc501411186e60e3469790d301d60634133908b1766363c4678645119503fe224910903662eca07bc2c905210056299801481db079c50140db843a375a069c5e10e5a0fda068d18d05fd033631f80cd0df233347a586ab13a1033637c8b70817f11244b940b3807e16cc07b40b18d6a2f7203ac45700e902be1fb8653091d000600081f2812f00041d840918002078200ac0010029018e0318d348117118410f81731f0d02063368aaa80e713d429a406d99961bcc6c7406b889e32fa033c01320b500ce035803300cd01ae0358b7b006700cc8f9406b910e0004365800913f200cc3f58cff18122b745b1821300d6159c59b80f502ae47ac82c80bf12a236b40f8831509d614c2035c6cb19fe2b746048b63042600cc6408e6916f100ce01988870ac6157c5bd8c0916c500ce0198067a4162dea019c03316d2153c2ab855d166e2d8c14c89c304ee0e4a019c54f0bda00cc44384910ac6157c59b8b7b16c61bec0b5927524b217342298b348067019c2a783c3092e323c5b78b790c3a019c2a783c3092e00cc5b78b3719ea111c3b14067853a2dea019c06700662dea033c067001227e2033ca5d193e03d4905888680cb019417682ef19f1019666082eb1989018e4058c408073280c414803880c34574428405181d603fa021c95323fd001606d846a8003000400280010d8a1f42002c1050da60006028806100d61f6c3d087f3070e010c002806d000243b2030c0050f61014600487ca8087014403587d9000a1ebc03180610392071c3d080eb041a1fc43d48ce90085014600287af00d61f6403180610fd21e843f881c901d6268c64e87e480871f943eb8042800b201c0358c09000900de07a8b42800b))) (q (ReplayFast.packedGroup 6 0xdc40c3403f82ea327c0c0400d801a047401f8009013500fe0068ded017e008a006c0690c86454408e8ded04ce0024006806907d205bc05f803f009e06340d4803300d706248ee8190809f0f9c1b7838b02d1010e1c1827c807f089c027903f00d50036004803f023a010c0068775049e072a006c11d07d20032034c35d00d101ae0618b42801b00fc0198ded017e026c11381af14062d0c006806a835f089c8e380c395ae41440b8406987ba047402183e91bda01a43ba80c280d3064405f8227089a05bc08e81af00d227640c541af8c8625f4186404f809e067620881e0818706bc0c5404386ba06740fc8ded0c8608ac12080c306120b140b780bf0086089a115c22b066e1a12115c19d03f237b411582431bda2012115cded02ee08aa0e5c0b30499067637f8de0813702fc001816f044e026c11b81c30042067204dcac700d2026c5858d91207603ac0e581788137111c61d826706ba176c3428871013508de32184ca801b00348e14227801a2e9a091c00d02450446006811081ff003407f40ed801a03b2112c00d114d013e006804e8443003418e421f801a0dda10ec00d17650866006836a842b00341e84211801a0d42104c00d0a750816006835a840700341ab41ff801a087a0b9c00d02e507f60068ab883e7003441e41f1801a285a0f7c00d0ec907a600687c683cf003458441e5801a29120f1c00d13c107860068acc83ab003459741d1801a23ca0e4c00d1245071e00689c6838300344df41bd801a27ba0dac00d12f106ce00689a8836300344c741ab801a258a0d3c00d1359066e0068b8e832f00345dd4191801a2cca0c7c00d157d062e0068b92831300345ae4187801a28b20c2c00d15310606006894a82fb003453f417b801a23720bcc00d124905d6006893682e3003447d416f801a2ee20b6c757015105ae0068a8282d3003450d415f8d3200ca0aec5030065003600681d482b7105c0194159834a08120abc4010065052680e8032828f0bdc29c90da827b387c869413b9a9e00ca091c13b024644fc5ae413b8012286a091c123124904de7c58f850b023b1209ad1d9057a0a1408d412b9b3216046e24051a1a61ce41338050805f00bc8fd4129805e372208fc02f0b3904760178ad2823700bc1454117805e3f0a089c02f1c11043e0178246820b00bc92a4101805e37ca06bc02f0b45033e01786e6819300bc4b240c1805e3faa055c02f0e6d0266017895e812f00bc63a408b805e4662042c02f1ff1018e017876680b700bc37b403b805e1ada006c05b0076003202dc10506c6021401d805b04ce002403183bd254a3e5c21f80728077016c031827700c6016c045803b0726016c04582b3056a1dcc6b38363005e1c0c8fc84271a2a41ea045c097011600360068930812f49d4017805b0116041406783630e06018c1438b65001217e464e88d90a8e43d2045c36300c6016c0458457077a062495b408b8ad2365202dc05b00c502161b1865500c501960178db70515018e1b18245020a0f8202dc105051a473202bc26d177d014e017924c80930024505403d8492178c2f2845f1df100be02d803d00921a7c34d802f055e186a017c085007a00bc37886f50d0e1aec35c86bd0b7a2f4c6bf8d231ad635642638671046d00f602d80490de21bd4045818102ea00f462884ab08f60214624403d8116016c02480570dea00bc029830d055e030417381690302050401e869b0d42202c65a8d1d18e633b404c8d4b0e6a153202bc2b50091014e024805b011605d40c0803d00a600bc35d86b900ae018c4058d75168221b2031c6f1186231442ea809680af00f4024805b011605d402b915903ae0ef4029802f00ca30c461e8c2d00c60ba42058c3912ae3112032c03d0092016c045817500ae45640eb83bd0302014c9138063101600bc68e80c905d2255c68340578092016c0458175030200f402981dd0156019406b80571016335202bc04900b6022c0ba803d03ba014c02b818101561ae435f826d077a23044e98bff12ae202c06440d7805e30c461e82ef001502ae02486bb0d721af435f899712f20ddc22791b11891022e01e805300b6012401786bb0de21ae435e86f50d7e0ad432c8139061a20f4045813d186230f417782af015612ac087886c807b014c02d8049005e1ae435e86f50d7e031c0bd82b5204e017c32c8019007a0c3405581fd208a0192055c6f5005e0c3435d86f10d7212ac6188c3d1892002c2f782ef132d014e02d80490156082c0bd86bd0092014c35d86bf088a035c5a68899141603f607a815881af1aec35e86bf088a4b02064c02f1a9634742058cb481570414055880b00b6012406481811ae9032602486bd0d7e04e446140ab80b6012437886f5015605d408284aa8157012401786f10d7a1bd435f8659056a04e428a808b187a002c61882af095630d431683132205022e02486bd0d7e05d4092408580921aec35e91b080b7012435d86bd1a6234f423b91b11a590126024802f16810126024802f057a1aec35e805b010a2f9421a918c810b016c5f5847717e9016e042808b1aae016c6b5408b8d761af4024802f23b21c22042c8410092022a02bc6bb0d721af45048b4a8093012401780571a3202ac04282e91fae340a042c02f0092015c6b58085054e1bd43ac80d680af012402b80c91fae04740178d2319b2) (q (ReplayFast.packedGroup 6 0x1de131816880eb0a9411f903b1dd101ae1ff85251ef9016e74e8f93029a052c6da90271dd1014e0f78218805b166c029886b246e14042b385dd05360f3c365805b0012417c0298bed005a153484291550e220484051809d014a000c4d9836d00be3fdc5518065038900b62b3829b0a021774365805b20be014c2718b35209a1bb401680031366497c032829f127e0a3c332402d8ace0a6c035805b0b3214042ee800901d62fb418d802d040e49a2016cfaf005a01d44ba88df0abe41a203ac23f20763bdc77d84811de901ae365857080c7373c2c08dd480b71b2c125405380a6482c21540538d96159c92785e108de1bcc37680af0b3500f607884ef01d900860bd80f90309003e0078021031213ec00c816f02d600240b48b5f06e2099c36380e8804300640108267001a123c359803c8043002401081688033003400c808e80871a5450c402b95b6089200dc62912d1006600c800d04b2089a00cc227001a04b42a780430352003c01586f300321ad41bd8033046e47f400d91df00f63214879401983520f8c1f38c0b065e00648ef807b03b2235c0f085cc8087014c08e8043001a089c096805304da153c1c88bbf01d6145c51b81e680a705bc113800d025a010c246879d00a60bb43da40538bb617cc23d8c3a808700340d3402b82ba052411b83cf03c226da010cb5f02d5003e0d4800d001e1ac435986a7012d003e009800f035e041a007c01300421bac042805b001a003c01984b70b92076486e802b07ce02a45f0809f04560222015c093209208ac60f8fae801f004c010800d0d6a061c1f385fb1816129416d84b92092235c11381d9001e0fc2010c1e10475004e047800d82de004c00681470042255c0d481a1031a1f14675802b00d500860068147005600841a582c500ea089c00981a9008605bc0c68fe90bb618f4244824d0321008600981a90042010e27d818880430dec0b4801307be0dbc0d4818d02de0e2c7f4826716d60642009c00d00ea089c009802106f242041f182c505b20e0c0b785db00c61924041877503b608bc2668b07184e427a010c00d0042010c02985c90ee9010e006802100ee01d4113816f0bb6004c0588043058a018a03bc207028e01f4857807717b902c6375800d0226004c0db846f038605ba010c00d028e00ac010407787b21f141824021804200340a380770c92020c3ba800903b608bc87984cd117a49a203bc3e9001a051c03b820b016202cc2088ad68167003403a8147044e11440ce40b1801a051c03b822f002601d40bb82a50472118409b4077804200340a390dd03ae2f74934837b0ed643ca031cc9103210086009800d028e01d40528223202e1dd486e8021094606dc0ca8109054a11a40b981368043003486e87750026051c375811300ea008400f802b042e05cc23085bd04723b42009c00d028e018c0ec8223002602c411b4063801a01f403b802303c2018c0e5816c80c700340a3807d0046081c009826524d1008e0af8033030e06da009c63b001a002406f400d80ea089c009819100c600340b785db01661234346818d02de000c01140b380c601d411381a9017d018e0098191031601d4113819700c602cc0c08003046e08541da40b38026065c0c5816f0322123403a82270322165c001821480c706a40c6801302de000c0354023a3ba0622009c083020a02cc3828009025e004c0ee8003010619240918158802702cc0828705025e069432480230dd6107c031801319d635741ef8abd0d9a033a097c083020a1dd40978231033e107c22c86d080471bac01181a902c206443248083020a02cc3ba81db0e0a0024116841f00c6000c1f191851ab9058601181a9043a01d411380bf032e06fc0f7898a817f00341bc83e3058a1ad40b79125046d008e0b7821d00ea089c01181910c9202cc18c8196804701d411384ad091a02fc6f68023043a17640c484fb001205a40b0816a817f089c10e85d903de18da03ac44900ea02fc0b78233038708740f78c95032102a6313837880eb02fc03a86eb0352070c6b48705039607842e490dd03b201dc05482d700860f9c32886b5070208dc897909c80eb09e4140835900e909e614083590cfd06fe0cb84f3031503a66c7821c80eb191c186807d060e0b6437587ad037e01d4074424f849e3e3a0e1c1a9020e057c01986b10886191c0db8279117a0fc2083c1a902b502ce02986f9001a004c059810705122c1a059c0530df20034009824d0166070c1c1839e81bf014c04181a903b61dd411785c90066037c55e42758aaa35ea046c08d24a60222138c48d02dd09960c3823684c3112c706404f809e0e320e8c3c104c20744131cc9f02d509861e080c284bf296416541d18782051c00481d104b705a407c817883a340240c440f183c603c40e842579bb6371c6ce42539c4e3d7c1778f1084a33a740a18ee8849f3e542c08ec6849715d4903424991ca18a41cc424784ee0712102cded004500fe0ba8205007d091661d816e82af16640ab4241843a1884113423d8302055a11dc181006508e62bd84a6837315ec0dc4033886200ca11bc40d006508ae250803283c3169c01941cb8b5200ca0d7c5a5006506a60d48032830f143c01941818a1200ca09fc6e9006503fe11d80fe806300c409f40118012004208ec00903c5030e004816880d300bc239404f86e6) (ReplayFast.packedGroup 6 0x1dcc7884065875218d4609405989ea259a029c00b00a61be40668b8300b218845c486c900122ec444880031686113c03140598006002c02c8053019a2e0c0048a030df229a48b9808b1321018e5a180210ab2148202cc02b0016014c0668b831686113c004808707fe3e047d383c323b622440108e8080a70024001805917222d0c0318053088e473c1198645132233ec5c4862300562e445738fad0c9e2e32029c00b1686280c706805280c72d0c5c88b83089e18a417140599406243c001803d001603e46bd855900a7482c4484051801600ac1fc843a809f482c00540439812002a01ec00b241600244f888c3193e2952008c02b1076004201bc2dd001500d623c80fc805b113c858401d83da0072015cd650015008601b8a028037064c10d8477058d004e009801b004200ac23f80631b3500ae7da85811d9d008624284770255006e00d848508ee372a00dcdd508fe3ef2009c2571da211e401e4011801208fc1cc81251c9d003e23f8520801b073411f400b8006030c005802d031d002e0058011001a063c00880510022003c3358043028e004c113835905ce10243148203003605cc23081ff0cf60ef4116826b1a1e3bf405d81650346109a009c043001e03fc0b74011808607440088013031100460b78021001e19ac00881110109004e0c5801100260e1c01585e1004232ac11280430aa216fc2cc8d7b01d600d41438277009e0fdc2238d77027e057c95b8385023d013e11683bd0de6191404681dc806b08b41de8d8f119e19148fc81dd021a0c0a015c00f0cd6014a010c013031d0046008801b801e006c113401180860744113826d001e06d402c81b0801f010c0cb8ded0042004400980c3001e06d40c290d304da1954113400f8186003c0cb8011008603d401540118012010c0088035001f00240b48197008637b4007804e806b0ef40f9402183a2010a008c065006a004401080c280cb065c0218ded001d00460218197002200aa01ac19700860044112865500ca00d43b78227089e002402181971bda46d44b7826d048901960cb80431bda003c56d8009044e06f40da8171030a0e3c0b74035832e010c00882250caa089c2278ded15b600241b38521043e09bc28c803504da09a4347869709fa13fc0f4809105761cfc1498131038101662a88041889e0102021c043031200b40618179219a063a021c043001a003a021c0950a4a063c10080c2805b00b4007400b8e720024005402184ce434c0108390808318a4466403f8e82363c23040019f3e3e740008f80805b00240168003031100b6006816902f203e4131400f801e030a00cc1a90065003e0b58003005a023c0b78019001e1914379803f044a42fc0c4403f800615b41178189032217442cc8585035d00b603d80c300060e1c005c25b0311000e016803f02d2024c2b4802d00ee010c0018ac7054a1bac005807504820dec0858da48007010c01680930ad2159402080031bda08fc81d82a507fe14947714041807e01dc0218641005a002c1138059008205d40e38fef242a05ba02cc077005a024c2b4800b00ea090436682270a020a941ff85251a56019478785ef1ef2116c03584851b5e06648b4403f808601dc01680930ad208942b2800b00ea090436682270a0200fc001801923420a941ff85251a560194787826d036241640d5403f870e010c01680930ad2002c11385010112016434a8ded007d02260168387008601dc04985690aca002c11385010d2a026c01f4043805a002c0448501044e01d43148009008502260498075005a002c113862902fa002450c8569044a000c0444077805a024c2b482250aca002c11380750c52028c00481d5089a025c0018076812f025c11340a3805a002c03a8205014500fe004803e814702a400481a7044e028c0b740a9844e11342f781e500122d7c0f140a3a14205a204bc2090489010e02181b280ef00b4005822700ea18a410281fd039207fc03b4085836613d40d84059805a0a9429283ff1a56016411f808480b3040402c4085a0763b8a03ac00900e901de2af8e1880eb00b4005822702de343c2238d9101d601da035c02d044a002400582a500d6006403a8c9d1386159409080d900b501ae01682a500d5016613d800b810a1ca4005403d9da63f342c08fc6801700b40428c9d156a00f40ff850101460a9420480590cb20ad415b82af1e0e0eb469b80c7012e002c72f8e6d1cca394c17786df0376084204bc501010a028c02c83ad005a0a9401e8ab5193a024c2a78041044a111c22f84571a6e0284252816701da08940f880f1198e025c0ab4059810a016451b40a59b123a142438e8680b3021464e8ab5007a00b40ff80a3054a0104112854f0a82016405285c50441029601680a3054a021464e8ab5007a07fc112854105fa108402c854f058e0104052821d1676091c22480a91b22232c22f80e5042d02a62e280ec814b021464e8ab5007a00b40ff82250a82036c02c854f0c4617140cd40a3805a08940428c9d156a00f40ff8e7501462f0c6da81530139028e0168085193a028c0638d371d320f92051c02d044a021464e8ab5007a07fc73a8ee90286054474e809d8a823e4a04bc2710b2d00f60168085156a3274049856901c6195411282a5047e40ec03a8e4f001200f2049c085146d022665081c8810b00b4075807b8012)))) (q (q (ReplayFast.packedGroup 6 0x1747e48dd308fe3eec21a80a901d20514052401d800200944524011800202ec05080af015a009408e80ed0022017443f85511121004605080af015a033c08e80bb0cca0f32002c0a1015e02b400884f51686280c00e805d0009007627a8890802302ec45280bb014202bc0568011004e00745ad40278002028405780ad0dda121423c8fc1086a02a40748a0c803b03f450c401180ba02044464005804235ea000c003003a000401681070de617841fb844700da099c013810d001202cc00884f500090046501806310850006016801d00da09dc08386f30bc20fdc06286ed089218140058027021a02cc00880d302520f4c1c180dd01ca34ec04981670186076c08e80ed02be130400282c10826185c02684850172000200ec02d0016009c08680090006028c059801d00be016437986ed0b220f4c00b805100aa01dc0148fd7247e198c88280a700d100a6160802908e501de32c920080ab00b4051805f0de6000c00e810d01660fd4854835f0546027c69b4051805a0a0402a835e805b0244016802700a604342a780df00a248345d24051804e037c02c8077005a014c0488213028201fc001805100f2036c4a68a55089e1d4a06dd173217e25ea03cc00300f101460018009024a230c028407980f2009c08680090c9208a4041811d145e132c90f83af24920b3c68d82a3022a0ae2048c10d01b6024406fc0a30205036e05988988123153c0598041914a000c020887e80ff01dc0048a0b0c421764004800313e2113c2f8407780ee01e408680b3113901de03c810d0a9e00245cd8a0f00062d4c2278d62805b01e408680090006028c0598095020600b403b806f00e200fe2278e0c805b000c04a8033005a00fa03cc027022601e402cc059000901e600180db0142017c3798113004e043400480df016601fc04f807920ce4924084811101cd01fe08680b30226002403f921f1d6a34dc854924901ce0a84088407f821a02cc050805f0dda044c0c1865900fe039c04883270a6e046c8b440e78142017c379800905820b0c14f80f681bf04340418abd049a10dc06892050166045206dc0db0226009c00284f50023043400480030166004206dc02700a50356310844f19e9033609980e8810313d42a8887a800f0354003403b81ce039401d407380e6434c040405980b2014a00ec2770039021e04980cd1f763e8c06d8551010d033604980cd1f5611f46df40cd81b6113c06f40a9972e011c05488090bc20264614402b805612ea005c0cd001501b6036800a823b00ac85a411580560e5a089c1f7001504460158300821b480c005410b80560eca084c02b0745041e665800a819700ac06540878056021a081d0610015040601588e081ff00ac08a40f380562392078c02b080503b6015900481d300ac5d640e3a3ce002a070c5fd0015037e0158aae81b700ac54d40d98056421a06ac02b1009033e0158946818f1a0400540c38056231205fd19f001502ee16a800a816b417c00540b38ade002a058c56b001502be826800a815b1bec00540a98db6002a051c6cb00150286364800a813b1be4005409b80562b8204bc02b11cd02560158ad6812700ac1ff409180560db2046c02b0485022e015823e811300ac42940858056215a03dc02b10c101de01589ce80eb00ac4ea407180562162037c02b15d101ae0158af280cb00ac519405f8756002a02dc02b103d0116015895c807f00ac57f403380562bba018c6dd001500a60158688804b0f0c005400d80560032003c02b0ef100160058103001600ac0038009000600146da865907f20e941d14005800a3e4c2438f96800f00ac0128ee9000a3e4c0048007107e009c001812505c239d42a88812804f0fe400540258056009400540058056002c0188005004b0fe411f4005800a002c7c380310006001c7cb847f1b6a19646b3900d002e009412f81831999009600580e107e61bcc3b040058062000c0028e75059e36d401482cf1b6a06ec0038539086a009c7138b6d039e0092013c00b005602b43a480270e360b9c8a38071095a11843a080cd04ba0b0a018c00b07f23ba4018802b00160024003883f000a39d40018f97199a1bcc37c883b0492188c41b8d8f04ce2d7c0794031800a00c47748db5016a001473a8029000e15042d08e9c806319640ee40058006002c7cb8d33000e002409280050d920eac379853700623e1c67d847f04be36d40c1807f046900c6235924901ba06b2002cf97001214e45e98031014243646da847f047a3e1c002824e806311cc00190f2804b093c0ad40078056002c003805f178600240188ee907f2000c01281d30282251c879804500b636d47cb8ccd08fe14e429b84730de63e1c019803f0afa132a02fc00b00060fe42a08f9300bb15642af8b428063001c6da8155013a4a32012c02b0012001c6da8141047e0494774814f1ce9001e0048007004a094473a8141000604e409240258056002c0188009000e3ba40a080251cea000c2b580210cb2083c10981dd03d500c600480071dd205047c9814b02a23a7473a802581b2000c84d400780160fe40a086590282031c003802500bd001e0158e270282421c0fc8f7d047e06ec032800705520ab47cb8f111ebe094c018831500de3e64335861700b9019601581631d3a050484381f91efa251c06390b51fda3b1c06a81df00ca) (q (ReplayFast.packedGroup 5 0x13c461401d9aee005200dc00b0025005609f80e28027013c0218013114a000c00980090036007400f82e70f5621fc41f85ed10962b542248371088e22744508cbf22761b1c07d80ef09fa00545af401f907e212c001882d10fe04f46298851011e207200ec01300f5006e0218003002621fc44c88910aa2010200cc05700b5004e00480030026006c02180210006004c07a80950426028c5ad80191cd1006e0218a030036084c03a401b800601745018e6914310066001854f00ba02b405740138012004c00c801b0086000c501805d2419006e0098074803300240098a18802f083407e40138006327c0218a5504ea29a2008c213006a2542006c0030079001e23f8e56800b000c227809480030004002817f000e02c40454007800a02c40008003000e00341d78009000a00c42308105243e0e140bf82cf019e04740508011018202ac00981f51179004e0008005059e000c00383af0012487c1c280a102fe032c09a861101910036002853900020024003800502fe033c08e854f04160034237801303ea073c7f680cb01b203c400b823d0992006404781a504aa3a4c0254019801202840dc803b01ae183415e868504ce01cc2e28038802f14dc07880090a9e02842be80c7255a006408782bd0f0e099c30d80390bae171427a80170bea11dc05e401780121e7c5034013801200340678c6d047a004c32c81da801b000c067800d21e631b411e800d204e004a003c00501620004002817f0056047406780070002000c22485e10016028404786650a6e11bc30d8aa3054e043c467801710110046000801b2182300a002c001004a000c00080050012028405780ad0116001c067811d0dda1bcc05d801103a600348fb90f30cca0074359810b195a02dc535401d8002028404c861b1d260aac1864011814202bc056808b003a04740678005000e009c00f84a91fda076c03e81190176004414f86650c35004605080af015a0474067808b000a001c00e8027003e12a47f6808d03f6076c03e81190022019c05d800101421994172861b055614aa008c0a1015e02b4045800500fa002421a80a1015e02b404580050dda00bc21e80110026008a00fc0010892002405080af015a02ec13382b5054e09fc139802901fe007c33292bc805311840398086804f1124056811d0116020c55e824d086e009c08a80d0804f002405686ed008e00a45b590f3015a1bb40508027024d00a600080a1056209fc7498ceb004f019c9258098800b000c002401d815a03340454005800202840578025000a0046056808b0cb2409c08440058002028405780ad0176009404580090dda082c0028011003a) (ReplayFast.packedGroup 4 0x3422780bb0a9e35dc09f80be800b000c00c801f012a00440058015003a01ac04b80f90146008c002401d80160094001804f02020284057854f00090056012801d01420004057854f004a005400f81170016013c01480270016018402d40298006013c11440278006025407a8005800602540028520803b000c04a80110016013c03890bf00c900663358012802b010c0098003003e02542278011002a026c05d854f003a000c008809b0002025400580450a423af46bb80eb22ba243c09d8aaa802b000c00f8095089e00540018025012a002c0708e0d0111005600c80150006459404a40198006007c04a844f009e000c04a800b1c1a006200fc01f009e021200fc0130006004403780950142008c00f4025813a004a011c54f016900460088023001600940019173002600dc4bd402581aa004600180250022010c02e40258036013c44c40118006006c5a6800b003603d4019804300a6004429040238006006c0278023149621142ac80030036008c0058a4b009e4824422402381aa00860018a54803f4824005c00300ea004c04e800b009e20fc0218a031062007c0248021022e278c27789508043270403a804f107e010c50182131906272200fc00300ea013c41f80431406084c418803d0116049400f8e570a4211dc2e2401f8006))) (q (ReplayFast.packedGroup 3 0x340088006801b013c0058011173600fc44e4001809e0002001c00312f5001e0018b52800b000c5a64001800600040058005007a113c88b40058002003440e844f1c1a002a000c003001e002c01e804f000223c413088148003004c001804f024a20d4007803d001600440008005112644f405d4005800600f400585591d79000600180050022002c12f844b11de156410680170002001a007c04f0006007400a8043002600444888001001600f400c8835102a049407980fd001e395a00ec003002a00f400580f90022004c6bd80198a9e02ec5cd40158026000c00a803d089e013c0018011007a002c41b8cbe802b) (q (ReplayFast.packedGroup 1 0x153c000804f24122262000c013006e001c00980bb0a9e000409680030016113c027852101ea018441640038016004c002802106e2475401b8002800f) (ReplayFast.packedGroup 0 0x4801b0016001c00180130176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39497 : (runProg 6 (evenMask 217) (s39497,get4 s39497 0) p39497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h99 h100 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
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
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39497 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z5401,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6040,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2611,(R Z6922 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z292,Z4877,Z292,Z292⟩,⟨(R u84 Z903 84),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1835 36),Z6236,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7143 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z467,Z5034,Z467,Z467⟩,⟨Z1114,(R (R Z5652 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6472,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3305 126),(R Z7484 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z592,(R Z5288 u117 117),Z592,Z592⟩,⟨(R u121 Z1279 121),Z5841,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z6712 u116 116),Z2310,Z2310⟩,⟨Z3550,(R (R Z7739 u28 28) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4774,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,(R Z5423 u91 91),Z787,Z787⟩,⟨Z1649,Z6092,Z1649,Z1649⟩,⟨(R u36 Z2669 36),(R Z6992 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z950 84),Z5563,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,Z6296,Z1902,Z1902⟩,⟨(R u121 Z2952 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z487,(R Z5052 u117 117),Z487,Z487⟩,⟨(R u7 Z1148 7),Z5740,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6524,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3357,Z7572,Z3357,Z3357⟩⟩,⟨⟨Z628,(R (R Z5306 u63 63) u127 127),Z628,Z628⟩,⟨(R Z1340 u94 94),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2425 u63 63),Z6784,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3825,Z7770,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4803 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z808,(R (R Z5460 u91 91) u117 117),Z808,Z808⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6130 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 Z2812 126),(R Z7036 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4950,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5598,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1957,Z6354,Z1957,Z1957⟩,⟨Z3018,(R Z7351 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z546,(R Z5215 u91 91),Z546,Z546⟩,⟨Z1197,Z5772,Z1197,Z1197⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z6566 u28 28),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3425,(R Z7641 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z657,(R (R (R Z5326 u63 63) u91 91) u127 127),Z657,Z657⟩,⟨Z1439,Z5958,Z1439,Z1439⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6852,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4291,(R Z7813 u116 116),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4837 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z854 65),(R Z5489 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u100 100),Z6184,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7093 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4981,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5633,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),Z6408,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3119 u116 116),(R Z7442 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z576,(R Z5243 u117 117),Z576,Z576⟩,⟨Z1223,Z5821,Z1223,Z1223⟩,⟨Z2261,(R Z6666 u116 116),Z2261,Z2261⟩,⟨Z3495,(R Z7693 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z707 7),Z5371,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1495 u94 94),(R Z5992 u28 28),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2535 121),Z6885,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4734,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z754,Z5406,Z754,Z754⟩,⟨Z1606,Z6048,Z1606,Z1606⟩,⟨Z2626,Z6937,Z2626,Z2626⟩⟩,⟨⟨(R Z296 u69 69),Z4883,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z907,Z5519,Z907,Z907⟩,⟨Z1871,Z6252,Z1871,Z1871⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7168 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z473,(R Z5038 u117 117),Z473,Z473⟩,⟨(R Z1126 u94 94),Z5715,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6480,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,Z7509,Z3319,Z3319⟩⟩,⟨⟨Z596,Z5293,Z596,Z596⟩,⟨Z1296,(R (R Z5846 u63 63) u127 127),Z1296,Z1296⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6743 u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3663,(R Z7744 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4780 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z794,(R (R Z5427 u91 91) u117 117),Z794,Z794⟩,⟨(R Z1654 u94 94),Z6104,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u36 Z2678 36),(R Z6997 u28 28),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4930,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u84 Z999 84),Z5570,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6310 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2957 121),(R Z7270 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,Z5195,Z491,Z491⟩,⟨(R u71 Z1163 71),(R (R Z5746 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,(R Z6534 u28 28),Z2177,Z2177⟩,⟨Z3376,(R Z7591 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z635,Z5310,Z635,Z635⟩,⟨Z1358,(R Z5863 u117 117),Z1358,Z1358⟩,⟨Z2431,(R Z6808 u28 28),Z2431,Z2431⟩,⟨Z4043,(R Z7785 u116 116),Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4811 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z814 1),(R Z5466 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,Z6138,Z1718,Z1718⟩,⟨(R u126 Z2818 126),(R Z7051 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4959 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1032,(R Z5604 u117 117),Z1032,Z1032⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6362 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z3046 121),(R Z7358 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z551,(R Z5219 u91 91),Z551,Z551⟩,⟨Z1206,Z5776,Z1206,Z1206⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z6584 u104 104),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3443,Z7652,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5339 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1458,Z5966,Z1458,Z1458⟩,⟨Z2490,Z6859,Z2490,Z2490⟩,⟨Z4307,(R (R Z7844 u104 104) u116 116),Z4307,Z4307⟩⟩⟩,⟨⟨⟨Z247,Z4854,Z247,Z247⟩,⟨Z871,(R (R (R Z5493 u63 63) u91 91) u127 127),Z871,Z871⟩,⟨Z1763,(R Z6196 u28 28),Z1763,Z1763⟩,⟨(R (R Z2877 u117 117) u127 127),Z7112,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z436,(R Z4987 u117 117),Z436,Z436⟩,⟨Z1077,Z5638,Z1077,Z1077⟩,⟨(R u36 Z2031 36),Z6428,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7448 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z580,(R Z5264 u117 117),Z580,Z580⟩,⟨(R u84 Z1227 84),(R (R Z5827 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2272 107),(R Z6680 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3503,Z7697,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),Z5377,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z6889,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4741,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,(R Z5412 u117 117),Z774,Z774⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6058,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u99 Z2655 99),(R Z6957 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4888 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z915,Z5539,Z915,Z915⟩,⟨Z1885,Z6264,Z1885,Z1885⟩,⟨(R u57 Z2941 57),Z7198,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z479,Z5042,Z479,Z479⟩,⟨(R u7 Z1132 7),Z5732,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6492,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,(R (R Z7526 u28 28) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z609,(R (R Z5297 u63 63) u127 127),Z609,Z609⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5851 u63 63) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2344 u110 110),(R Z6759 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3696,(R (R Z7757 u28 28) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z798,(R Z5436 u91 91),Z798,Z798⟩,⟨Z1659,Z6114,Z1659,Z1659⟩,⟨Z2732,Z7003,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4936 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1007 84),Z5578,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1928,(R Z6330 u104 104),Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R Z7292 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z515 u43 43),Z5203,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u71 Z1171 71),(R (R Z5751 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u110 110),(R (R Z6550 u28 28) u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3385,(R (R Z7595 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z646 u69 69),(R Z5317 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5867 u63 63) u127 127),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u107 Z2440 107),(R Z6840 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7792 u116 116),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4825 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z827 1),(R Z5470 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,Z6154,Z1729,Z1729⟩,⟨Z2828,Z7073,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z389 1),(R Z4963 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1046,Z5609,Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z6382 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7375 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z559,Z5224,Z559,Z559⟩,⟨Z1212,Z5780,Z1212,Z1212⟩,⟨(R u36 Z2253 36),(R Z6596 u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3469,Z7659,Z3469,Z3469⟩⟩,⟨⟨Z683,(R Z5348 u117 117),Z683,Z683⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5974,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2503 u110 110),(R Z6872 u116 116),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R (R (R Z4367 u63 63) u91 91) u127 127),(R Z7849 u116 116),(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R (R Z4367 u63 63) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4858 u63 63) u127 127),Z269,Z269⟩,⟨(R Z887 u20 20),(R (R (R Z5498 u63 63) u91 91) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z6216 u104 104),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2888,(R Z7129 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z452,Z5006,Z452,Z452⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5643 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2042 36),Z6440,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 Z3200 126),(R Z7452 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z584,Z5271,Z584,Z584⟩,⟨(R u57 Z1239 57),(R Z5832 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2280,(R Z6688 u104 104),Z2280,Z2280⟩,⟨Z3521,(R (R Z7725 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5381 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,Z6018,Z1564,Z1564⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6893,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4748,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R (R Z5416 u63 63) u127 127),Z780,Z780⟩,⟨Z1638,Z6068,Z1638,Z1638⟩,⟨(R u99 Z2659 99),Z6976,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4893 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z941 u20 20),Z5549,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1895,Z6284,Z1895,Z1895⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7232,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z483,(R (R Z5046 u63 63) u127 127),Z483,Z483⟩,⟨(R u7 Z1141 7),Z5736,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6514 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3351,(R Z7537 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z621,(R (R Z5302 u63 63) u127 127),Z621,Z621⟩,⟨(R Z1336 u94 94),Z5855,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2401,Z6771,Z2401,Z2401⟩,⟨Z3757,(R (R Z7762 u28 28) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4795 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z804,(R Z5454 u91 91),Z804,Z804⟩,⟨(R u65 Z1694 65),Z6122,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7025 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z341 7),Z4946,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1017 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6342 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7310 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z5207 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1177,Z5768,Z1177,Z1177⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z6558 u28 28),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3412,(R Z7610 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z651 u69 69),(R Z5322 u91 91),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1435 84),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2461,(R Z6845 u28 28),Z2461,Z2461⟩,⟨(R Z4239 u117 117),(R Z7806 u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4833,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u65 Z847 65),(R Z5483 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z6168,Z1755,Z1755⟩,⟨Z2848,Z7083,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z415 65),Z4971,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1054,Z5625,Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R Z6394 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3103,Z7425,Z3103,Z3103⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z5234 u63 63) u127 127),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u84 Z1219 84),Z5786,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u36 Z2257 36),(R Z6622 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3475,Z7675,Z3475,Z3475⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5367,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1484,Z5984,Z1484,Z1484⟩,⟨(R u57 Z2509 57),(R Z6879 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4463⟩⟩,⟨⟨⟨Z288,(R Z4864 u117 117),Z288,Z288⟩,⟨Z897,(R (R Z5503 u91 91) u117 117),Z897,Z897⟩,⟨(R u36 Z1831 36),(R Z6226 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7135 u28 28) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z459,Z5018,Z459,Z459⟩,⟨Z1103,(R Z5648 u117 117),Z1103,Z1103⟩,⟨Z2083,Z6450,Z2083,Z2083⟩,⟨(R u126 Z3301 126),Z7458,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z588,Z5275,Z588,Z588⟩,⟨(R u57 Z1254 57),(R (R Z5836 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2294 u100 100),(R Z6702 u116 116),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3545,(R Z7733 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5396 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u63 63),Z6026,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2596,Z6898,Z2596,Z2596⟩,(R (R Z4689 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4727 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R Z5402 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u127 127),Z6042,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2612 u116 116),Z6923,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z293,Z4880,Z293,Z293⟩,⟨(R u84 Z904 84),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1836 36),Z6240,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2926 u116 116),(R Z7150 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z469,(R (R Z5035 u63 63) u127 127),Z469,Z469⟩,⟨Z1118,Z5710,Z1118,Z1118⟩,⟨(R u121 Z2115 121),(R Z6474 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),(R Z7488 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z593,Z5290,Z593,Z593⟩,⟨(R u121 Z1280 121),(R (R Z5842 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,Z6713,Z2313,Z2313⟩,⟨Z3609,(R Z7740 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4777,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z788,(R Z5424 u91 91),Z788,Z788⟩,⟨Z1651,(R Z6094 u116 116),Z1651,Z1651⟩,⟨(R u36 Z2672 36),(R Z6993 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z330 71),Z4901,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z969 u67 67) u91 91),Z5564,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1919 u69 69),Z6300,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2953 121),(R Z7256 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z488,Z5054,Z488,Z488⟩,⟨(R u7 Z1149 7),Z5741,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,(R Z6526 u116 116),Z2164,Z2164⟩,⟨Z3372,(R Z7578 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z629,(R Z5307 u117 117),Z629,Z629⟩,⟨Z1352,Z5860,Z1352,Z1352⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6788 u104 104),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3854,(R Z7771 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4806 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z809,(R Z5461 u91 91),Z809,Z809⟩,⟨(R u65 Z1703 65),(R Z6132 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2813 126),(R Z7043 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4951 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5600,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1960,Z6356,Z1960,Z1960⟩,⟨(R u57 Z3020 57),(R Z7353 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z547,(R Z5216 u91 91),Z547,Z547⟩,⟨Z1198,(R (R Z5773 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u107 Z2225 107),(R Z6568 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3427,(R Z7648 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z663,Z5327,Z663,Z663⟩,⟨(R u84 Z1440 84),Z5960,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6854 u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R Z4299 u117 117),(R Z7815 u116 116),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4849,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5490 u91 91) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),Z6188,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7097 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4983,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5635,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6410 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3120,(R Z7444 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z577,Z5245,Z577,Z577⟩,⟨Z1224,(R (R Z5822 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u36 Z2262 36),(R Z6668 u116 116),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3498,(R Z7694 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5372 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1496 u94 94),Z5996,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2541 121),Z6886,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R (R Z5407 u63 63) u127 127),Z758,Z758⟩,⟨Z1614,Z6052,Z1614,Z1614⟩,⟨Z2631,Z6940,Z2631,Z2631⟩⟩,⟨⟨(R Z297 u69 69),(R Z4885 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z908,(R (R Z5520 u63 63) u127 127),Z908,Z908⟩,⟨Z1876,(R Z6254 u28 28),Z1876,Z1876⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7172 u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z476,Z5039,Z476,Z476⟩,⟨(R Z1127 u94 94),(R (R Z5716 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6484,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3320,(R Z7510 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z598,(R Z5294 u117 117),Z598,Z598⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5848 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2334,Z6744,Z2334,Z2334⟩,⟨Z3670,(R Z7745 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,(R Z5428 u91 91),Z795,Z795⟩,⟨(R Z1655 u94 94),Z6108,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u36 Z2680 36),(R (R Z6999 u28 28) u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z334,Z4932,Z334,Z334⟩,⟨(R u84 Z1001 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6312 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2958 121),(R Z7283 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z492,Z5200,Z492,Z492⟩,⟨(R u71 Z1165 71),(R Z5748 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u110 110),(R Z6536 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3378,(R (R Z7592 u28 28) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z638,(R (R Z5311 u63 63) u127 127),Z638,Z638⟩,⟨Z1359,(R Z5864 u117 117),Z1359,Z1359⟩,⟨(R u107 Z2432 107),Z6820,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R (R Z4045 u63 63) u127 127),(R Z7787 u104 104),(R (R Z4045 u63 63) u127 127),(R (R Z4045 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4812 u63 63) u91 91) u127 127),Z87,Z87⟩,⟨(R u1 Z817 1),(R Z5467 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1723 36),Z6148,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2821 u117 117),(R Z7058 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4960 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1038,Z5605,Z1038,Z1038⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6364 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7360 u28 28) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z553,(R Z5220 u91 91),Z553,Z553⟩,⟨(R Z1207 u20 20),Z5777,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6586,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3445,Z7654,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5341,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1459,Z5968,Z1459,Z1459⟩,⟨Z2499,Z6860,Z2499,Z2499⟩,⟨(R (R Z4311 u63 63) u127 127),(R Z7845 u104 104),(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z259,(R Z4855 u117 117),Z259,Z259⟩,⟨Z873,(R Z5494 u91 91),Z873,Z873⟩,⟨(R Z1764 u100 100),Z6200,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2878,(R Z7118 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z440,Z4988,Z440,Z440⟩,⟨Z1079,(R Z5639 u117 117),Z1079,Z1079⟩,⟨(R u36 Z2035 36),(R Z6432 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7449 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z581,Z5266,Z581,Z581⟩,⟨Z1228,(R Z5828 u117 117),Z1228,Z1228⟩,⟨(R u107 Z2274 107),(R (R Z6682 u104 104) u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3505,(R Z7703 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R Z5378 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R Z6010 u104 104),Z1554,Z1554⟩,⟨(R Z2556 u117 117),Z6890,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4645 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4744,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z777,(R Z5413 u117 117),Z777,Z777⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6060,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u99 Z2656 99),(R Z6961 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z308 7),Z4889,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z917,Z5540,Z917,Z917⟩,⟨Z1888,Z6272,Z1888,Z1888⟩,⟨(R u57 Z2945 57),(R Z7200 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z480,(R Z5043 u117 117),Z480,Z480⟩,⟨(R u7 Z1135 7),Z5733,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z6496 u28 28),Z2136,Z2136⟩,⟨Z3325,(R Z7527 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z615,Z5298,Z615,Z615⟩,⟨Z1317,(R (R Z5852 u63 63) u127 127),Z1317,Z1317⟩,⟨(R Z2345 u110 110),Z6760,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3753,(R (R Z7759 u28 28) u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4792,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z799,(R Z5438 u91 91),Z799,Z799⟩,⟨(R u1 Z1666 1),Z6116,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z7004 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),(R Z4937 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1008 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,(R Z6332 u104 104),Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z7297 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z5204 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u71 Z1172 71),(R (R Z5752 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u110 110),(R (R Z6552 u28 28) u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3386,(R Z7596 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z647 u69 69),(R Z5319 u91 91),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1431 84),(R (R Z5868 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2451 u127 127),(R Z6842 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z4203,(R Z7796 u116 116),Z4203,Z4203⟩⟩⟩,⟨⟨⟨Z141,Z4827,Z141,Z141⟩,⟨(R u65 Z840 65),(R Z5471 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z6160,Z1743,Z1743⟩,⟨Z2829,(R Z7077 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z392 1),(R Z4964 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1047,Z5612,Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R Z6384 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7390 u104 104) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z561,Z5227,Z561,Z561⟩,⟨(R u84 Z1213 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2254,Z6598,Z2254,Z2254⟩,⟨Z3470,Z7661,Z3470,Z3470⟩⟩,⟨⟨Z689,Z5350,Z689,Z689⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5976,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6874 u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R (R Z4419 u63 63) u127 127),(R Z7851 u116 116),(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z270,Z4861,Z270,Z270⟩,⟨(R u84 Z891 84),(R (R Z5499 u91 91) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z6218,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨Z2897,(R Z7131 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z453,Z5010,Z453,Z453⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5644,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2044,(R Z6442 u116 116),Z2044,Z2044⟩,⟨(R u126 Z3201 126),Z7453,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z585,Z5272,Z585,Z585⟩,⟨(R u57 Z1242 57),(R Z5833 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2281,Z6692,Z2281,Z2281⟩,⟨Z3522,(R Z7728 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),Z5390,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,Z6020,Z1574,Z1574⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6895,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4749,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,(R (R Z5417 u63 63) u127 127),Z782,Z782⟩,⟨Z1640,Z6080,Z1640,Z1640⟩,⟨(R Z2661 u116 116),(R Z6980 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4895,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z942 u20 20),(R (R Z5550 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,(R Z6286 u116 116),Z1897,Z1897⟩,⟨(R u121 Z2949 121),(R Z7248 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z484,(R Z5047 u117 117),Z484,Z484⟩,⟨(R u7 Z1143 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6516 u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7562 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z623,(R Z5303 u117 117),Z623,Z623⟩,⟨(R Z1337 u94 94),(R (R Z5856 u63 63) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2403,(R Z6774 u104 104),Z2403,Z2403⟩,⟨Z3821,(R (R Z7764 u28 28) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4796,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z805,(R Z5456 u91 91),Z805,Z805⟩,⟨(R u65 Z1695 65),Z6124,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7026,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z342 7),Z4947,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5584,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6344 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z526 107),(R Z5211 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1182,Z5769,Z1182,Z1182⟩,⟨(R u107 Z2221 107),(R Z6560 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3413,(R Z7628 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z652,(R (R Z5323 u91 91) u117 117),Z652,Z652⟩,⟨Z1436,(R (R Z5872 u63 63) u127 127),Z1436,Z1436⟩,⟨Z2463,(R (R Z6846 u28 28) u116 116),Z2463,Z2463⟩,⟨Z4243,(R Z7808 u104 104),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4834 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z849 65),(R Z5485 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z6172,Z1756,Z1756⟩,⟨(R Z2850 u63 63),Z7084,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4975 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1060,(R Z5628 u117 117),Z1060,Z1060⟩,⟨(R u7 Z1997 7),(R Z6396 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3104,Z7428,Z3104,Z3104⟩⟩,⟨⟨Z573,Z5239,Z573,Z573⟩,⟨(R u84 Z1220 84),(R (R Z5787 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2258,(R Z6656 u104 104),Z2258,Z2258⟩,⟨Z3488,(R (R Z7680 u104 104) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5368,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1485,Z5986,Z1485,Z1485⟩,⟨(R u57 Z2512 57),(R Z6881 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,Z4865,Z289,Z289⟩,⟨Z899,(R (R Z5504 u91 91) u117 117),Z899,Z899⟩,⟨(R u36 Z1832 36),(R Z6228 u116 116),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7136 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z460,Z5019,Z460,Z460⟩,⟨Z1105,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6452,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),(R Z7459 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z589,(R (R Z5276 u63 63) u127 127),Z589,Z589⟩,⟨(R u121 Z1268 121),(R (R Z5837 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R Z6704 u116 116),Z2295,Z2295⟩,⟨Z3546,(R Z7735 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z740 71),Z5397,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1581,Z6028,Z1581,Z1581⟩,⟨(R Z2607 u116 116),(R Z6899 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4729 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z5403,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6044,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2613,Z6926,Z2613,Z2613⟩⟩,⟨⟨(R Z294 u69 69),Z4881,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z905 84),Z5513,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1837 36),Z6244,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7163 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z470,Z5036,Z470,Z470⟩,⟨(R Z1123 u94 94),Z5712,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6476 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3315 u127 127),(R Z7502 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z594,(R (R Z5291 u63 63) u127 127),Z594,Z594⟩,⟨(R Z1282 u91 91),(R Z5843 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6738 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3610,(R Z7742 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,Z4778,Z35,Z35⟩,⟨Z790,(R Z5425 u91 91),Z790,Z790⟩,⟨Z1652,(R Z6096 u116 116),Z1652,Z1652⟩,⟨(R u36 Z2674 36),(R Z6995 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4902 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z997 84),(R (R Z5565 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6304,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2954 121),(R Z7263 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z489,(R (R Z5056 u63 63) u127 127),Z489,Z489⟩,⟨(R u71 Z1158 71),(R (R Z5742 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,(R Z6528 u116 116),Z2166,Z2166⟩,⟨Z3373,(R Z7588 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z631,(R Z5308 u117 117),Z631,Z631⟩,⟨Z1353,(R (R Z5861 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u107 Z2428 107),Z6789,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3866,Z7772,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4807 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z810,(R Z5462 u91 91),Z810,Z810⟩,⟨(R u65 Z1704 65),Z6134,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2815 126),(R Z7048 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4955 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1023,Z5601,Z1023,Z1023⟩,⟨Z1969,Z6358,Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R Z7354 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,(R Z5217 u91 91),Z548,Z548⟩,⟨(R Z1203 u20 20),Z5774,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6572,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3428,(R (R Z7650 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5334,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1443 u91 91),Z5962,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6857,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z4303,(R Z7817 u116 116),Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4852,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z859,(R Z5491 u91 91),Z859,Z859⟩,⟨(R Z1761 u100 100),Z6192,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7102 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4985,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5636,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6412 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R Z3121 u116 116),(R Z7445 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z578,(R (R Z5246 u63 63) u127 127),Z578,Z578⟩,⟨(R u84 Z1225 84),Z5823,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2269 107),Z6672,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3500,(R (R Z7695 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),Z5375,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1497 u94 94),Z5998,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4736 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z770,Z5409,Z770,Z770⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6054,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u99 Z2651 99),(R Z6949 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R Z298 u69 69),Z4886,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z909,Z5532,Z909,Z909⟩,⟨Z1879,(R Z6256 u28 28),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z7192 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z477,Z5040,Z477,Z477⟩,⟨(R Z1128 u94 94),Z5730,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6486 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3322,(R Z7520 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z599,Z5295,Z599,Z599⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,(R Z6746 u116 116),Z2336,Z2336⟩,⟨Z3689,(R (R Z7746 u28 28) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4783 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z796,(R Z5429 u91 91),Z796,Z796⟩,⟨(R Z1656 u94 94),Z6110,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u36 Z2683 36),(R Z7000 u28 28),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4933 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1002 84),Z5575,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,Z6316,Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R (R Z7285 u104 104) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,Z5201,Z493,Z493⟩,⟨(R u71 Z1167 71),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u110 110),(R Z6538 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3382,(R Z7593 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z641,(R (R Z5312 u63 63) u127 127),Z641,Z641⟩,⟨Z1360,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2434 107),Z6823,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z4069,(R Z7788 u104 104),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4822 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),(R Z5468 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1724 36),(R Z6150 u104 104),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2825,Z7059,Z2825,Z2825⟩⟩,⟨⟨(R Z386 u104 104),(R Z4961 u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1041,Z5606,Z1041,Z1041⟩,⟨(R (R Z1976 u104 104) u110 110),Z6368,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7362,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z555,(R (R (R Z5221 u63 63) u91 91) u127 127),Z555,Z555⟩,⟨(R u84 Z1209 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2238 107),Z6588,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3446,(R Z7655 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z679,Z5346,Z679,Z679⟩,⟨Z1461,Z5970,Z1461,Z1461⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6861 u116 116),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R Z4313 u91 91),(R (R Z7846 u104 104) u116 116),(R Z4313 u91 91),(R Z4313 u91 91)⟩⟩⟩,⟨⟨⟨Z267,Z4856,Z267,Z267⟩,⟨Z882,(R Z5496 u91 91),Z882,Z882⟩,⟨(R u107 (R u99 Z1802 99) 107),Z6212,(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨Z2884,(R Z7123 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z446,Z4989,Z446,Z446⟩,⟨Z1082,Z5641,Z1082,Z1082⟩,⟨(R u36 Z2036 36),Z6434,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 Z3195 126),(R Z7450 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z582,(R (R Z5267 u63 63) u127 127),Z582,Z582⟩,⟨Z1232,Z5829,Z1232,Z1232⟩,⟨(R u107 Z2275 107),(R (R Z6684 u104 104) u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3517,(R Z7710 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),Z5379,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,(R Z6012 u104 104),Z1555,Z1555⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩,(R (R Z4647 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4745,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z778,(R (R (R Z5414 u63 63) u117 117) u127 127),Z778,Z778⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6062 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2657,Z6965,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),Z4891,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z938 u20 20),Z5544,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,(R Z6276 u104 104),Z1893,Z1893⟩,⟨(R u57 Z2946 57),(R Z7217 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z481,Z5044,Z481,Z481⟩,⟨(R u7 Z1137 7),(R Z5734 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z6500,Z2145,Z2145⟩,⟨Z3326,(R (R Z7529 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z618,(R Z5299 u117 117),Z618,Z618⟩,⟨Z1322,(R Z5853 u117 117),Z1322,Z1322⟩,⟨(R Z2346 u110 110),(R Z6762 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3754,(R (R Z7760 u28 28) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z800,(R Z5441 u91 91),Z800,Z800⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6118,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2738,(R Z7007 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),Z4939,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1010 84),(R Z5581 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1937,Z6334,Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z7298,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u43 43),Z5205,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u71 Z1174 71),Z5766,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2216 107),(R Z6554 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3388,Z7597,Z3388,Z3388⟩⟩,⟨⟨(R Z649 u69 69),(R Z5320 u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1432,(R Z5869 u117 117),Z1432,Z1432⟩,⟨Z2454,(R (R Z6843 u28 28) u104 104),Z2454,Z2454⟩,⟨Z4215,(R Z7803 u104 104),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4828,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u65 Z843 65),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z6162 u116 116),Z1744,Z1744⟩,⟨Z2831,Z7078,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1049,(R Z5613 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z6386,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7399,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z564,Z5230,Z564,Z564⟩,⟨(R u84 Z1215 84),(R Z5784 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2255,Z6600,Z2255,Z2255⟩,⟨Z3471,(R Z7665 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5351 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5978,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6875 u104 104),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z4447⟩⟩,⟨⟨⟨Z286,Z4862,Z286,Z286⟩,⟨(R u84 Z892 84),(R Z5500 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1829 36),Z6220,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7132 u28 28) u104 104),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z456,Z5015,Z456,Z456⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5646 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2047 36),(R Z6444 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 Z3204 126),(R Z7456 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z586,(R Z5273 u117 117),Z586,Z586⟩,⟨(R u57 Z1245 57),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2284,(R Z6694 u116 116),Z2284,Z2284⟩,⟨Z3524,Z7729,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),Z5394,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1577 u63 63),(R Z6022 u116 116),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6896 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4750 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,(R Z5418 u91 91),Z783,Z783⟩,⟨Z1641,(R Z6082 u104 104),Z1641,Z1641⟩,⟨Z2667,Z6986,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4897 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z943,Z5559,Z943,Z943⟩,⟨Z1898,(R Z6288 u116 116),Z1898,Z1898⟩,⟨(R u121 Z2950 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z485,Z5048,Z485,Z485⟩,⟨(R u7 Z1145 7),Z5738,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6518,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3353,(R Z7566 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z625,Z5304,Z625,Z625⟩,⟨Z1338,(R Z5857 u117 117),Z1338,Z1338⟩,⟨Z2405,(R Z6777 u116 116),Z2405,Z2405⟩,⟨Z3823,(R (R Z7766 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z806,(R Z5457 u91 91),Z806,Z806⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6126,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7029 u104 104) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4948 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5585 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6348,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7337,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z5212 u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1191,(R Z5770 u117 117),Z1191,Z1191⟩,⟨(R u107 Z2222 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3422,(R Z7632 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z653,(R Z5324 u91 91),Z653,Z653⟩,⟨(R u84 Z1437 84),Z5954,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2472,Z6848,Z2472,Z2472⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7809 u104 104),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4835,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z851 65),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z6176,Z1757,Z1757⟩,⟨Z2857,(R Z7085 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z421 65),Z4977,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1070 u69 69),(R (R Z5631 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6400,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3116,(R Z7434 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z574,Z5240,Z574,Z574⟩,⟨(R u84 Z1221 84),(R (R Z5788 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2259 36),Z6660,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3489,(R Z7688 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5369 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1487,Z5988,Z1487,Z1487⟩,⟨(R u57 Z2515 57),(R Z6883 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z290,Z4866,Z290,Z290⟩,⟨(R u84 Z901 84),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1833 36),Z6232,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2908,Z7137,Z2908,Z2908⟩⟩,⟨⟨Z461,(R (R Z5020 u63 63) u127 127),Z461,Z461⟩,⟨Z1106,Z5650,Z1106,Z1106⟩,⟨(R u57 Z2091 57),(R Z6456 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3303 126),(R Z7463 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z590,Z5285,Z590,Z590⟩,⟨(R u121 Z1270 121),Z5838,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2306,Z6708,Z2306,Z2306⟩,⟨Z3547,(R (R Z7736 u28 28) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),Z5398,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1582,Z6036,Z1582,Z1582⟩,⟨(R Z2608 u116 116),Z6900,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4709 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4731 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z5405,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6046,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2620,(R Z6936 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4882 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z906 84),(R Z5517 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1838 36),Z6248,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2928 u104 104),(R (R Z7165 u104 104) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z472,Z5037,Z472,Z472⟩,⟨(R Z1124 u94 94),Z5714,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z6478,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7507 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z595,Z5292,Z595,Z595⟩,⟨Z1288,Z5844,Z1288,Z1288⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6739,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3613,(R (R Z7743 u28 28) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4779,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z791,(R Z5426 u91 91),Z791,Z791⟩,⟨(R Z1653 u94 94),Z6100,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2677,(R (R Z6996 u28 28) u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4903 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z998 84),Z5566,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6308,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2955 121),(R Z7267 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z490,(R Z5193 u91 91),Z490,Z490⟩,⟨(R u71 Z1161 71),Z5744,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z6532,Z2171,Z2171⟩,⟨Z3375,(R Z7589 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z632,(R (R (R Z5309 u63 63) u117 117) u127 127),Z632,Z632⟩,⟨Z1355,(R (R Z5862 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2429,(R Z6791 u116 116),Z2429,Z2429⟩,⟨Z3868,(R Z7774 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4808 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z811,(R (R (R Z5463 u63 63) u91 91) u127 127),Z811,Z811⟩,⟨Z1712,Z6136,Z1712,Z1712⟩,⟨(R u126 Z2816 126),Z7049,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4956 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1025,Z5602,Z1025,Z1025⟩,⟨(R (R Z1971 u104 104) u110 110),Z6360,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z3033 57),(R (R Z7357 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z550,(R (R Z5218 u91 91) u117 117),Z550,Z550⟩,⟨(R Z1205 u20 20),(R Z5775 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6580,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3441,(R Z7651 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5338,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1447,Z5964,Z1447,Z1447⟩,⟨Z2487,(R Z6858 u104 104),Z2487,Z2487⟩,⟨Z4305,(R (R Z7835 u104 104) u116 116),Z4305,Z4305⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4853,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z864,(R Z5492 u91 91),Z864,Z864⟩,⟨(R Z1762 u100 100),(R Z6194 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2876 u127 127),Z7107,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4986,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1076,(R (R Z5637 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6416,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3123 u116 116),(R Z7447 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z579,Z5261,Z579,Z579⟩,⟨(R u84 Z1226 84),Z5825,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2271 107),(R Z6676 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3501,(R Z7696 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),Z5376,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1498 u94 94),Z6000,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4633 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4738,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,(R (R Z5411 u63 63) u127 127),Z771,Z771⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6056,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z6953,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z302 7),Z4887,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z910,Z5534,Z910,Z910⟩,⟨Z1883,Z6260,Z1883,Z1883⟩,⟨(R u57 Z2940 57),(R Z7197 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z478,(R (R Z5041 u63 63) u127 127),Z478,Z478⟩,⟨Z1129,(R (R Z5731 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z6488 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,(R Z7522 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z606,Z5296,Z606,Z606⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5850,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2342 u110 110),(R Z6754 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3691,(R (R Z7754 u28 28) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4784 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z797,(R (R (R Z5430 u63 63) u91 91) u127 127),Z797,Z797⟩,⟨(R Z1658 u94 94),Z6112,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2731,Z7001,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z336 7),Z4935,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1004 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,Z6328,Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R Z7288 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z514,Z5202,Z514,Z514⟩,⟨(R u71 Z1169 71),Z5750,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,(R Z6548 u28 28),Z2186,Z2186⟩,⟨Z3384,(R Z7594 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z644,(R Z5316 u91 91),Z644,Z644⟩,⟨(R (R Z1363 u28 28) u155 155),Z5866,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u107 Z2438 107),(R Z6839 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z4115,Z7791,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z825 1),(R (R Z5469 u91 91) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1726 36),(R Z6152 u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2826,(R Z7072 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z387,(R (R Z4962 u91 91) u117 117),Z387,Z387⟩,⟨Z1044,(R (R Z5607 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1977,Z6380,Z1977,Z1977⟩,⟨Z3071,(R Z7372 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z557,Z5222,Z557,Z557⟩,⟨Z1210,(R Z5779 u117 117),Z1210,Z1210⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,⟨Z3449,(R Z7658 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z680,Z5347,Z680,Z680⟩,⟨Z1464,Z5972,Z1464,Z1464⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6869 u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R Z4319 u91 91),(R (R Z7848 u104 104) u116 116),(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨Z268,Z4857,Z268,Z268⟩,⟨(R Z885 u20 20),(R Z5497 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6214 u104 104),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2885,(R Z7128 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z450,(R (R Z4990 u63 63) u127 127),Z450,Z450⟩,⟨Z1088,(R (R Z5642 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u36 Z2041 36),Z6436,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z3197 126),(R (R Z7451 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z583,Z5270,Z583,Z583⟩,⟨Z1235,(R (R Z5831 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u107 Z2278 107),(R Z6686 u104 104),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3519,(R Z7723 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z5380,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1558,Z6016,Z1558,Z1558⟩,⟨Z2576,Z6892,Z2576,Z2576⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,Z5415,Z779,Z779⟩,⟨Z1637,(R Z6064 u28 28),Z1637,Z1637⟩,⟨(R u99 Z2658 99),(R Z6972 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z310 7),Z4892,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z940 u20 20),Z5546,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z6280,Z1894,Z1894⟩,⟨(R u57 Z2947 57),Z7229,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z482,Z5045,Z482,Z482⟩,⟨(R u7 Z1139 7),Z5735,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6512,Z2151,Z2151⟩,⟨Z3328,Z7531,Z3328,Z3328⟩⟩,⟨⟨Z620,Z5301,Z620,Z620⟩,⟨Z1328,Z5854,Z1328,Z1328⟩,⟨Z2347,(R Z6769 u28 28),Z2347,Z2347⟩,⟨Z3756,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z803,(R (R (R Z5442 u63 63) u91 91) u127 127),Z803,Z803⟩,⟨(R u65 Z1692 65),Z6120,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7012,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z340 7),Z4945,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1013 84),(R Z5582 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6340,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2964 121),Z7308,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z519 u43 43),Z5206,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u71 Z1175 71),(R (R Z5767 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z6556 u28 28),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3390,(R Z7603 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z650 u69 69),(R Z5321 u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 Z1434 84),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2459,(R Z6844 u28 28),Z2459,Z2459⟩,⟨Z4221,Z7804,Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4832,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z845 65),(R Z5481 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z6164 u116 116),Z1746,Z1746⟩,⟨Z2837,(R Z7080 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z402 1),Z4968,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1051,(R (R Z5616 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6392,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7413 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5231 u117 117),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1217,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1217,Z1217⟩,⟨(R u36 Z2256 36),(R Z6610 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3472,(R Z7673 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5366,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5980,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2507,(R (R Z6876 u104 104) u116 116),Z2507,Z2507⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨Z287,Z4863,Z287,Z287⟩,⟨(R u84 Z894 84),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1830 36),Z6224,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7133 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z457,Z5016,Z457,Z457⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5647 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2054,Z6448,Z2054,Z2054⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7457,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z587,Z5274,Z587,Z587⟩,⟨(R u57 Z1248 57),Z5835,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2287,Z6700,Z2287,Z2287⟩,⟨Z3525,(R Z7732 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z736 71),Z5395,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u63 63),(R Z6024 u116 116),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6897,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,(R Z5420 u91 91),Z785,Z785⟩,⟨Z1642,(R Z6084 u104 104),Z1642,Z1642⟩,⟨Z2668,(R Z6990 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),(R Z4899 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z947 84),(R Z5562 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1899,Z6292,Z1899,Z1899⟩,⟨(R u121 Z2951 121),(R Z7253 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z486,(R (R Z5050 u63 63) u127 127),Z486,Z486⟩,⟨(R u7 Z1146 7),(R Z5739 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6520,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z626,Z5305,Z626,Z626⟩,⟨(R Z1339 u94 94),(R Z5858 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2423 u43 43),(R Z6783 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3824,(R (R Z7768 u28 28) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4798 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z807,(R Z5459 u91 91),Z807,Z807⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6128,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 Z2809 126),(R Z7032 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4949,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5586 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1956,Z6352,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7343 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z5214 u91 91),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1196,Z5771,Z1196,Z1196⟩,⟨(R u107 (R u99 Z2223 99) 107),(R (R Z6564 u28 28) u116 116),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3424,(R Z7633 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z654,(R Z5325 u91 91),Z654,Z654⟩,⟨(R u84 Z1438 84),Z5956,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6851 u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z4271,(R (R Z7810 u104 104) u116 116),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4836,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u65 Z853 65),(R Z5488 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z6180,Z1758,Z1758⟩,⟨Z2858,(R Z7090 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4978 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5632,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),Z6404,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3118 u116 116),Z7435,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z575,Z5241,Z575,Z575⟩,⟨Z1222,(R Z5819 u117 117),Z1222,Z1222⟩,⟨(R u36 Z2260 36),Z6664,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3491,(R (R Z7692 u28 28) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z705,Z5370,Z705,Z705⟩,⟨Z1490,(R Z5990 u28 28),Z1490,Z1490⟩,⟨(R u57 Z2518 57),Z6884,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z4867 u63 63) u127 127),Z291,Z291⟩,⟨(R u84 Z902 84),(R Z5506 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1834 36),Z6234,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2913,(R Z7140 u104 104),Z2913,Z2913⟩⟩,⟨⟨Z462,(R Z5032 u117 117),Z462,Z462⟩,⟨Z1108,(R (R Z5651 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z6460,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3304 126),(R Z7466 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z591,Z5286,Z591,Z591⟩,⟨(R u121 Z1271 121),Z5840,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2308,(R Z6710 u116 116),Z2308,Z2308⟩,⟨Z3548,(R Z7737 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z745 71),(R Z5399 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6038,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2610 u116 116),Z6911,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4711 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39497 ok39497)
