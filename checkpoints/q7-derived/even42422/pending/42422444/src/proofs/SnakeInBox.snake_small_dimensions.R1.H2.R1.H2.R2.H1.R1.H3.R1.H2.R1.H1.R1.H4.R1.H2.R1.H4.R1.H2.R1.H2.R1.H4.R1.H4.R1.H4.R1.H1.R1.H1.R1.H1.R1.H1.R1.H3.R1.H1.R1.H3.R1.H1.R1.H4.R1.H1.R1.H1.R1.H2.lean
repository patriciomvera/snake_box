import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s21730 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770363551772) (lf 90117) (lf 90117)) (node (lf 12886352044) (lf 136347898544204) (lf 12886352044) (lf 12886352044)) (node (lf 23623041104) (lf 882780300735184904) (lf 23623041104) (lf 23623041104)) (lf 3211601)) (node (node (lf 81000834017446539126980612) (lf 125352782102568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 13356277955) (lf 1130517864806744072) (lf 13356277955) (lf 13356277955)) (node (lf 1941613) (lf 828753600833699860) (lf 1941613) (lf 1941613)) (lf 3408255)) (node (node (lf 156132597465100) (lf 954873077803057210) (lf 156132597465100) (lf 156132597465100)) (node (lf 110514274869385) (lf 134703329050692) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023655) (lf 792723700679311396) (lf 2023655) (lf 2023655)) (lf 85770362912792)) (node (node (lf 15436406946) (lf 1035933474257289280) (lf 15436406946) (lf 15436406946)) (node (lf 121510599237829) (lf 138001460822078) (lf 121510599237829) (lf 121510599237829)) (node (lf 3408153) (lf 936857580453101638) (lf 3408153) (lf 3408153)) (lf 126450683002904))) (node (node (node (lf 106663500726404) (lf 125351036928040) (lf 106663500726404) (lf 106663500726404)) (node (lf 16577405079) (lf 1117009263874359380) (lf 16577405079) (lf 16577405079)) (node (lf 13134550210374361710628) (lf 720657313635139596) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3277151)) (node (node (lf 1204243) (lf 864785691555921964) (lf 1204243) (lf 1204243)) (node (lf 117111478853827) (lf 1103464382010146836) (lf 117111478853827) (lf 117111478853827)) (node (lf 110621361574202983892762670) (lf 792716002755739670) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 136347495235591)) (node (node (lf 8117414157133615939724) (lf 116554273030202) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233317385855918090) (lf 134701180862500) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 25502367852) (lf 936849888703545382) (lf 25502367852) (lf 25502367852)) (lf 94563771711512)) (node (node (lf 90068884532267570048622602) (lf 1116998269160849472) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 103367511405016791359471638) (lf 138002668699728) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326247) (lf 900805692213231644))) (node (node (node (lf 13221601413) (lf 109956934729768) (lf 13221601413) (lf 13221601413)) (node (lf 11585104751532957909018) (lf 8456585302) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108203214755541699262988326) (lf 675616914885754892) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309929)) (node (node (lf 5704458261) (lf 94564040409132) (lf 5704458261) (lf 5704458261)) (node (lf 98531217821732469624815622) (lf 1103489670912180246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007699) (lf 972878684917268506) (lf 1007699) (lf 1007699)) (lf 6040420363)) (node (node (lf 3422904355) (lf 1035953265466703930) (lf 3422904355) (lf 3422904355)) (node (lf 5302214727) (lf 1130517867088445482) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 101166881767472) (lf 3187075) (lf 3187075)) (lf 105558217064472)) (node (node (lf 11068532859376786292772) (lf 109959619231816) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526426865737) (lf 693629116385280008) (lf 66526426865737) (lf 66526426865737)) (lf 3506485) (lf 1116978477548388380))) (node (node (node (lf 79791760605869319544422404) (lf 1026937269984591912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 175926223028272) (lf 126452293779558) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273269289) (lf 855760899980902412) (lf 57731273269289) (lf 57731273269289)) (lf 3424633)) (node (node (lf 48929945346069) (lf 1026915280154820652) (lf 48929945346069) (lf 48929945346069)) (node (lf 57730333745223) (lf 1130511268944838682) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056371) (lf 936857584882286662) (lf 2056371) (lf 2056371)) (lf 8456454155)) (node (node (lf 6778331173) (lf 954868679756578880) (lf 6778331173) (lf 6778331173)) (node (lf 6107619411) (lf 138001461477438) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 118759604600920) (lf 3195149) (lf 3195149)) (lf 116553870311448)) (node (node (lf 3288719399) (lf 125351037157452) (lf 3288719399) (lf 3288719399)) (node (lf 12765696389844702937114) (lf 6494001586253917896712) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195205) (lf 85770363306012)))) (node (node (node (node (lf 286731) (lf 900814488306286632) (lf 286731) (lf 286731)) (node (lf 1466531) (lf 116555346788436) (lf 1466531) (lf 1466531)) (node (lf 7181492323) (lf 891787499989942280) (lf 7181492323) (lf 7181492323)) (lf 3424597)) (node (node (lf 11544002701) (lf 8456585256) (lf 11544002701) (lf 11544002701)) (node (lf 15235342531) (lf 137997836943368) (lf 15235342531) (lf 15235342531)) (node (lf 7315693645) (lf 101165002637332) (lf 7315693645) (lf 7315693645)) (lf 3892510731)) (node (node (lf 103914386186389) (lf 109958276907066) (lf 103914386186389) (lf 103914386186389)) (node (lf 119311039013061) (lf 134704671227992) (lf 119311039013061) (lf 119311039013061)) (node (lf 206716307161176) (lf 936838887815856164) (lf 206716307161176) (lf 206716307161176)) (lf 5100601368)) (node (node (lf 26940786663433) (lf 1026926274868363328) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002018649834406036) (lf 134703328591940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195163) (lf 1071965570348073030) (lf 3195163) (lf 3195163)) (lf 125351037190168))) (node (node (node (lf 2483101701) (lf 900825483422728232) (lf 2483101701) (lf 2483101701)) (node (lf 855785096216887446) (lf 126450683035734) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1099008066820260036) (lf 6493920523659648335884) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440993)) (node (node (lf 10134659219) (lf 8412580083304722071596) (lf 10134659219) (lf 10134659219)) (node (lf 117111478853765) (lf 1130507970007253012) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040730801) (lf 882787995303313430) (lf 16040730801) (lf 16040730801)) (lf 864785690750451723)) (node (node (lf 1319063) (lf 1117009263874179130) (lf 1319063) (lf 1319063)) (node (lf 59928551710789) (lf 134701181108260) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007277) (lf 1071957877524906022) (lf 2007277) (lf 2007277)) (lf 1116987273641295896)) (node (node (lf 11544125602) (lf 1117002666804346952) (lf 11544125602) (lf 11544125602)) (node (lf 48934106603593) (lf 134704670769240) (lf 48934106603593) (lf 48934106603593)) (lf 3309867) (lf 85767947091996))) (node (node (node (lf 73735) (lf 1117002666804314152) (lf 73735) (lf 73735)) (node (lf 12953559197) (lf 125352782102618) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941383) (lf 738667309669056524) (lf 135805726941383) (lf 135805726941383)) (lf 3441003)) (node (node (lf 117108525670533) (lf 94566456328236) (lf 117108525670533) (lf 117108525670533)) (node (lf 13423403202) (lf 137998776385558) (lf 13423403202) (lf 13423403202)) (node (lf 679987) (lf 747687708834709540) (lf 679987) (lf 679987)) (lf 136347495530507)) (node (node (lf 12013838499) (lf 1117019159478976570) (lf 12013838499) (lf 12013838499)) (node (lf 7449731143) (lf 1130534359763107882) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 107764488405060) (lf 3318163) (lf 3318163)) (lf 1026926274868150296)) (node (node (lf 97318390292621) (lf 1026930674659786824) (lf 97318390292621) (lf 97318390292621)) (node (lf 8120901657) (lf 101165808287752) (lf 8120901657) (lf 8120901657)) (lf 3522875) (lf 864776896402423836))) (node (node (node (lf 13422895236) (lf 6040502312) (lf 13422895236) (lf 13422895236)) (node (lf 106115691389089) (lf 1130485978969063432) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500509225) (lf 76972122783756) (lf 66527500509225) (lf 66527500509225)) (lf 3539321)) (node (node (lf 1261056275853246472) (lf 1116987273641803820) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 44535120437257) (lf 137999044821018) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224480056518695862450) (lf 114359947558992) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1117019159478976523)) (node (node (lf 94569074278532) (lf 1035933474257207360) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916691) (lf 138003206307928) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 130854232637544) (lf 3211535) (lf 3211535)) (lf 7114162200)) (node (node (lf 4228243499) (lf 8456421452) (lf 4228243499) (lf 4228243499)) (node (lf 6376087639) (lf 747672311913824264) (lf 6376087639) (lf 6376087639)) (lf 3227975) (lf 954848891365916700)))) (node (node (node (node (lf 548899) (lf 94565113888808) (lf 548899) (lf 548899)) (node (lf 169328146415636) (lf 116555346821204) (lf 169328146415636) (lf 169328146415636)) (node (lf 15504007363) (lf 7969930263337716285448) (lf 15504007363) (lf 15504007363)) (lf 3359063)) (node (node (lf 647215) (lf 954857684640153644) (lf 647215) (lf 647215)) (node (lf 46734412161093) (lf 1130485979237498892) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941677) (lf 936830091722833940) (lf 1941677) (lf 1941677)) (lf 85767946993675)) (node (node (lf 103914654638229) (lf 5771984954) (lf 103914654638229) (lf 103914654638229)) (node (lf 972891882211819716) (lf 16442982504) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1121531563521802424) (lf 972867686445547556) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 126450682626072)) (node (node (lf 57727649128485) (lf 8486529200181396406336) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232775721031) (lf 138001997611078) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440925) (lf 1071971067906097226) (lf 3440925) (lf 3440925)) (lf 125351439925272))) (node (node (node (lf 2483200005) (lf 105559156588584) (lf 2483200005) (lf 2483200005)) (node (lf 1107989974287171734) (lf 1035953265466703958) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1099008066820014244) (lf 7305577262904345001996) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391845)) (node (node (lf 10403111059) (lf 900814488574951468) (lf 10403111059) (lf 10403111059)) (node (lf 954873085387358340) (lf 137999447932950) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130857723101360) (lf 936831191234461718) (lf 130857723101360) (lf 130857723101360)) (lf 5771837451)) (node (node (lf 1564823) (lf 7114244154) (lf 1564823) (lf 1564823)) (node (lf 12249124497688531386436) (lf 1103500667102363686) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1810621) (lf 972868785957175334) (lf 1810621) (lf 1810621)) (lf 5771837464)) (node (node (lf 26941055131661) (lf 9150539933640156676168) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901719) (lf 5460866824533992112136) (lf 8120901719) (lf 8120901719)) (lf 3178801) (lf 774704902915325980))) (node (node (node (lf 1122313) (lf 6040420392) (lf 1122313) (lf 1122313)) (node (lf 69823350956091) (lf 8456585306) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365720846534) (lf 747674508923813900) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309935)) (node (node (lf 116558702747780) (lf 9150539918246993887276) (lf 116558702747780) (lf 116558702747780)) (node (lf 15436669122) (lf 137999447965722) (lf 15436669122) (lf 15436669122)) (node (lf 2007267) (lf 91270203293734) (lf 2007267) (lf 2007267)) (lf 116556688949259)) (node (node (lf 15235080355) (lf 136347898544186) (lf 15235080355) (lf 15235080355)) (node (lf 5436448841) (lf 1130512369932877872) (lf 5436448841) (lf 5436448841)) (node (lf 3383707) (lf 108864000032838) (lf 3383707) (lf 3383707)) (lf 954873077803057176)) (node (node (lf 130303739076749) (lf 109959619362888) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564360392) (lf 87970057797640) (lf 14564360392) (lf 14564360392)) (lf 3350935) (lf 8486403079600620503068))) (node (node (node (lf 221195) (lf 136347495612456) (lf 221195) (lf 221195)) (node (lf 869299194305118384) (lf 1130493675550572552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030211084363) (lf 828744804740546580) (lf 61030211084363) (lf 61030211084363)) (lf 3391869)) (node (node (lf 10404368996933625331722) (lf 954868679756480570) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 48933703852041) (lf 137999850668070) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523817079) (lf 7010510435711887654948) (lf 8523817079) (lf 8523817079)) (lf 85764591550488)) (node (node (lf 125355869642884) (lf 954868679890862144) (lf 125355869642884) (lf 125355869642884)) (node (lf 1531272257522516036) (lf 1130511271360757822) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326223) (lf 107759119450180) (lf 3326223) (lf 3326223)) (lf 116554273030168)) (node (node (lf 7449600047) (lf 8456454220) (lf 7449600047) (lf 7449600047)) (node (lf 69825364451415) (lf 792708308187611144) (lf 69825364451415) (lf 69825364451415)) (lf 3424585) (lf 1026906483659063324)))) (node (node (node (node (lf 1597573) (lf 5100748840) (lf 1597573) (lf 1597573)) (node (lf 12819308711) (lf 1026937270387376212) (lf 12819308711) (lf 12819308711)) (node (lf 59930430971941) (lf 74773770780680) (lf 59930430971941) (lf 59930430971941)) (lf 3440987)) (node (node (lf 5435957261) (lf 94565114003500) (lf 5435957261) (lf 5435957261)) (node (lf 55531042021381) (lf 1130496974353940492) (lf 55531042021381) (lf 55531042021381)) (node (lf 69826438324303) (lf 972865490509299734) (lf 69826438324303) (lf 69826438324303)) (lf 3892641799)) (node (node (lf 121506572181645) (lf 7114162234) (lf 121506572181645) (lf 121506572181645)) (node (lf 972891882211803272) (lf 1103478676735262756) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1007723) (lf 792724800862027814) (lf 1007723) (lf 1007723)) (lf 864785690750451736)) (node (node (lf 58827831877675) (lf 9150620994035402981440) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641372183) (lf 16845094986) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 972891875701358672) (lf 3211559) (lf 3211559)) (lf 136347495776280))) (node (node (node (lf 11074084997) (lf 1116998268757737512) (lf 11074084997) (lf 11074084997)) (node (lf 34638576115739) (lf 126450951569494) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731273252903) (lf 666609716973174796) (lf 57731273252903) (lf 57731273252903)) (lf 3539301)) (node (node (lf 7748434236364146507923) (lf 8486403088396713525292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630279) (lf 1103478675795738646) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 1071939182068842518) (lf 974947) (lf 974947)) (lf 105558888153099)) (node (node (lf 1335331) (lf 126450683035706) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 1130507971483648042) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 972878685991010346) (lf 69826438225983) (lf 69826438225983)) (lf 7114014744)) (node (node (lf 59926672416805) (lf 109958277021768) (lf 59926672416805) (lf 59926672416805)) (node (lf 66526426882073) (lf 828743704423596040) (lf 66526426882073) (lf 66526426882073)) (lf 3375413) (lf 9150359765465805717532))) (node (node (node (lf 40134926082057) (lf 136347495530536) (lf 40134926082057) (lf 40134926082057)) (node (lf 1432213955031851054) (lf 1117018059967381604) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 57731273498697) (lf 7969786150348663422988) (lf 57731273498697) (lf 57731273498697)) (lf 3391859)) (node (node (lf 1252047977019793414) (lf 1035922479141044268) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 40136939708425) (lf 1130500273828397082) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 12349341790) (lf 2023635) (lf 2023635)) (lf 126450683035659)) (node (node (lf 2751766563) (lf 8486403099391829803072) (lf 2751766563) (lf 2751766563)) (node (lf 1728595) (lf 138000521216048) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 12348883018) (lf 3260681) (lf 3260681)) (lf 1035937872303685656)) (node (node (lf 8707709976289488486540) (lf 116555346772044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909840411) (lf 828752500516749320) (lf 52232909840411) (lf 52232909840411)) (lf 3506497) (lf 85767947386908))) (node (node (node (lf 42333143965709) (lf 8456454184) (lf 42333143965709) (lf 42333143965709)) (node (lf 5033730115) (lf 138001058430984) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609002) (lf 972865490375082004) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506557)) (node (node (lf 1286173) (lf 105560230330426) (lf 1286173) (lf 1286173)) (node (lf 99135164195684672269221896) (lf 16443179168) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523800663) (lf 765702102915039268) (lf 8523800663) (lf 8523800663)) (lf 85767946993688)) (node (node (lf 10847144904496058220550) (lf 9150539929242110165056) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1531272257522401300) (lf 1103500668712976446) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227927) (lf 936857579513528390) (lf 3227927) (lf 3227927)) (lf 1117009263874179096)) (node (node (lf 11215841098488869093392) (lf 1117019159478976588) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 193520355442768) (lf 7305793433487435923464) (lf 193520355442768) (lf 193520355442768)) (lf 3391821) (lf 1026906484061798428))))) (node (node (node (node (node (lf 155653) (lf 1116978477951549468) (lf 155653) (lf 155653)) (node (lf 1466419) (lf 116554273046612) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 7674737322161552801800) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 94568470126724) (lf 1117019159478976552) (lf 94568470126724) (lf 94568470126724)) (node (lf 14161584323) (lf 1103500665089097736) (lf 14161584323) (lf 14161584323)) (node (lf 7315742821) (lf 7969759133148945661972) (lf 7315742821) (lf 7315742821)) (lf 3441023)) (node (node (lf 88521223397525) (lf 109956934729786) (lf 88521223397525) (lf 88521223397525)) (node (lf 119311039013063) (lf 138001998151750) (lf 119311039013063) (lf 119311039013063)) (node (lf 2039929) (lf 792723701350400036) (lf 2039929) (lf 2039929)) (lf 3892641816)) (node (node (lf 26940786663461) (lf 105560230510656) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510599237781) (lf 1130534361105285182) (lf 121510599237781) (lf 121510599237781)) (node (lf 3424537) (lf 936857581124190278) (lf 3424537) (lf 3424537)) (lf 7114244120))) (node (node (node (lf 1089541) (lf 126450682773544) (lf 1089541) (lf 1089541)) (node (lf 12819259559) (lf 116556689129556) (lf 12819259559) (lf 12819259559)) (node (lf 13134568224772871192612) (lf 6051198665889813790732) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3318163)) (node (node (lf 1543675923) (lf 7822284272944942678060) (lf 1543675923) (lf 1543675923)) (node (lf 125907571876035) (lf 1130488178797658132) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958118) (lf 972878684648833046) (lf 1958118) (lf 1958118)) (lf 8456044555)) (node (node (lf 8117414155484147122316) (lf 1026937269984591930) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233317385788735498) (lf 137999715745828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056429) (lf 972878685722574886) (lf 2056429) (lf 2056429)) (lf 94564040146968)) (node (node (lf 90068884532267569981440010) (lf 109956934762568) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215052822) (lf 138002668781648) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195179) (lf 85767007567900))) (node (node (node (lf 11074183301) (lf 1026930672914726952) (lf 11074183301) (lf 11074183301)) (node (lf 11585104751532957843482) (lf 136347898544214) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 131407143526599) (lf 7674521151578461880332) (lf 131407143526599) (lf 131407143526599)) (lf 3342697)) (node (node (lf 5704491029) (lf 1026915279751970860) (lf 5704491029) (lf 5704491029)) (node (lf 98531217821735768226848774) (lf 1130512368188047382) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007667) (lf 7674728324857902694426) (lf 1007667) (lf 1007667)) (lf 125351037075467)) (node (node (lf 6644129827) (lf 125351439925306) (lf 6644129827) (lf 6644129827)) (node (lf 6375989323) (lf 1130522265135022122) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 972874283515314224) (lf 3195139) (lf 3195139)) (lf 954868679756480536)) (node (node (lf 11068532857727317475340) (lf 8486529204579442917448) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426865689) (lf 738678308946083848) (lf 66526426865689) (lf 66526426865689)) (lf 3522869) (lf 85770363158556))) (node (node (node (lf 79791760605869320014209030) (lf 116555346772008) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 21475369022) (lf 1117019159881777254) (lf 21475369022) (lf 21475369022)) (node (lf 66527500738633) (lf 882782497745174540) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 48929945346057) (lf 9150611975841031946284) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166964745) (lf 1130512368456482842) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 108862389420102) (lf 1859795) (lf 1859795)) (lf 1035953265466703883)) (node (node (lf 6778363941) (lf 105558888251456) (lf 6778363941) (lf 6778363941)) (node (lf 5839151171) (lf 138001998348358) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 118759604682840) (lf 3244301) (lf 3244301)) (lf 5771984920)) (node (node (lf 4228259887) (lf 126450683002956) (lf 4228259887) (lf 4228259887)) (node (lf 12765696388194831515674) (lf 828753600028393480) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227973) (lf 954848888949997596)))) (node (node (node (node (lf 548875) (lf 94563100622888) (lf 548875) (lf 548875)) (node (lf 1466515) (lf 1117009263874195540) (lf 1466515) (lf 1466515)) (node (lf 15504023779) (lf 8781541966586139164680) (lf 15504023779) (lf 15504023779)) (lf 3473749)) (node (node (lf 385041) (lf 136347898544168) (lf 385041) (lf 385041)) (node (lf 1017928977795809475) (lf 1130534357481406472) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 7315693613) (lf 101165002719252) (lf 7315693613) (lf 7315693613)) (lf 7113736203)) (node (node (lf 121506572230805) (lf 1117002666804314170) (lf 121506572230805) (lf 121506572230805)) (node (lf 114912455598217) (lf 138003206111320) (lf 114912455598217) (lf 114912455598217)) (node (lf 206716307046488) (lf 90166262317092) (lf 206716307046488) (lf 206716307046488)) (lf 116553870016536)) (node (node (lf 57727649128487) (lf 105560230543424) (lf 57727649128487) (lf 57727649128487)) (node (lf 9002984002601856041108) (lf 138001997447238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293467) (lf 972891874627551306) (lf 3293467) (lf 3293467)) (lf 7114276888))) (node (node (node (lf 4630585349) (lf 105558217064488) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974287270054) (lf 7114276950) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1099008066820260004) (lf 828743704692031500) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490145)) (node (node (lf 10403094675) (lf 8486367059599694495788) (lf 10403094675) (lf 10403094675)) (node (lf 125907571875973) (lf 137998642003988) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906513073) (lf 7674728322658879438870) (lf 15906513073) (lf 15906513073)) (lf 94566456066059)) (node (node (lf 1564833) (lf 116556688949306) (lf 1564833) (lf 1564833)) (node (lf 42336231399437) (lf 134702523793446) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007229) (lf 891803991993270310) (lf 2007229) (lf 2007229)) (lf 109955995090968)) (node (node (lf 1400994) (lf 109959619117128) (lf 1400994) (lf 1400994)) (node (lf 66526426882133) (lf 16442523742) (lf 66526426882133) (lf 66526426882133)) (lf 3326251) (lf 1116978477548240924))) (node (node (node (lf 188423) (lf 109959619084328) (lf 188423) (lf 188423)) (node (lf 12684992669) (lf 1117019159478976602) (lf 12684992669) (lf 12684992669)) (node (lf 135805726941351) (lf 7969732107153134878732) (lf 135805726941351) (lf 135805726941351)) (lf 3457387)) (node (node (lf 85771907383428) (lf 954857684774584364) (lf 85771907383428) (lf 85771907383428)) (node (lf 126457260597442) (lf 134700241584150) (lf 126457260597442) (lf 126457260597442)) (node (lf 13651140118577370775602) (lf 90170691747876) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 8456339463)) (node (node (lf 15235063971) (lf 126452293746746) (lf 15235063971) (lf 15235063971)) (node (lf 7449862223) (lf 1103486374122078256) (lf 7449862223) (lf 7449862223)) (node (lf 3350935) (lf 108863999787078) (lf 3350935) (lf 3350935)) (lf 105560230330392)) (node (node (lf 103915728511141) (lf 9150620998433449492552) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426767385) (lf 891800696276959240) (lf 66526426767385) (lf 66526426767385)) (lf 3244351) (lf 8486367050803601473564))) (node (node (node (lf 13422895236) (lf 125351037157416) (lf 13422895236) (lf 13422895236)) (node (lf 106115691323553) (lf 1130488177992351752) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282128667113555558440) (lf 76972793872396) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3187075)) (node (node (lf 1269787) (lf 94566456573996) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 137999044902938) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040053) (lf 10738270302) (lf 2040053) (lf 2040053)) (lf 126452293746699)) (node (node (lf 125355869642914) (lf 105560230428736) (lf 125355869642914) (lf 125355869642914)) (node (lf 116562394103954) (lf 16845832286) (lf 116562394103954) (lf 116562394103954)) (node (lf 3244303) (lf 7674737355146901635140) (lf 3244303) (lf 3244303)) (lf 136347495530520)) (node (node (lf 7449468971) (lf 125351037190220) (lf 7449468971) (lf 7449468971)) (node (lf 8523604059) (lf 8781397851398063046664) (lf 8523604059) (lf 8523604059)) (lf 3260743) (lf 85769021210652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987273641295912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 20669825044) (lf 1117009263874228308) (lf 20669825044) (lf 20669825044)) (node (lf 15504007331) (lf 936823495592640520) (lf 15504007331) (lf 15504007331)) (lf 3424599)) (node (node (lf 9961593105863934033926) (lf 94563771826220) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 55530505183301) (lf 1130488178260787212) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 936830092662407188) (lf 15906676909) (lf 15906676909)) (lf 1035913683047514123)) (node (node (lf 121506840682645) (lf 6040420410) (lf 121506840682645) (lf 121506840682645)) (node (lf 936859236700815496) (lf 16845635688) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1121531563521802424) (lf 90166933569572) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 7113867288)) (node (node (lf 57727112224777) (lf 1026926275271098432) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232775720983) (lf 134704133701706) (lf 52232775720983) (lf 52232775720983)) (node (lf 3490077) (lf 118753564753994) (lf 3490077) (lf 3490077)) (lf 125352782102552))) (node (node (node (lf 4630814725) (lf 1026926274868150312) (lf 4630814725) (lf 4630814725)) (node (lf 1107989973884518550) (lf 125351439925334) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1892455) (lf 666609715630997516) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 14161207443) (lf 7822320301741961707564) (lf 14161207443) (lf 14161207443)) (node (lf 1026930679425286276) (lf 1130493676490096662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15973613744) (lf 972859988790296598) (lf 15973613744) (lf 15973613744)) (lf 6040272907)) (node (node (lf 104464343318678) (lf 136347495612474) (lf 104464343318678) (lf 104464343318678)) (node (lf 12249124497688531386380) (lf 137999850127398) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1126034063100707004) (lf 91266445197350) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 6040272920)) (node (node (lf 59926672416811) (lf 109957203279944) (lf 59926672416811) (lf 59926672416811)) (node (lf 5973401625) (lf 7231754255613330292744) (lf 5973401625) (lf 5973401625)) (lf 3211569) (lf 7822194192156302082076))) (node (node (node (lf 13745036271621) (lf 125351037075496) (lf 13745036271621) (lf 13745036271621)) (node (lf 69823350956079) (lf 136347898544218) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108016365720846502) (lf 765688907433328652) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342703)) (node (node (lf 1237015) (lf 94564040491052) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 1130493676758532122) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 91270203375654) (lf 2007219) (lf 2007219)) (lf 126450683002891)) (node (node (lf 12013887651) (lf 900825483691229248) (lf 12013887651) (lf 12013887651)) (node (lf 5436448785) (lf 138000521052208) (lf 5436448785) (lf 5436448785)) (node (lf 3178761) (lf 1071965575314260038) (lf 3178761) (lf 3178761)) (lf 109956934729752)) (node (node (lf 6936768500368374268044) (lf 1117002667207360584) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16644776148) (lf 87970057879560) (lf 16644776148) (lf 16644776148)) (lf 3375425) (lf 9150485866255372320796))) (node (node (node (lf 352267) (lf 8456421416) (lf 352267) (lf 352267)) (node (lf 869299194305052832) (lf 1130494775062216712) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61030076801099) (lf 7674539170375017906196) (lf 61030076801099) (lf 61030076801099)) (lf 3416479)) (node (node (lf 10404369013426299748362) (lf 105558888153146) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 57729796874249) (lf 138000119103530) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147495) (lf 7674593222366639472676) (lf 8121147495) (lf 8121147495)) (lf 774704900767711256)) (node (node (lf 56627600613411) (lf 8412670166292385923136) (lf 56627600613411) (lf 56627600613411)) (node (lf 1531272257522515988) (lf 1130512370872401982) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195157) (lf 936856480941473860) (lf 3195157) (lf 3195157)) (lf 1026937269984591896)) (node (node (lf 1450033) (lf 125351439925324) (lf 1450033) (lf 1450033)) (node (lf 69825364451407) (lf 972878683709308936) (lf 69825364451407) (lf 69825364451407)) (lf 3457353) (lf 85769021243420)))) (node (node (node (node (lf 1335443) (lf 116553870164008) (lf 1335443) (lf 1335443)) (node (lf 12819308695) (lf 9150611997831264501844) (lf 12819308695) (lf 12819308695)) (node (lf 57731139018789) (lf 1071931485487693832) (lf 57731139018789) (lf 57731139018789)) (lf 3473755)) (node (node (lf 3288473609) (lf 1116987273641410604) (lf 3288473609) (lf 3288473609)) (node (lf 97926681079912863791333380) (lf 1130507969470382092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324271) (lf 738672807227195414) (lf 69826438324271) (lf 69826438324271)) (lf 3892641803)) (node (node (lf 6936696433977169445004) (lf 136347495530554) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979623499) (lf 1130500274499485732) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007707) (lf 855785095410728998) (lf 1007707) (lf 1007707)) (lf 900814488306286616)) (node (node (lf 58827831894059) (lf 1035933475868033088) (lf 58827831894059) (lf 58827831894059)) (node (lf 65427317907479) (lf 16845176906) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227943) (lf 114356189380688) (lf 3227943) (lf 3227943)) (lf 8456585240))) (node (node (node (lf 13221568645) (lf 105561572507688) (lf 13221568645) (lf 13221568645)) (node (lf 34638576050203) (lf 1117019159478976598) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 666609717644263436) (lf 61029808136231) (lf 61029808136231)) (lf 3408231)) (node (node (lf 1220629) (lf 9150485875051465343020) (lf 1220629) (lf 1220629)) (node (lf 56630687899719) (lf 1130500273559961622) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 972859989864153110) (lf 974931) (lf 974931)) (lf 105559156588555)) (node (node (lf 2617548835) (lf 7114276922) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 1130511270018580522) (lf 5436465223) (lf 5436465223)) (node (lf 14093884496544902529118) (lf 101166479114282) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 136347495383064)) (node (node (lf 59926672416781) (lf 1117002666804428872) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973385289) (lf 828744803935240200) (lf 5973385289) (lf 5973385289)) (lf 3391797) (lf 85767007715356))) (node (node (node (lf 79790579942186610048679940) (lf 8456339496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1432213954964701230) (lf 125352782151780) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 57731273498665) (lf 936849886958714892) (lf 57731273498665) (lf 57731273498665)) (lf 3252619)) (node (node (lf 1252047976952643590) (lf 94565114265644) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 48933703852103) (lf 138001058578458) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023603) (lf 12349341800) (lf 2023603) (lf 2023603)) (lf 7114276875)) (node (node (lf 6778298403) (lf 900825485704495168) (lf 6778298403) (lf 6778298403)) (node (lf 5839167571) (lf 134701986414640) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 130854232637514) (lf 3293449) (lf 3293449)) (lf 109958276907032)) (node (node (lf 8707709974640019669132) (lf 1117009263874179148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 50033349713947) (lf 7674584199774221926408) (lf 50033349713947) (lf 50033349713947)) (lf 3522881) (lf 1026906483658948636))) (node (node (node (lf 42334217805837) (lf 1035953265466703912) (lf 42334217805837) (lf 42334217805837)) (node (lf 5033746499) (lf 1130507969201946632) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261412394) (lf 87970863104020) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539325)) (node (node (lf 15944730714125) (lf 1116998268757737530) (lf 15944730714125) (lf 15944730714125)) (node (lf 99135754527523827993837576) (lf 16845832352) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7986798679) (lf 828759099465662500) (lf 7986798679) (lf 7986798679)) (lf 1026906483658555416)) (node (node (lf 10847144907794660253702) (lf 954868682575216704) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 119311307530437) (lf 1130522266477199422) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 108857959989318) (lf 3277079) (lf 3277079)) (lf 116556688949272)) (node (node (lf 11215908654132681342992) (lf 126452293746764) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 23623090264) (lf 882780298721918984) (lf 23623090264) (lf 23623090264)) (lf 3457357) (lf 1026906485403975708))))) (node (node (node (node (node (lf 286725) (lf 94561892663336) (lf 286725) (lf 286725)) (node (lf 483379) (lf 1026937269984608340) (lf 483379) (lf 483379)) (node (lf 6913040483) (lf 7969885227341442498568) (lf 6913040483) (lf 6913040483)) (lf 3375445)) (node (node (lf 10470137988) (lf 126452293746728) (lf 10470137988) (lf 10470137988)) (node (lf 15235326147) (lf 1130522262853320712) (lf 15235326147) (lf 15235326147)) (node (lf 7315742797) (lf 7969786154746709934100) (lf 7315742797) (lf 7315742797)) (lf 3506559)) (node (node (lf 121506840682651) (lf 1026930672914726970) (lf 121506840682651) (lf 121506840682651)) (node (lf 114912455614601) (lf 16845635658) (lf 114912455614601) (lf 114912455614601)) (node (lf 1693419988264484952) (lf 101166076461092) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 105557411561496)) (node (node (lf 22542605918217) (lf 1116998268757917760) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307415701) (lf 1103500669115629636) (lf 119311307415701) (lf 119311307415701)) (node (lf 3490073) (lf 972886378143219782) (lf 3490073) (lf 3490073)) (lf 136347495612440))) (node (node (node (lf 872488965) (lf 7114014760) (lf 872488965) (lf 872488965)) (node (lf 12013854871) (lf 1117009264277127252) (lf 12013854871) (lf 12013854871)) (node (lf 125909316706469) (lf 6124985642184786214924) (lf 125909316706469) (lf 125909316706469)) (lf 3375457)) (node (node (lf 1812111379) (lf 864785692227010604) (lf 1812111379) (lf 1812111379)) (node (lf 125908377182403) (lf 137999447916564) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040960209) (lf 101165136855062) (lf 16040960209) (lf 16040960209)) (lf 94561892663303)) (node (node (lf 8117414157133615890572) (lf 1035944469373550650) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535388921925) (lf 1103500666968145956) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056413) (lf 101166210596902) (lf 2056413) (lf 2056413)) (lf 1026915279751708696)) (node (node (lf 11544125602) (lf 1026930672914759752) (lf 11544125602) (lf 11544125602)) (node (lf 1777753) (lf 134704670687320) (lf 1777753) (lf 1777753)) (lf 3244331) (lf 954848888546983964))) (node (node (node (lf 13221666949) (lf 1035937872303685672) (lf 13221666949) (lf 13221666949)) (node (lf 11585104749883086422042) (lf 125351439925338) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 131407143526567) (lf 693631313395269644) (lf 131407143526567) (lf 131407143526567)) (lf 3359083)) (node (node (lf 83418980732527781374738436) (lf 94565114150956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 98531217821735768159698950) (lf 137998776221718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 882790196339834906) (lf 811091) (lf 811091)) (lf 126450682920971)) (node (node (lf 11208532131) (lf 125352782102586) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 138000118562858) (lf 7449731147) (lf 7449731147)) (node (lf 3252619) (lf 972881985465417790) (lf 3252619) (lf 3252619)) (lf 105558888153112)) (node (node (lf 11068532859376786243596) (lf 1026930673317609544) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8120901705) (lf 747685508200841224) (lf 8120901705) (lf 8120901705)) (lf 3359035) (lf 864776895462899740))) (node (node (node (lf 1122436) (lf 1117009263874179112) (lf 1122436) (lf 1122436)) (node (lf 21475369008) (lf 136347898544234) (lf 21475369008) (lf 21475369008)) (node (lf 66527500738601) (lf 891789696999931916) (lf 66527500738601) (lf 66527500738601)) (lf 3473785)) (node (node (lf 48929945329673) (lf 1026915281496997932) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729259986953) (lf 137999044657178) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859763) (lf 118757993939018) (lf 1859763) (lf 1859763)) (lf 125352782102539)) (node (node (lf 125905692565667) (lf 105559156686912) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839151123) (lf 16845832266) (lf 5839151123) (lf 5839151123)) (node (lf 3326221) (lf 1071975470918910040) (lf 3326221) (lf 3326221)) (lf 6040420376)) (node (node (lf 7449485359) (lf 7114244172) (lf 7449485359) (lf 7449485359)) (node (lf 14832803997) (lf 7305658325498614562824) (lf 14832803997) (lf 14832803997)) (lf 3162439) (lf 954848890023739420)))) (node (node (node (node (lf 286739) (lf 1026915279751708712) (lf 286739) (lf 286739)) (node (lf 20669939748) (lf 116556688965716) (lf 20669939748) (lf 20669939748)) (node (lf 15369789635) (lf 936823494653067272) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 647185) (lf 900814488306401324) (lf 647185) (lf 647185)) (node (lf 1613893) (lf 1103463281961631756) (lf 1613893) (lf 1613893)) (node (lf 7315497005) (lf 882786895791685652) (lf 7315497005) (lf 7315497005)) (lf 136347495104523)) (node (node (lf 121506572230797) (lf 109959619084346) (lf 121506572230797) (lf 121506572230797)) (node (lf 119310502109321) (lf 16442982494) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905708437720) (lf 936838888755429412) (lf 136905708437720) (lf 136905708437720)) (lf 5771690008)) (node (node (lf 57727112241161) (lf 1116998268757950528) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002017000365523092) (lf 1130517868967493702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375389) (lf 114355518177354) (lf 3375389) (lf 3375389)) (lf 136347495645208))) (node (node (node (lf 2483134469) (lf 954868679756480552) (lf 2483134469) (lf 2483134469)) (node (lf 1107989974287270038) (lf 136347495645270) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1099004218327990436) (lf 7010429357724455305228) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3514795)) (node (node (lf 12013707411) (lf 864785693569187884) (lf 12013707411) (lf 12013707411)) (node (lf 125908377182341) (lf 137998642167828) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973843152) (lf 891795194558070806) (lf 15973843152) (lf 15973843152)) (lf 105557411708939)) (node (node (lf 1269911) (lf 6040502330) (lf 1269911) (lf 1269911)) (node (lf 59928820162629) (lf 138001058676774) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941725) (lf 936839987327483942) (lf 1941725) (lf 1941725)) (lf 5100748824)) (node (node (lf 1417261) (lf 8486457146985404858440) (lf 1417261) (lf 1417261)) (node (lf 48934106603545) (lf 16845176926) (lf 48934106603545) (lf 48934106603545)) (lf 3391789) (lf 85770363011100))) (node (node (node (lf 319495) (lf 116553870311464) (lf 319495) (lf 319495)) (node (lf 1564735) (lf 126452293746778) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 738667311011233804) (lf 131407143297191) (lf 131407143297191)) (lf 3244399)) (node (node (lf 116558702747794) (lf 8412670155297269645356) (lf 116558702747794) (lf 116558702747794)) (node (lf 126457260597442) (lf 137998776467478) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023669) (lf 792724804620124198) (lf 2023669) (lf 2023669)) (lf 8456339467)) (node (node (lf 11476983971) (lf 136347495776314) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 1130507971886301232) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 972886383511928902) (lf 3449251) (lf 3449251)) (lf 1116998268757737496)) (node (node (lf 97318390243469) (lf 1035937873914544200) (lf 97318390243469) (lf 97318390243469)) (node (lf 136903762026697) (lf 936836692550746120) (lf 136903762026697) (lf 136903762026697)) (lf 3277119) (lf 9150449837458353291292))) (node (node (node (lf 1638537) (lf 126450683002920) (lf 1638537) (lf 1638537)) (node (lf 106115557105825) (lf 87970058035208) (lf 106115557105825) (lf 106115557105825)) (node (lf 108807751456828358694338600) (lf 1071933684510703628) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3219847)) (node (node (lf 50031738724379) (lf 1116987274044571692) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729259970569) (lf 1130534358689366042) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007269) (lf 6494001601647080685604) (lf 2007269) (lf 2007269)) (lf 136347495776267)) (node (node (lf 1026915284114751620) (lf 1116998268757835840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1744981) (lf 16443179112) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 891820485338775620) (lf 3260687) (lf 3260687)) (lf 8456339480)) (node (node (lf 4228243495) (lf 7114276940) (lf 4228243495) (lf 4228243495)) (node (lf 8523604055) (lf 828759097586614280) (lf 8523604055) (lf 8523604055)) (lf 3293511) (lf 1116978477548617756)))) (node (node (node (node (lf 1204357) (lf 94566456066088) (lf 1204357) (lf 1204357)) (node (lf 12416606375) (lf 116556688998484) (lf 12416606375) (lf 12416606375)) (node (lf 1876069) (lf 936823496263729160) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 1140957193) (lf 94564040261676) (lf 1140957193) (lf 1140957193)) (node (lf 55531042054213) (lf 137999447851020) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 972858890352525332) (lf 1957999) (lf 1957999)) (lf 85769020735499)) (node (node (lf 103914654638221) (lf 125351037075514) (lf 103914654638221) (lf 103914654638221)) (node (lf 972888033719779464) (lf 138004682506350) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056315) (lf 828755801064947750) (lf 2056315) (lf 2056315)) (lf 136347495235608)) (node (node (lf 57727649128457) (lf 1026926276613275712) (lf 57727649128457) (lf 57727649128457)) (node (lf 48934106488855) (lf 138002668585034) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522845) (lf 1071975465952673866) (lf 3522845) (lf 3522845)) (lf 126450951569432))) (node (node (node (lf 9463472261) (lf 1035933474257109032) (lf 9463472261) (lf 9463472261)) (node (lf 16711688377) (lf 1117018059967332438) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616135) (lf 7674512144379207122956) (lf 61029942616135) (lf 61029942616135)) (lf 3457381)) (node (node (lf 12013756563) (lf 900814489246040108) (lf 12013756563) (lf 12013756563)) (node (lf 1026937276495052932) (lf 1130494776001740822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15839396016) (lf 82469680922646) (lf 15839396016) (lf 15839396016)) (lf 125351036928007)) (node (node (lf 12953329821) (lf 8456421434) (lf 12953329821) (lf 12953329821)) (node (lf 12249124496039062568972) (lf 1130534359494672422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826975227999) (lf 1071947978162028582) (lf 69826975227999) (lf 69826975227999)) (lf 125351036928024)) (node (node (lf 24741897609229) (lf 1026930672914841672) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882121) (lf 630578719588712456) (lf 66526426882121) (lf 66526426882121)) (lf 3244337) (lf 8486276978811053899804))) (node (node (node (lf 22541666230281) (lf 126450682921000) (lf 22541666230281) (lf 22541666230281)) (node (lf 69823216705583) (lf 9150621013826612281444) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108012517094375590) (lf 7969759128750899150860) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3482023)) (node (node (lf 1252013892092182534) (lf 1116987273641639980) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 44535120453701) (lf 1130494776270176282) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056439) (lf 96767761514544) (lf 2056439) (lf 2056439)) (lf 136347495612427)) (node (node (lf 15235113123) (lf 900825484362317888) (lf 15235113123) (lf 15235113123)) (node (lf 12396576851988690042896) (lf 1103500667773452336) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211529) (lf 114361557975114) (lf 3211529) (lf 3211529)) (lf 109957203165208)) (node (node (lf 8707709976289488486564) (lf 116554004594764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16644776136) (lf 6125057697579801018376) (lf 16644776136) (lf 16644776136)) (lf 3408193) (lf 900805695837372444))) (node (node (node (lf 614411) (lf 7114276904) (lf 614411) (lf 614411)) (node (lf 1597507) (lf 1130496974085505032) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 101165808386068) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 10537361555) (lf 105559156588602) (lf 10537361555) (lf 10537361555)) (node (lf 57730333745161) (lf 134701986873392) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147479) (lf 747687705076613156) (lf 8121147479) (lf 8121147479)) (lf 900805692213133336)) (node (node (lf 10846892702916925472774) (lf 8486457142587358347328) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12544182333624451366932) (lf 138001460576318) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162391) (lf 936856481612562500) (lf 3162391) (lf 3162391)) (lf 1035944469373550616)) (node (node (lf 35737416605737) (lf 1117018059967332428) (lf 35737416605737) (lf 35737416605737)) (node (lf 12913288357382577635406) (lf 101164197412872) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3490121) (lf 1116978477548650524)))) (node (node (node (node (lf 1597587) (lf 5771837480) (lf 1597587) (lf 1597587)) (node (lf 12416508055) (lf 1026937271729553492) (lf 12416508055) (lf 12416508055)) (node (lf 13134568226422340206660) (lf 5534689831825006821388) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3490139)) (node (node (lf 5435957257) (lf 94566456180780) (lf 5435957257) (lf 5435957257)) (node (lf 97926681115941660810297348) (lf 137998105133068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13503516619794991923246) (lf 828753600967917590) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 105557411561483)) (node (node (lf 8117288054694580748428) (lf 8456339514) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979607107) (lf 1130507971080994852) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007675) (lf 882806693175001126) (lf 1007675) (lf 1007675)) (lf 94563100622872)) (node (node (lf 90067113590792198824411146) (lf 1116998268758081600) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511432038939215151174) (lf 134706147213386) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260711) (lf 118754235891800) (lf 3260711) (lf 3260711)) (lf 136347898544152))) (node (node (node (lf 10000375941) (lf 109956263641128) (lf 10000375941) (lf 10000375941)) (node (lf 32439015923739) (lf 126452293746774) (lf 32439015923739) (lf 32439015923739)) (node (lf 108203214782563847118798918) (lf 8781316788803793485836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424615)) (node (node (lf 1677893651) (lf 900814491930394668) (lf 1677893651) (lf 1677893651)) (node (lf 98530627489893313900199942) (lf 138001058545686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 972865490777735194) (lf 974899) (lf 974899)) (lf 1116998268757737479)) (node (node (lf 2885984291) (lf 136347495645242) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 1130512369530224682) (lf 6376005711) (lf 6376005711)) (node (lf 14093884496544902529086) (lf 93465468289066) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 8456192024)) (node (node (lf 59926403915789) (lf 109959619199048) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120901717) (lf 7231817306008113594376) (lf 8120901717) (lf 8120901717)) (lf 3424565) (lf 1035913683047759900))) (node (node (node (lf 79791760533807327459983364) (lf 116554004594728) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1581247) (lf 1117018060370149476) (lf 1581247) (lf 1581247)) (node (lf 66527500755017) (lf 972878683977744396) (lf 66527500755017) (lf 66527500755017)) (lf 3375481)) (node (node (lf 1237139) (lf 1116987273641672748) (lf 1237139) (lf 1237139)) (node (lf 57729796874311) (lf 1130507970409906202) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056419) (lf 107762877710404) (lf 2056419) (lf 2056419)) (lf 136347495645195)) (node (node (lf 3020234789) (lf 9150485886046581620800) (lf 3020234789) (lf 3020234789)) (node (lf 6107603027) (lf 138000521297968) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 972891881070067792) (lf 3326217) (lf 3326217)) (lf 1117002666804314136)) (node (node (lf 8707709976289488437388) (lf 116556688949324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12765696389844703002698) (lf 738665111987978248) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3547567) (lf 1035913683047907356))) (node (node (node (lf 80999653353768227677749252) (lf 125351439925288) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 5570650179) (lf 1130512367248523272) (lf 5570650179) (lf 5570650179)) (node (lf 109412288167125515646877738) (lf 87970863185940) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359103)) (node (node (lf 156132597514260) (lf 105561572507706) (lf 156132597514260) (lf 156132597514260)) (node (lf 114912455614661) (lf 134702926397502) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712130791) (lf 792723699337134116) (lf 16712130791) (lf 16712130791)) (lf 85769020735512)) (node (node (lf 10847144907794593103878) (lf 105559156768832) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311307530389) (lf 138001460740158) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293463) (lf 1071965570347909190) (lf 3293463) (lf 3293463)) (lf 6040502296)) (node (node (lf 11215908654132547092496) (lf 136347495776332) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 23623090256) (lf 7674728314962298044424) (lf 23623090256) (lf 23623090256)) (lf 3490125) (lf 1035913684658733084))))) (node (node (node (node (node (lf 548869) (lf 864785690750451752) (lf 548869) (lf 548869)) (node (lf 417811) (lf 1035944469373567060) (lf 417811) (lf 417811)) (node (lf 7181475939) (lf 891787499318853640) (lf 7181475939) (lf 7181475939)) (lf 3391829)) (node (node (lf 11543879812) (lf 136347495776296) (lf 11543879812) (lf 11543879812)) (node (lf 14161600707) (lf 137997836861448) (lf 14161600707) (lf 14161600707)) (node (lf 7315742765) (lf 972878684514615316) (lf 7315742765) (lf 7315742765)) (lf 3539327)) (node (node (lf 86322065875085) (lf 1035937872303685690) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125705) (lf 138002669240400) (lf 119310502125705) (lf 119310502125705)) (node (lf 206716307161192) (lf 855774096133701668) (lf 206716307161192) (lf 206716307161192)) (lf 109955994943512)) (node (node (lf 57727112241189) (lf 105561572687936) (lf 57727112241189) (lf 57727112241189)) (node (lf 9003002018649834406084) (lf 134703328510020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3522841) (lf 108858631241798) (lf 3522841) (lf 3522841)) (lf 8456421400))) (node (node (node (lf 1409359877) (lf 136347495383080) (lf 1409359877) (lf 1409359877)) (node (lf 12819161239) (lf 125351037190230) (lf 12819161239) (lf 12819161239)) (node (lf 130307497435301) (lf 6272559594774731063308) (lf 130307497435301) (lf 130307497435301)) (lf 3408225)) (node (node (lf 1812127763) (lf 864785692495446060) (lf 1812127763) (lf 1812127763)) (node (lf 125908377215173) (lf 1130496974890811412) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040960177) (lf 101165136936982) (lf 16040960177) (lf 16040960177)) (lf 94561892663307)) (node (node (lf 1319067) (lf 116555346772026) (lf 1319067) (lf 1319067)) (node (lf 44535388921869) (lf 137999715909668) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056381) (lf 101166210678822) (lf 2056381) (lf 2056381)) (lf 94565113888792)) (node (node (lf 1409195) (lf 109958276939848) (lf 1409195) (lf 1409195)) (node (lf 5973401685) (lf 138003205570648) (lf 5973401685) (lf 5973401685)) (lf 3260715) (lf 85767678656540))) (node (node (node (lf 13221798021) (lf 109958276907048) (lf 13221798021) (lf 13221798021)) (node (lf 12953559213) (lf 1117018059967332442) (lf 12953559213) (lf 12953559213)) (node (lf 127008828350631) (lf 972865489838211084) (lf 127008828350631) (lf 127008828350631)) (lf 3391851)) (node (node (lf 117108525670547) (lf 1116987273641558060) (lf 117108525670547) (lf 117108525670547)) (node (lf 127007083520195) (lf 1130517865746268182) (lf 127007083520195) (lf 127007083520195)) (node (lf 811059) (lf 936833391868379162) (lf 811059) (lf 811059)) (lf 136347495530503)) (node (node (lf 11476967587) (lf 126450951569466) (lf 11476967587) (lf 11476967587)) (node (lf 6375989319) (lf 138000118644778) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 107764488159300) (lf 3293443) (lf 3293443)) (lf 105559156588568)) (node (node (lf 97318390292645) (lf 9150611991234194735176) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286937) (lf 792721504474628104) (lf 5973286937) (lf 5973286937)) (lf 3391803) (lf 864776896133988380))) (node (node (node (lf 13422895236) (lf 116556688949288) (lf 13422895236) (lf 13422895236)) (node (lf 106115691389105) (lf 1130480481410842632) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139051561) (lf 972854491232157708) (lf 57731139051561) (lf 57731139051561)) (lf 3506553)) (node (node (lf 1261056275853262856) (lf 9150620983040286703660) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 57729796874309) (lf 1130517866014703642) (lf 57729796874309) (lf 57729796874309)) (node (lf 1728691) (lf 114359947477072) (lf 1728691) (lf 1728691)) (lf 126450951569419)) (node (node (lf 125905692565637) (lf 1026926274868248640) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916739) (lf 134704671424600) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 130854232637534) (lf 3162383) (lf 3162383)) (lf 125351037075480)) (node (node (lf 3154468903) (lf 136347495612492) (lf 3154468903) (lf 3154468903)) (node (lf 14832795804) (lf 7674593206973476683784) (lf 14832795804) (lf 14832795804)) (lf 3211591) (lf 9150539909450900865052)))) (node (node (node (node (lf 548883) (lf 1035922479140667432) (lf 548883) (lf 548883)) (node (lf 20669939732) (lf 1026937269984641108) (lf 20669939732) (lf 20669939732)) (node (lf 15369789603) (lf 74773770616840) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 385035) (lf 94563100737580) (lf 385035) (lf 385035)) (node (lf 55531042021443) (lf 1130484879725854732) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941733) (lf 7674728321559367811092) (lf 1941733) (lf 1941733)) (lf 85767007469579)) (node (node (lf 88521223348365) (lf 116553870311482) (lf 88521223348365) (lf 88521223348365)) (node (lf 119311039013001) (lf 16845635678) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905708437688) (lf 936838889426518052) (lf 136905708437688) (lf 136905708437688)) (lf 125351036780568)) (node (node (lf 26940786647049) (lf 105561572720704) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834291348) (lf 1103500669249847366) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3391773) (lf 114356189265994) (lf 3391773) (lf 3391773)) (lf 8456454168))) (node (node (node (lf 4630618117) (lf 105558888153128) (lf 4630618117) (lf 4630618117)) (node (lf 1107986675349635222) (lf 8456454230) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9003074083391570215076) (lf 7231790286609372577804) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539297)) (node (node (lf 14161191059) (lf 9150449846254446313516) (lf 14161191059) (lf 14161191059)) (node (lf 1026937276696404162) (lf 1130488178931875862) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15973843120) (lf 891795195900248086) (lf 15973843120) (lf 15973843120)) (lf 116553870163979)) (node (node (lf 1564827) (lf 125351037157434) (lf 1564827) (lf 1564827)) (node (lf 44535388872717) (lf 1130507971215212582) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941693) (lf 936839988938145830) (lf 1941693) (lf 1941693)) (lf 116553870163992)) (node (node (lf 26941055131685) (lf 954873079279550536) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973401673) (lf 138004682096734) (lf 5973401673) (lf 5973401673)) (lf 3457325) (lf 774704901707366428))) (node (node (node (lf 581639) (lf 5771984936) (lf 581639) (lf 581639)) (node (lf 35738356244527) (lf 136347495776346) (lf 35738356244527) (lf 35738356244527)) (node (lf 135805189808295) (lf 828753600296828940) (lf 135805189808295) (lf 135805189808295)) (lf 3285391)) (node (node (lf 116558232961156) (lf 954857686116761644) (lf 116558232961156) (lf 116558232961156)) (node (lf 15436677319) (lf 1130534358420930582) (lf 15436677319) (lf 15436677319)) (node (lf 2056437) (lf 101166211137574) (lf 2056437) (lf 2056437)) (lf 1035944469373550603)) (node (node (lf 12013854883) (lf 8456585274) (lf 12013854883) (lf 12013854883)) (node (lf 5436465229) (lf 1103489672657010736) (lf 5436465229) (lf 5436465229)) (node (lf 3514795) (lf 108863999950918) (lf 3514795) (lf 3514795)) (lf 109956263641112)) (node (node (lf 103915460010125) (lf 1117002666804592712) (lf 103915460010125) (lf 103915460010125)) (node (lf 136354006204616) (lf 972865489569775624) (lf 136354006204616) (lf 136354006204616)) (lf 3309887) (lf 8412616103305648078876))) (node (node (node (lf 106507) (lf 7114244136) (lf 106507) (lf 106507)) (node (lf 106115288670369) (lf 137999447818248) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282196222757367775272) (lf 972854492306014220) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3375485)) (node (node (lf 10404224881745549475850) (lf 105558217064506) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 57730333810761) (lf 137999716450340) (lf 57730333810761) (lf 57730333810761)) (node (lf 2007253) (lf 828753601907441700) (lf 2007253) (lf 2007253)) (lf 8456585227)) (node (node (lf 125355399856260) (lf 105561572606016) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933972254741) (lf 16845832296) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 936856480001900612) (lf 3293455) (lf 3293455)) (lf 116554004594712)) (node (node (lf 7449468967) (lf 136347495645260) (lf 7449468967) (lf 7449468967)) (node (lf 8523604047) (lf 7674638242969750470664) (lf 8523604047) (lf 8523604047)) (lf 3342663) (lf 85770363387932)))) (node (node (node (node (lf 1335429) (lf 109955995090984) (lf 1335429) (lf 1335429)) (node (lf 12416606359) (lf 8486529211176512684116) (lf 12416606359) (lf 12416606359)) (node (lf 59930430971973) (lf 972852293282758664) (lf 59930430971973) (lf 59930430971973)) (lf 3391835)) (node (node (lf 3288473613) (lf 1035922479140782124) (lf 3288473613) (lf 3288473613)) (node (lf 55531042086981) (lf 1130493675819008012) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324327) (lf 101165808402454) (lf 69826438324327) (lf 69826438324327)) (lf 85770362912779)) (node (node (lf 121506840682637) (lf 126450682921018) (lf 121506840682637) (lf 121506840682637)) (node (lf 972891882211819656) (lf 1130496975964553252) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1040507) (lf 828759099599880230) (lf 1040507) (lf 1040507)) (lf 8456044568)) (node (node (lf 1400875) (lf 1035933474525855808) (lf 1400875) (lf 1400875)) (node (lf 52232641470487) (lf 138003205521482) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162407) (lf 6980091978) (lf 3162407) (lf 3162407)) (lf 126452293746712))) (node (node (node (lf 10000343173) (lf 105560230330408) (lf 10000343173) (lf 10000343173)) (node (lf 16644571321) (lf 125352782102614) (lf 16644571321) (lf 16644571321)) (node (lf 61029942616103) (lf 7969660049559096819724) (lf 61029942616103) (lf 61029942616103)) (lf 3506533)) (node (node (lf 14161240211) (lf 8412616112101741101100) (lf 14161240211) (lf 14161240211)) (node (lf 1026937276696404100) (lf 1130496975025029142) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007735) (lf 82470352011286) (lf 1007735) (lf 1007735)) (lf 8456192011)) (node (node (lf 12886220956) (lf 125351037190202) (lf 12886220956) (lf 12886220956)) (node (lf 12249124497688531337228) (lf 1130500274902138922) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 69826975227967) (lf 7969786166841337839658) (lf 69826975227967) (lf 69826975227967)) (lf 126450682773528)) (node (node (lf 26941055082509) (lf 1035937872303800392) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106505241) (lf 7674476113383164837896) (lf 48934106505241) (lf 48934106505241)) (lf 3309873) (lf 774704904928591900))) (node (node (node (lf 40133852274697) (lf 7114162216) (lf 40133852274697) (lf 40133852274697)) (node (lf 1432179870104240174) (lf 1035953267077333092) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 66527500755045) (lf 792710505197600780) (lf 66527500755045) (lf 66527500755045)) (lf 3359091)) (node (node (lf 10256777027746147745798) (lf 94566456410156) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 57729259987013) (lf 1130496975293464602) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023651) (lf 118759605141592) (lf 2023651) (lf 2023651)) (lf 8456421387)) (node (node (lf 1351717) (lf 8412616123096857378880) (lf 1351717) (lf 1351717)) (node (lf 1712328) (lf 134701986332720) (lf 1712328) (lf 1712328)) (node (lf 3227913) (lf 118759604551754) (lf 3227913) (lf 3227913)) (lf 1026930672914726936)) (node (node (lf 8707655931444491223180) (lf 116554273030220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136354006204616) (lf 6493992579054663139336) (lf 136354006204616) (lf 136354006204616)) (lf 3440961) (lf 85767678951452))) (node (node (node (lf 1155085) (lf 136347495645224) (lf 1155085) (lf 1155085)) (node (lf 4765294659) (lf 1130500272620437512) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609034) (lf 936836693356052500) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473789)) (node (node (lf 10470252690) (lf 1035933474257109050) (lf 10470252690) (lf 10470252690)) (node (lf 99135754527527676485877828) (lf 138000521756720) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523800679) (lf 7969759141945038684196) (lf 8523800679) (lf 8523800679)) (lf 85767007469592)) (node (node (lf 88859811084653856798556166) (lf 954868681233039424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531270608053633044) (lf 1130517868430622782) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211543) (lf 107759119614020) (lf 3211543) (lf 3211543)) (lf 116555346771992)) (node (node (lf 91880723694654925561987088) (lf 125352782102604) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376071249) (lf 855758702970912776) (lf 6376071249) (lf 6376071249)) (lf 3195211) (lf 85770363420700)))) (node (node (node (node (lf 1597603) (lf 6040272936) (lf 1597603) (lf 1597603)) (node (lf 16577405095) (lf 1035944470984310868) (lf 16577405095) (lf 16577405095)) (node (lf 13134568226422340206628) (lf 5682263784414951669772) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3539291)) (node (node (lf 5436219409) (lf 7379562415175108132908) (lf 5436219409) (lf 5436219409)) (node (lf 97926681115943860034904068) (lf 137998105296908) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13503584176538181550126) (lf 765694404991467542) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 5771689991)) (node (node (lf 8117414157133615939732) (lf 116554004594746) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291179273090748661770) (lf 1130512369127571492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007725) (lf 891813892429758502) (lf 1007725) (lf 1007725)) (lf 954857684640038936)) (node (node (lf 90068884478223274941366282) (lf 105561572851776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215151126) (lf 138004682096714) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309863) (lf 130849266532446) (lf 3309863) (lf 3309863)) (lf 774704900767809564))) (node (node (node (lf 11074117765) (lf 954873077803057192) (lf 11074117765) (lf 11074117765)) (node (lf 11585104751532957909034) (lf 136347495776342) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108203214782563847118798886) (lf 7231799293808627335180) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383)) (node (node (lf 1946361877) (lf 954857684640301100) (lf 1946361877) (lf 1946361877)) (node (lf 98531217785703672605851654) (lf 1130507970141470742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007715) (lf 828753601236353050) (lf 1007715) (lf 1007715)) (lf 1035937872303685643)) (node (node (lf 2886000675) (lf 8456454202) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 138000118399018) (lf 7449747535) (lf 7449747535)) (node (lf 14093884496544902398014) (lf 93465468452906) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 900825483422728216)) (node (node (lf 11068262641749675245580) (lf 1117002666804461640) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5973385241) (lf 7674539163777948139528) (lf 5973385241) (lf 5973385241)) (lf 3473717) (lf 85769020981276))) (node (node (node (lf 79791760605864921497911300) (lf 116554273030184) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1581121) (lf 1117019159479009382) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 101164465848332) (lf 66527500754985) (lf 66527500754985)) (lf 3408249)) (node (node (lf 13745439023113) (lf 94566456442924) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453641) (lf 1103489671180615706) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056403) (lf 108862389174342) (lf 2056403) (lf 2056403)) (lf 8456454151)) (node (node (lf 55528357437477) (lf 900825487046672448) (lf 55528357437477) (lf 55528357437477)) (node (lf 5704933395) (lf 1130534360165761072) (lf 5704933395) (lf 5704933395)) (node (lf 3178765) (lf 114361558171728) (lf 3178765) (lf 3178765)) (lf 109959619084312)) (node (node (lf 3288719403) (lf 6040502348) (lf 3288719403) (lf 3288719403)) (node (lf 12765696389844703002650) (lf 738665112659066888) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178821) (lf 1116978477548535836))) (node (node (node (lf 81000833945388945089052676) (lf 1117018059967332392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6644392003) (lf 137997836697608) (lf 6644392003) (lf 6644392003)) (node (lf 109412288176132714901618730) (lf 7969732111551181389844) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3383707)) (node (node (lf 156132597514252) (lf 109956263641146) (lf 156132597514252) (lf 156132597514252)) (node (lf 119310502125765) (lf 138001461280830) (lf 119310502125765) (lf 119310502125765)) (node (lf 2040055) (lf 7969786163542802956324) (lf 2040055) (lf 2040055)) (lf 1116978477548142616)) (node (node (lf 15503515811) (lf 1026926274868330560) (lf 15503515811) (lf 15503515811)) (node (lf 117112149942421) (lf 134702925938750) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326231) (lf 7969930297422576746566) (lf 3326231) (lf 3326231)) (lf 125351037157400)) (node (node (lf 12953460909) (lf 8456585292) (lf 12953460909) (lf 12953460909)) (node (lf 193520355442768) (lf 882780300064096264) (lf 193520355442768) (lf 193520355442768)) (lf 3178833) (lf 1116978477548781596))))))
set_option maxRecDepth 524288 in
private def p21730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38b45748ad71c6207a42508ae30732260c4988251148112865728343012615a42b5856f0cda196c31185a30bee15e4328819f0272004400681810646036c219844d07e212845764e6782562b42731c68b15b92bae14082c88dfb07341004083839a020a12ac6610bad05660ac8adb046e1bf412a8a6a8dfb1bf40ac88750f2a037c557821d0fcb2b540c68aea8f2b14543cd87390e96094473146fd82b221d456d823704aa29ac0c28ad50432087456e8aaf01be1a2e3cd873904a21d2a12ac0bb0a4a133c26f82550dfa0e241c683cd0b7700ec03542558a9601920acc15914d62b6c05d88750b7602fc12a8ad302c21a2c56c819115d51a2e293852504de047c0328e0d0ff109560ac825514d516ee0ac8a6b0b76095456945bb90ea05843c88e0d00c909563f2806482b32b6c11a80bb10ea3a443cd87390d161e640ac86730cbe39fc22f8195032606343ca8ad915a62b540bf81ff0fca05a20acc205009221d428a85bb0b8e0834120824502b205740c28255033e2b542d2821d0cb62abc2bc8e669d23037c5578ad1043a09bc56a818915b11f9605d85270a4a133c26f8047007e0e3409186fd8dfa02fc06087e48dfb1ddc06186fc8b5316a400986230a8d3a3e0e680869d1b141c745c5210cbe19cc3384e89802a00d409280f69d0f0fa45284e859562038c5374e83832a2baa2a7c54f0c193a066ec83fa9cff13c428346178ce6185a73dc79b0f1639b61f887829ccb12542574875904a21d441b888904a2098c73285d490eb39ec43a8e6d15ba09a456d4e6d824e39ea43ace6d01a621d444484e109aa093411682350e26221c27883eb07920fec6ec85088cc3198c3304e7d8ade024a736c875111239f40968e6c9cfb39ec0938aae9cf7222443a83eb161d181e33986069ccb19cc2e38e649cf308141074e65904a14547324e7783562ce273ac4e109aa08ca739c26715b539c627c83ed0a7d39be102820c9cdb0fac5744e6b804a009c54d8aa9020f02ac08380f69ccb0814120467d8cfe19f47024e5d95ae11d45724e47807201926e3cdc714d537560538e348f3f39946ea812b03e61e7c0324dd5834e39740958e6115e639ac0f0804d094610cc6ea8e469cc708147314e6b8312062c5444e5d83e63972733c0d5014e028c5514a979cce2a5c54c4e69830606245384e67836e06c458b479f8a4e149401a8039006e04bc7138a9502422bbc5528ad101f606dc0c1879e8aaf196c2ab4e659c7204ac5784e358096024c71a80da9cc708340a882408b8b19fc2e24e61813629ba72fc20d1c02141a71ec5a31c7a07e272ec523095d396e1c98a2a9cb303e40784a97835e2a5a72bc03700cd395633685608b6316c40fc4dbd899614846de86569ca7154429f4083807e020a2a2c0930ad615142cd817a9c6719b42d145978ace19ac2af454b8a4e149401a8037024515262f780930a9615c22a0c5970b3e15042a485530bda38ca728c56b0125393e04985670ad615042a285530bd238ce719805e9c9b024c15f856b1c97196c2f44e49827206aa723c13f02ed0b1613d8399058939161a28b529c8711d413d83d9064539061a58b449c7f016c00180d483ef01f40fb85611c7b19b42d94e3b806e019271cc21902562bea71bc0931c6b15e432d856a8b6f15242db4e33800e0afa718c07100e62b5a2bac66b0ae9384602d80931c22154a717c39901b538b60a681aa9c37386c0494e1d9c3a165a715c66b0b2d38a633685889c4f149c29181d903ba38960a381aa8bcb19ac2f24e238cda15a270dce1b0add16762bd864f0b39388606a805b1c3f15d470ec66b0aa515ce33685729c3705d470cc5490b3d385e01a80649c2b1a04323c6730c8d05c62cf80930a9215ba0b5c16b002e05c2709c13f02e916c604985b11c2319ac2b34e0f86862e7a706c52309ba133c01c803b085d382e6d585049c13006400f8168861700ec18545518cfa1544337c66f0a4137be1da88d69b5b13c46d641519bde17120a7c14f02a213a2286c4eb079a14322a7c54f0ccd381e07680fc9c0b13c46f94de59bca1712701c20f1c03197c6ffc6730b751536330854d0bae09822ffc5410bfe0d526fec4ff09d608d42874df58a420ff46fa86708a2313fc27582350a2137ee315854f0bb2098a6fcc14b004137de1fc86071beb19cc3134df38a2e14fa2dec5bd04c615342eb4df18cfa37be33f85b89bdb083c6e6c5211b9a16f26f5c34d0959182633186088c2b185433f858c8b0b153c2c24de98cfe18526f3c6151bcb19fc32e4de389d61432308c67f0c2137862c88ddf8cc616f26eec2490a65376e1fc8dd98cc2198c3144dd789da10a4296838698230d6c1b84c059bae304416e8c049baf0bbc60a82e1180537560fc85970cd616c2177c2ef05b630226e9c5eb1ba3193c2bd4dcf8a4218cc6e6c6630ce9052e0a4814b09d1372e057836a8a2713f42894dc9861a019a6e3ca7f07b22a1a6e2c2fd1b870a04165430b8616019a6e0c52104c219c433985d49b7f146c18d848507ba148430a8dbd8cfe19ba6ddc507083e36e632f86318ce618c26dbc51b091a36d60e08db38a4216bc32a86769b6304bc1164daf8a360c6c1f14dad8a0e14f46d5c65d1b5319fc33e4da789ea0ee4284436986ce0da40104da5897a08326d1c51b07d20d841ee4da1875e0d4417bc2bb05ed) (q (ReplayFast.packedGroup 6 0x2bfa0e4c05302522bc2083c0530262041c0e481ef03e22cba0e4cb3503da2e0a083c05302522c542e380530262000c0838b3316fa2ba40e48b450476151c1a28b988a8f07245a2813f00062ba40388049012615a433685a31d6a068a0e4c00315d201c402481ab003e04e40a38b2717320614014834502e2024c219843b0ace2e443358546820f171c02981290392041c2cd8af1156a2acc0c4818516352ad60948e2095670d2c02480711c352abe1ec8b528b37014c094800315a1041e02981290006041c56841c98696171c001859b04b22b5472e8003009206ac0e48e91003e04e45498ad300de00940c2809302e2159c219843b0cd62b8c2a3c5530a8d166e1a585c700a604a40248071012615ac32d859b020e2bc475381851c25041e1a585c7009201c4049856d0c9e17342b4866d0bee168c029813100e20d2c28a8aaf165e041c5ba83d908ea24ec0cf8a5106420c8c11e853516152abe29c8a958476096a2cfc59f15fd2a4623a893a8b8f014c09481310006026c04a8ad115fe2c3c58a8af7152a0724579859f960a08ec23a83d91275014e029800300922abc55a8ac900e2171c752859f156e06ac00f8147156606145778acf03de38dc0b8809b012a2a4455d4e37886610ec1688ac295df014c0018aaf1592167c55b81ab156a051c55981851d4a171c0388049094610cc563817103da38da0b8c17102ed167e0298ac91d4a2ad42e38003155e01c402481e71c7e2b3c251843315de05dc2cf86230ade024c563c09b013a2aec2548ac69c7f014c5648003155e2b141ec847514a214e471bcabf02562ac2585c48d04fa09fc6de4aef831a2b322e3c139027e06ac55b45b583562bca029c0030b8e014c7338adc80a7171c2da8053031a19665c0812b1625014e06985c7154a138426a80530465151e16582d300bd03c633986590995014e2da812b160a0f6402981e103ce07bc57b8af3162a072454a84a9160e0c9c42840538092029c58283d9068601c406980511c26167c311856f0a8e15f42c580931cda036c0788e61013a014c585839901f22c1c5818e7b060604ec164827500252a965be812b161d171e06984e109aa093411945b581a6138426a8af1025608ca2bcc1ff04e5158611d82568abf155c2da4107827204fc73b40ab89462d7a001c4e109aa04b40978233024e38b475d80ab1d66000a055c07315e5000e716812715e6049c097812d009215e40018e8515fe041c55281e9004a02ac04980f70ace03e4335855f0b8e01f2001c5791d5a04bc0248561000639ac06a81e91c6d15862bc8ebb1d5a04bc024856101ee006c05080d50af6193c2b685eb012607a40f5818116ea2e0c219844d058a2dca2bcc12700a2398473a8af68ac3049c0288aef1c7e04bc5778ebd01f23aec75680eb04b20124049856b0ada3abc32d864f0ac215e42e681b1033203645a683ed04b53af60f481df16992bbe093812f00922bbc73a8eaf012607a457f4eaf9d5a049c024856b0cb615e406a80a3020f2a540838aa49ceb03ac12c8127013a2c1c7578b0495df03e409385610b8f06b40da8aef028a171c0b44561812a3aec756812f009201f473a85630ac20b4c32d866d0af215a406c8093073207a40f58b73170611341674ebb824e2c3a75cc341068a2e445d78eb7889a128a75ac47517313ace1a1834b068e383c251844d17153ac60f88b489d5f11d42548b149d5b04b40938ab09c9314e424f4e3f9cc22bda709ce1302ea38867248af2801b012471f86230b3e05d400680051c4138fe024855b0afa38fa755c34b1c1d3aa632785cc9d4f2bcc7488aee952307245484ea586862b12711c0130126388c2a14b1b9636389459b4ea39d462bb2748c1471d213a8e11d8b489d3b01c474e45e38cb6178a750c14703b13a7e2b882c30bdf17442f741c98392069a74ec25701de173c311858a9d3739fc74cce011cdd165e2cb80929d2f051c0b44e9584de08da749cb3704762d32748c1c703513a1606f8ab096173a145854e8381da1e2273ac049012a39d273dc09515ee2bbc0418a949ceb01f402e8e738aae158a736c0a701a9398e11d819c9b630d841f483de954701cc0ce487583ea09922e3c5270a4a0054021803f01ee0496093812484b3171c12c468b84a209822e3c12702b1133e2938523094306ac0ed425982b204b443a84e109aa128412f84cf046a04bc1198e2d0b8e015434586ef00922bfc5878af303d209642e786230ade024c3cac34316091a2e09680511d0a2c2c293812f04e62ac457f8b0f01be14e45528b15094612a422683d307aa0e1418945c78f161e6c7368b0e8a7f19cc2e344cf82b204b427084d51b6112860ac887509421a2c3a584cf04c2063c3ca44cf8e721e6c28a85d50bb619cc2ee85c70d0e090425e8e7b0a7d1286250812d00a23a145858527099e138426e84d50a462bdc55880df154a04bc08380ab046638b410081db028a010c0b780cf070a10a2250c195162505660ac8aa3094238ec53544a189422b6474188748fcb081470144a182b22a8c71d8a6b094239cc25084e109aa1f94116826f15a11f962508159154602a443a85270a4a138426a8e6304562b54137818515a6010c0658e8f0241128643a84a10fca398e10e8ada894321d47338e6300aa2b740248e75040206b425045658c0617442b244a1955e) (ReplayFast.packedGroup 6 0x2e0c1cc81b31455050e59c8ab7168a2d241cc8539145d020e0d18141025204ac055809b00a638b412b85470476022c1ec808316b1022e5cf8b990a72166a041c0531c5a02ac04a814104ae04ac2a3823b02522ad405381a30116000c718827b07b22ebc54f847502862c9c04181350df9068e0a08129025602ac04e809b00a638b456381a3047209fc2548e9304fa2d6213fcb77174208ec13ec399125908e6055809b047208f62548aaf16b108e6055809d17420f645ca41a3966e12a45a0414180a62ab40298e2d15e6050458a859f161d050e0248029027a16a40d141418b8e02ae0298003028602ac5718eb704b102ae0a180ab0006014c7168e31009205041cd8129025611c455880930ad215b4336864f0b12168c2fb86210b6a3adc28a82390ae214dc05380f3047608f45be8b7508ea0c8c1908a51002209f413f8535063a067a2b8cacf0ae22e0a11cc51516722cfc55b8b45169214e411c8a508b6b2b0c59e8b730ae3029c11d80f28a6f2afc562800f06450e6e5528053028238b4556839a87b70c0c1ab439b95e62c5457f823b127e0e6c49d41a18ae2024a0a0c1430156000c0298e2d1c620124559812b0a8e11c412b8ab1012615a42b6866d0c9e16242d185f70b9a16d41cb823b02821e545cc41418476145423a83db001e253c0d081a3063e14dc0a04ab595920f645624397872e2eba2dac05302863adc2da8b9088e311c40f481eb16e63adc5c144719c5a2ce459e8eb708e12ace58783d916092ac65588eab1d722e62558ceb709522e4419e8b8c954b050c0298eb71605151e5be83d916e9095e59f83d91689050e0a18546836711d45ba4143956206cc12b814300a638b40958aa516722e0c55f839916ea11d41ec8a2a956306cc0298003155a04ca0d9c2570366050c00180531c5a38c4024813116fa2ce45c181eb012615a433685f71c862dd2556c21915f51e5629c825a8cb30e141e845478286096212bc00300a638b471881b30092050c23880930ada193c310825904ae2d2459f854715e5095e0a182590006014c7168e310366012423880930ad219b42d1823b0cb206740d682568cb3050c02982b90272137426a84510301095e0a182590476000c0298e2d1c6206cc0248471012615b432785cd0156080412f825681df2b245568a9f014e03ec077459b927e24d41ec8399158909660298e2d000609642bdce5d15d90c8e23a83228a8f04a455b8b45073214e41ec83f488e307a475841b382860d241a38bae828702ac254814306820cec5ca4143815612a4251843300a6000c7168e310092050c0d98b47174607a416f80930ad6196c2f482bf04f62e6a0d9c143094610cc00180531c5a012417281b308e20b0c15f839904f62b14239c129160911c671885e90bd6196c327856b0af6024c0f48af315ae04a455b80a71c5d06ce02480531c5a000c71884a30866050c1728b4503d2024c2b885ef00920afc13d8b988287014c001814315ba086456d41438cb202ac25184330006014c7168e3100920b94552814315fe04a455f80a707320b0c2f3866d0b122d845ba826f07b2396409b41439c72014a055c1b301562d340958af68157014c0d980ab1c8a2d7c75b8b5106822d4a055c0531c5a06cc59b81e900062b6411d8e310092145404985690cda16242d185f701562d445a9800f1d6e2d7c23a894f1276068c0d0831f0a6e0f6c0a0c14302820c762468dbc801f07a411d800f002203cc18e81a28157000c0298e2d1c6206cc59b81e90092024c2b5865b0bd22d7417280ab057e09ec5a940ab886610d405541b38006014c7168e31009206cc2518433089a11c40f185470252166c049856b0cb617a43ca8473175a2b341628b9a88e7065417284728f2b000c0298e2d1c62078c02480930ad219b42c48ae317222cf4561823b014e03cc2dac3d91715166e2cd8b9106862e2a2cdc34706822e622a3c47103c606cc02984a3089a10cc0018e2d1c622c4c581819505ca11cc1a08b0488e7012472744718366014c251844d0866000c7168e31009211c45798aff16262c0c58781df02620b941a38ab101260e6474f44718366014c251844d0866000c7168e31009204a40958abf020e2e045b98b7d05ca0e641a3854905850e6e23a84728367014c7168e39020e000c71880490a8e06cc5768b151d4604a45678baf014e383c04985690cda1624079839787b22e7a0d9c0490006014c71c8e2d020e151c0d9839708ea11c4239839b15c911ce29c8b9888e30d2c5cc439b8476000c0298e2d1c620124049856d0c9e173412d43979c6214545798ad71c8204a40498ab7168a15a42b6866d0c9e16243108b3f047314e405383d908e611c407983f504720e6c1cb8dbc836738c40ac81b3168a14e452883d9167d06ce11d894f0a6e14e45cc893b0a2a0d141ed80930ad219b42d181a30342050c0a081b28a8f38b4718851515fe2b745c18b3916fa04a42a38abf0126029c2b4866d0b12168c2fb8b7508ea0f64191827d14a20044079827f0a6a067c11e81b3836636f20e4c5670125041e75e81e31671014e029812915e2014c0948b0f00a604a40018ad10b36072408384a30866014c094804900e216d42e3879502e1171e04d809d15ee12a458345b5827204fc2da459b80a604a40c68b128a8f0d0c5ba41c980a604a409881c903da))) (q (ReplayFast.packedGroup 6 0x5ea06dc04b01b5035e02580d681b3012c06c407f80de01fa29dc5170a7508fe28e823e87c7146c1f143df8a360f7a122c51d0489090e28e824284831474120453d8a2e14f2315c6630c79184e33186128be3198c2f845838cc6160a2fcc6630c6516be33985ae8bbb19cc2fc45ad8ce616b22c7c6730b1d072633581c88bb717742ed45c98bba17222e1c5dd0b8516562ee85948b0f17742c346238c5a18aa30ec62d0c391836316860c8bfb18b42fe45f58c5a17d22c9c62d0b25188632a864a8c07195431f45fb8caa17ea2f9c6550be517fe32a8634899719fc26545f78cfe19122e8c5d10ca517a62e886428bc3174430145cf8c4619422e6c6230c81172e3278620802719b400945c78cda1782290c67b0a4116d633c85208b5f19c429045a98cee14822a1c6750a41132e32b84ca8027150c00945a7814e035602580d48b4b146c6d845a38a2e39c22cfc4fd0a19144e2758512885713b4215438989de0e22214c4ed085110c62768430885b13b4216442f89da10ba1c7c4ef071d0e2e277838a870f13bc1c3438d89de0e32287c4eb0a1d166e27e8de28b2f00ec6e4458b80062a1a2c4c003150915ee0018a808ae3000c53f456f800629f22b6c00314ed15a60018a748acf000c5394561800629a22a5c00314cd15260018a7a8a8f000c54441c3838611ce2df839b8caa16ba08ec24703a9046e08e853102350e5e0268e6c84ff188c2e7427d87da234a083c00f09c21354083819d826208ba0acc00f02560c8a083c00f0256151c007826702560c8c1008e170a4e148c72381da806b01bc04b81b7005a01f2007c00f024e003c191803500c903be00e82b48127000c53c4035806e149c2928e88801f11cc716800f15ca056475b8ae3009e0d040498ad915ba000c5358e2d15ae07a47188e4700ca2b4c0118035007606bc5498ae1012e0cac1cd4093801e11cc0018a6b0ade2b42007c00f08e60e5c0498b4d000629ec7168b3916ea149c2918e4700ca2c740ea8037006a152c01d81af15522a6c2b48b708127000c2b78a7a801f0e5c0ce800f00ca152c09b400f833a15b411d84731c5a159c0838e310a4e148c12f82711c8e01940ea8037006a152c007821d0ac2173c311858b01262d4c5558a9d152e03ec3d74093847603bc1ec827f0ae1003e0ce84730ace149c13880651c1a00d401b801700da0b4c2918e2d1c8e075412f856d0476041c7188eb703021524219821d0ac2172c2e785cd0cb6188c32785e90b16169c077800f164604f4049400f801e0d0c1ec82bf0b6906762b6823b08e638b4001819d14f2000c75b8a7d043a29a46e3827d150d15b62398e2d0ace000c53a8b3f166e149c2918e4700ca075401b80350a9600ec5538a99152e2cec2b4c0fb06561ec22b3c39708e638b429385230ace15a4723856d1c2e076a2b6c4e109aa0804137856c8ad338b40cec003033a2a2a2b3c39708e6000c2b3856f14fd159e23983970ad2159c2b7ce171c5a149c291856f04de391c0ed82008adf138426a856d825208b22b5c01f0569159e11d8eb70952159c0018a7d0ad609ec75b800314fa12a45408a8905ba013c0f48e2d1c6215b410086fd035a29c409e8e630b4a196c2f482bf0866128a2b6c00304de29e22b5c00309522a0453383271b8e244a2b4c4a908e638b40018a75168215a401b8039006a152c706803b154e2c5c54c8b3b064e03ec5a3841b0fb515a60018e2d00ca29d22b3c34106722e322a4c04f0d321ad4352815f163d14de16e8e4c872f2bfc58284731c5a0e5a1f9c03900d106760018a751b8e09fc5434093967e2d4c293852303b22a740d88097112a067444e85a30cda15a404983f3173114d62b6809288e7138426a847315a204a4119447388e6138426a8535046511ce27084d50a6e11cc119453789c2135411981290a6e151e0d5801700ca0c8a29bc129072f0e5c579453582522bfa28ac3611b7d11c600b80648737165c04041598af605621cbcb0f04760f6411c4323800629ba083cebd020e2cda190c5e50aa50c7604985ff0acd022e02480750a92022a13fc23b0a7224fa12cca5107da28aa12bc66d0bed08f602480930ace19ac2a9805f000a05c20d9c919123a068e24b8916828701c46ea4141804a0202055c0930ade188c328849e81170ce4024827b05be0afa029c0530125020e29184b480a715ac2ab805e8007000c055809b013a014c56c8ae709520962029c0ab013a026c02981410256020c0458143034606cc5be8b99175e08ec54841b3811606cc11cc93f07da24b20d9c1a300a602ac04d809d0106050c0458141025604a411d8abf17062dd423a81b31cb62dea0d9c141025602ac04e8083034608ec5bb83db16e5068e02980ab0136027404181430116050409581291c5a2ce459e8ab7168a2d245a08539145e0e4c5a1830313820b241408b3b05da2d1a0a1ceb716a212a45c6408b815602740418141025604a404d80531c5a151c12b8ab50476022c1cb8143173214e40d18b97072624d20d1c083015602740a18b9507b62e2a0a1c0830282014c055809b013a022c1cb8e2d04ae04ac2a3823b02522ad41ec84751722050c5d380e30e71050e055809d07b62e82045ceb7047a2e32041c141025604a40298e2d0346020c0a181b3047624ec496823908ea022a11ccbaf07322b3a0d9cb7d157e) (q (ReplayFast.packedGroup 6 0x3022559c60715652dd6247842896e70b7c16e8c1896e303041bc455f95ee08320fcc55f03f12d8627f8de296bf31d406f8c9696bb2d746998d2b086a34d25aecb5d1b0e10dc6c44b5d887210ec6cf46cf8d9e1892321c6431be52d661308b538bb61a1a5a8c18317e1190e3218684969b14cc1f282b09693062c5eb4b47978a062c5e34b45831a06546664b4399a22f440c68cea9683190c2e04b3f8182150459ecad91cf12cee0c4818519f52ce620584548a83030434941778a8205da2d5c13b03de05da24eccd50312334a079c3d901e5079e0f3817c8567011415982b5070a0c5a0cfc19f0b56174424e4b378b52188423b461b8c42186a30ac5f70b7103fe30a80fe966b12341984b2389122c8a599c2d106292cbe203841c964f12ec25e8ae096470a4c231841c963f13c42824b1d881610a258dc48d00f60cde2d485fb066d2c5e1f583dc962b0a8c155802081df00540774b1381760842587c5431bbe0832571c48515c52c2e5858c43064a30fa585c327065632aa583c4fd0a1d2c1653883fa9607083c57fc5c30cd2142257dc16f03b52bde2ff85be95e737fc7374af1880e107a577c31b08ed2bb618d83dc95d30efc573c35d06e52b8e2038199063611f2570c37315bb083c56cc5c30c1d2a462d485ff083911e6548847895af14742d741558a3a055256ac2051bd92b4e545837095a318c42d784bf083d2b3e07d8c46847f05340c041bd9bfe16bc0de821282ab121c0cc866f0b8a08fa0a9c15302aa13a2566cda307620fa455a4ac9828a0602563c26f04012b160ca8d26958707b4728467d8cfa197255fcdb90a0d2aee2038422956f0c9c1928c2e951330dc0718c1c950f010c0674a718c4616d2375c0a3014e307a374c04700411b8e20886d98a0213a2369cddf0bad1b3e6d4853a8d8b101420f469386b60e9c1b9440387220dca19ac35b074e168c1b986090d05034627f850e819b034400a80cc86670cd42c9806f06661a4c03880fe866b2a2437585170b690cce55b86d90dd601c403a83e10c32186c304862106661b3c1ae8a71066a1b8c20186e91bc61b4c26b83a708520a341b843358db201d403886eb07c2186c2fd83330d9e01bc362848906690cce03a80710dd61b641f08de9156e145c1f283330dc62a1c33743338666123c153838709c610a255bc6d90dd60e94038807507d60f8455ac6171567189c1fd4ab1891e12d2557c48f0a650ade275824b092214ca157c2af00320ada556c4dd0a651afe6f184d708550cce19986be9527145c545c60d0b691b9e061837886671bac038807500de1b64362835107c2186c2fd8a8b0665191e1f583fa8807100c32f8a928807100c37186470dce29de2418a76954b181c318841d098a0dc219ac2970669090e128824288072a4c32f86470bba2ab43628a8b051a123c03a806f066610a42018aa4955b1b14549865f0bba01d40378a8b066911ee243866f0bee11ea549c6eb09e22a4c284428389c610ac214804705060ac2555c4c9041d2aa6038807314f12a9e1538dd687c30fac1f0424589920912552c07500e60cb423e86e6953f13c42844a9b8536171c3004a9981920e3254bc40f081a0082549c3b10da529c62408a70952318842d44a8b890a1b9a544c6e7090a1b12543c4890d892a1629084b70a112a0628e866f040a17141224a7f9d16141253ec5fb0c3529ee0ff84b094f308141224147828e069253bc07500e629ba53ace8b0a1129ce038806f01fd29c603a8073091e1b8c3738a6f880e11f2535c35d07c517b602685ed1c963864728800902ed29a600a816894cf0a0417f82c8913b01040424321808605ba162c2bf0642017a06dc04b07320b146e980da8fb700ac04d819505da017a3d7c099005e0cbc04047958082021a37ec30f00d9129e25385328d6b0e4c06d46a58606085c16446998d320cf41a38d788d33363419d8d7a8893110c22484e88cff0f942994217842e08842cec289050e13a21cbc3970b3a05d208bc117010919ee1ae83dc8cf30c1c034467788e6070233ac01b019519ce25585328ce300fc747466d84ee0af2335c5fb0661198e6ca834b1b250746102823e80ff0cbc03f41cf83a2073c2994119823202122ccc01f0565001e0e481a10aa617bc02f8007057911b62758532858314bc25a429d82ee16642d085c70bde17a414e82c1075611b232dc39901b5195e01f808483af176c29041d383ae14bc0e946559b9e108a327c1df0c9d194e29086518bb6098a08ac115022e14ca142c285050613a2327ce3d033d192e2a8853a8c8b16d4321c62307f107de0f08183012e00b40db81f68bfb17f42da46418a86377c737410f807a043c0424231807e021a114c22909b608c231fc34b1c9107de03781f682e301340b84545809a151231ec5171ca5022e1a0808a8a83013c2a0463580e6398a0a1c1ed02850b161a182c48c67145c6d6414180de0502316c04302d10bbe17882ee80bf012402f405b8092016a030c04900c10176024805c80c70124031447f8a3211fa23dc51908f511f628c847c88f3146423c44778a3211da1f0c51b07c10f7628d83dc82eb01340ba408180de02020cfc073033d03ce03880f28583013c16042bf809e0afa03ec06f00f90c7e03a831e857b013c15e42c3809e0b0a0bcc04d02f105f6026817c82ef01340bb417b809a) (ReplayFast.packedGroup 6 0x3d166f483de9e870fa45824f41802e006c0674f3f8c3218246554eef89f20fb47774ae98082048a56ec0c115ba2ba2793c3511e4d3cf658a84289e4713dc4db4ec981823b22788c28d16e917ee0608ae88777123c5c8429186ba0c6c1dd829106a20dc419885fb0c153b0e1468ddb891e10c2623c48f1d85233e6ed8508917f22fc2468485119d22fe4ec8487117d021e04381229183311c46046d989da102c36c4daf8a323c42542ca850b8636bc10648c19e46121424388c09e770fac4534f398a3614645084f3787921dea79ac1f504c136b66d687530ef20ecc5054f3386a238f2798c3d5070d3cbe39483b311a91d4e1e483b1078a1d4a796c51b0a32293a542c669150936be26184bd14e92cd63378de91b5d17f62fe8b349e573cac242848711913cae475848d13fd3ca61d883c5137938f61f48e3d1b45369e6d38a409e4f0f1c5384f259e4a121424388c69e4b23a424689fc9e47236c24689ec9cdb0d642648e6c9e430fb44be4f1f8636385278ec20304193c6e247846c9e3313641bd8de296b32d6429e4f1782ba083278ac45d1ca53c4e16484549cdb39b41c64f118a2e146c5284ad38a362b4a787c5d504c93c1678281009e1b0fb41fc4ea7874e3a9a216c40b08593c2e0db82129c17382c25b84c316053c266dd865f098e2e02783c4bd0abd3c162c885951bbe1484261820e9cef0fac73b4f038a02104c2744f0182c605844094eff80b203a277ec52d09593bee1a883f89c1729d42a184bd1c153b662048ed89df3011c021838c9def123c2564ef587d6385253dc49114f515362a68506957f120c55f8b2e9c2b3ac470a8eec900f058c0b088069de703041b94ef181823a12777c53b1bd60fe26d2c5c31b49175e2fc85d69ddb125c27b853a95a70d745694eeb852e2a92774c46510f13b9e2428d989dcb07d4771ced70a413b860ae88609dbf197c05f8b8c9dbb058440a4edb87da14ea76cc2bb08ba0ed428486650c0610f2717c409092e38ba76bc5db04c93b5657b82129da714041174ed189fe0f446f14ecb9d9616d2767c6d304253b3672c82109d9718342a04ec995ba1502258c34d092a12c2763c34d03e612ca5d3cba70a413b162d486211d613b0e0ab8b909d83120c7604eb18812125c23b49f383e63ac2462c9f30916122446249f391c212344f94ec1890e12144614ebf8762282275cc6370c72170c3068eb90421396e06183bd164e396a75ec18304c13aee1d389e69d7313241bb4eb5890a120c4fa4deb892a37aa759c1610d893ac61a684b49d5f17042e1860d0a4213041bb4ea38a2e3a8a756c3a516c13aae28b8ea49d4f0fb455986929d4b0a5c2448ad29d470fb45824e9f862200ec18b4e9382c23a3e28c840709063a266e7841e966f14642038483166d21ee234845d10f53a166f385089cf7145c5384e7787da289a73ac0ed14f12d1627a8b44978f2f1c1324e719b4628ea736c0bb041d39ae0f982649ccf0ec45024a6f890629ba731c3a7146905460a881d09cc3147456a4de584a239fc6f281d09cbb183431b4e0d9c1a1a0a6f8cdf10a79396e2848aab8cbe37fc3038aaa9cb313241b94e538a2e37ca727c65f0a0d393632f850a9c8b102c7224a8b95160dda724c183087d391627e84509c870fac1f68a029bcf2e3432f4b1786ba2c5a177c35d162e13c46f342e385c60bba720c065062538fe13282550a0d38f61ff8de90c4938e600c816e9bcf379c2834e37899a14ca6eccdd90a1538c653c81511cdd19f633e85089c5f0aec21e447f8812125c23f4e2187da0fea70dc0d3073d384e2e1820e9c1f059c2174e0d8cc239fa705cddf041d37ce2d7865f1cfd375e28b85af0cbe2c7a6eac4f11b75372632f85049b8f030c6dcc3791b632b641094dad87760ef41d389ba9b3f0ec43b74aab95560dca6ccc51709e229d265ece8b0a152d161d88a74893b2d1424e4ac3809a2b0a54ac1e915290e5e0f68396811702740454c05890632f2040c34d180900b60168080972f0b945cb407f813201fa31ac1e90c692aee2418aba828302540a04ae580e201d45724119825e003a01ec03d0231365628b851b0dc1364e1d383709b1b14742d44d8588b6057c24586c49aff006c00a816e9af3140411782c589ca11520f3c4e7045d05de1628176827f04fc0f344759ab235a423a8d3a997b0a5c55d4acf959e32f26b6c4fb09ea13e45314c0585be2eba5ccc50108161142171c2e318090bbe1718c1505de305a171c2e3173134d606183349a67104c0104d2b89e2382c29d4cfb829a0692019c03305ce106c14d4cd589220802668c01905913336244841c99570d741b84c4786ba2fc2621c53b1b561422538ca71080130fe27784eb079d2fc6303837097af0dac2744bd184ca10045e3c6230bb12ebe5d782e905da360a5dbc251173d17d6271838c85f714142fa82fa972f0b745cb4081836e02025d7cd6b05e635b25d6c48f16392e9e2e18212974713d42844ba18256003a171c2e305ca0b7c6cc4b9f8cfa39fa5cdcc0d06562eda57fcaff1cf12e665cc82f105e636125cccd7f05ea360a5cbc2d717f92e562038483083d2e46205842a96a32d445f445f58bea199a5c6cdff04252e2e26484bd07392abe2768aae970713c429d4b819bfe08325bec1611cdd1f963f2850a96f716f473c42c5802200141624b778576)))) (q (q (ReplayFast.packedGroup 6 0x121c48c45fd953e197c6ff8e6f11323b9c44742618a2e0414130868711563c940aac51702aa145c4a68827123624f40ae831b11cd09861308105091e2a7c32f8dff0bfa252439488a508621e7e0ab8e6e8bfb1e7c46c8f3b176d098628b8105051a098434388ab1e4a145c0ebc5fd02ab075c1288f35040a05522fec94d123624f418d85fc84c30a340828a9f0cd2176c32f853f1bfe227c46c8729114a09441308e6f173f06bc0e848a59f2e20944118817090e3c52394ca9f0cbe37fc5cf88a504a21ca473748a5914a2f3e1f5891291b31e7c5db8f5704a236ac1f588d8913f2a7c33285f3113e25266cc848d090e25aa44fc79f113d17f6485891b06a212342fe48ab91f622bc4b68bcf1cde12346e648a5891a394a450c19703a1227e450889f1156368445246879f1e1a1a473c8e7090e19bc2a185f71bbe3ac4737894891cf221c4a682511f491a1e44d88af1026239c474825109ee102424b853d0d021a0c3438dff0c56176c7378ebd087d0556413888704a205525e7c15d107129a624688b986a229c2407c81508d222f23cfc80f11723e8a0dac79f1a6e31640da8cfe9197249424b89268f3f1e7c0d781b718a91e7e62581b119ed1ca628586690bb619746d48e051e6a3e841f5881e8ad311a422e88848243123c2154105969a041424783e5026a04821d4c1a70f3e06c42b4407f805e01fa090c4ed0492048429941058492123c2768fbb020a14cc1eb83f31f6904861248120820b0414148c48f1f6504162478f8705223eec082811301f209bc1358daf0752097c53443a991960ea41de8729120129a674883d714d1052627281491e9129a66608d39190e3e9c6a242919f7609245a6848f052207fc0b289af83560762394c15703e626bc45f81991b690a466d68fbb00362a1c7dd8157169a046c075812d07e60d5c1eb8bcf0e5229a4795879b0ef60a443c747298e761e6439481991c6129a624784ad092a3d64621401b803629a27dec0470851048608c812092030ef44804fbb9f76123c5c884a29f77123c1ab84ac979f2f3c63c4c9983fe07725e7cc9901be2f3a34cc3430d313ee6158840d08553ede0ff81ab03a93d5e7ab889507d61d327dacdad0b113ece0ff8f869f6312147934f3187ca3cc27d7c3691e613eb626f85329f570fac1f68a2c91b7237449e8151149d236646d849711b13db66b68f6c9f4f07a47d54fa19cfe19a42ed8261035e37925a6cfa1169a123c7d3803f02d2103c2144fab84760292449c3ed11253e367c688ec9f5309441314fa59f4a3cd2381c23b0e053e865a6848f1f4210c27d3cb4d1bb535966a28d610a7235922dec2510b793e9657985d49f47203c40448b988be22e27d0c1cd1f0d3e7e424835110b105460cc81509f3b14045f684e89f3727742428a229f330fb44994f9788d2117c4834bd9939a117c4254b3b82ba38c20c1c18317b22cec6774db79f1a28044d0888b1b6e294a480c3c512013e560ae8e6e9f2725e412889289f2308bc05984e89f1b29940cc8950901f3e34234880e9b0f361c5b98d9a969b2d343ca480f88ba203a7c7c8bb1f1b239c2308812976f2edc6214bed84123e325dbcbed176e3d5e44b849711311dbe3b788ec97db3d5c45648cb91960ea246bc8df07d2235a0c1c18317d93e361058020969b2d340e68f8b891e3e1a7c4c4a309653e1e1ab84b49b5713c46d54c4389e2310a695c35108012d360208b4c973f39fc69586670c462e7c1fc4f85890a253a5cfc51709e22e7c1288a7f03460d4424289088347068c48c4f83929a125c4a44183831e060c5f14b4d8496123c276842b09ba10345a643b986122d821d6c3b907593e065fa8d410312349a7bfc3e506d2008406383889efb39bc4954f7b89ce08aa7bcc78f1eef0fa43c34f7587da0fac4344bed9a2e2cec5f64f73808a033a490c91f07e224827b8c0ad015e13a275fc0c11d4d26c64d88d17031a2fb20a8ce6f04a205422dec5bd1cdd383627a89e89bdf13cc51e49b1831606545f1474d9c1a2e0a1d6c3ad12f10ee61dc83ab07720f0c3a24743877a3afa1dcc97107721d0a1d4c9b1077e0ea21d6c985075a1d323b7cdef11790f2e1e083cb0edd232e46583c1075622d2465c8cb076a22ca4d7c3bd135e0ed450440f186b203c24d8ca0b0ef20edc4d843a98eba0ea43c24f6f862e3a7c0324f6d89ee28ea7b5c50108a53d167a2866e9eb72d4c29e4e9d87620f243bf4e67877a399a052c0a51d391c861d883c90e412cd628c8b349e0f3c1c20f4d33882234ca2fcc48b0bf12aee3038eee8cfb13c433e455f8abe2aea2fcc1630a8617e46ef8213041a02ec2638f5b07193da61d883c90ef93d9e28c86528b5b16b42ea4f658916120c47441e5813e07942d84f638c221972602c3cd138129f672e8c04866329f41984edd82c63b726dbc15d03ea36da55ac3b3156a368a7b0c4bb07bd3d7e1df80c11cb3150c6f686091cb13d760608ba69eb70a3421146cf8d9e0fea13ec3eb04f93d661f583ed0ef93c861f58f209eaf125c4554af18abe2bc22c3c5870c5d3d5628d851914893d4e369820e9ea3084c30dcdff0b0111de30d84769d830c6c19848c59d8223127a7ce4706253d362ce82d09e9714646e78c0485231db4148875e9b7303046dc4f498852011c0b44dab8a1236ac29e4f478b5e3bbe31386811ddd) (q (ReplayFast.packedGroup 6 0x30ec2548c350066019e0338c3082eb04a41144067825630b409481ed024e307461c86eb00ce15f470c8fbb027605d40c38c3a80cf1ad461b830719a2019a70ece1d00bd3f2e70e817a8dd30a143744fc998563f1e10e8c1c8b8f064c0198bb085b7027402f40339f8a30dc2cb8c2f1c8e308c61c827705b60cec0948c1d07320af42f385c7006630ca7e2c2b9069a0e947e1831100d93f0e01d806485b70b7c16d82d5176230dc2cb8c2e83d70874615419f83d6067a7a6c4e709b22a3c5468433086a3d346184fc1843230aa7dfc33d1871003660e8a8900193eee7238c229f033cd43698f169193122c24488c89edb219c128881a992f25cc12889229793335c5e480e3192d1ece08485328e3f25e406187cc8de71bcc05f80c10f651bce38f80c30de5323e55b8c8e9c0b3814648832b18693816197832518652be627581ff046e133657c8129099933b627584ef07a533261aa860104ae0c7a5f0c04705692f161928e04899b13340958af8899b1334269822c978713b427584ef074e0ec47b64a3b9476119443645658aca0d525a3c9b11f01127624e8b4717a52d465a88cc9031a2f0a5a8c193030e2f125a4cb5117c233b45a44fb9900e20ca5f0cb510322064c0c38be09f6b12244d14f2389f23c8a7d9c4890b5d2f1e5e383fa98030b7c16a8c009b033c641e840cf808a02a40674c7998260b946c04b35890a2cd2567cacf18f1382e05f8e0a83af121c0eb44778636121423b83dc9f5f136c2728450918308144604baf85ca2eba676c18d032a064c6764fa78a3a3b8a605c43918150b1626d82c49f4b308c20d8c2e97ab33542564b4996922f527d1c0a701b53e8628682b48a6f013c04c85369bcf11940b08de71cfd3e5e248846c9f1f1464709c4850b5d2afe4a48abf0c7212f47094d0388ca340a707c493055a383a7adcf5b1f513e1e12882411f513dee3188b819702131c2104f79891237ba0bcc13b030a05e27b6ca1b02c221927b0c4c7041915ae2b5816e9a33122c68c4f5785fa2e227a9c40515211f9e06087e69e933d647bc4f3f8a0208ca79dc1611d3519fe277824b0cfd3ca60ce822a9a33058c6f74aa5954a37222ccc0170b31340e0b08dee99eb124c2154bdf89da0454249879496a333d45a88bde99eb33d40c481851a0533d667a818f1a310c860a283209e2b0fac5c145318a5a14c40ec4ddd87ca3772787c4f1157d3c2e02283869e130d845764f0787ca0e3275ec1ed02f53ac626c8f7a9d0f025402f4aeb87d636a46f48f610a7517b61498ccc843f060410f814e8bd3009403e414b82960c820bbc18d087205da15fc2fd15d509ee13d8341057d16ae012805c88d700e40b7816902e3124c214411f8252047a008c4370b5616842f4846a801717b415f800b002205c208ec491023937be6f78f090a0d3a0604d81f900bd381e1f483fa9c0b0ce41aa4df188160eec5d68e09008e3c4c0bf81689bdf12e47834de189e6125c29d49f38c1e181c2ed862704ca27cc2004ddd86d20e1a6e7c5c31cdd15e61238578965f0eac5978a9e9b230d0c19e834b1b2136de52c848913f9014e024805280670c940194241848217526c6ce7915b21a4a6b6c3b11a6f3a045d14cff854e33de2498b1c9947037c1074b5396a63ea262cc09f04c9090629f8205048123661e488d898ab12247294c4b85b235d25f9c3e51bb92ede1538b7496bf373c66641cf822e073a5a6c49103fe12ba597c65f0c0e304258bc501020a139411945f5892617d42174b03891e2a061538b1c82a7054c0d54999889a06024a4c483165d00b604b802c8337124c0cd463f83e218fa0dec9490377147c0dd81bd1e1d25262d785430baa377c785826491cf381c6f08e7891b7081446cc0bf160523067a98fa89157321c5f980df1945227e7438a408897136426d80b887af1034152842885c73ee421841db89e23db20aac44b09d1049632f88c1117d04162808454811705542478105172205940458bad055a0a941f28b4d024a0e147bf4125849604940914105969a0554125808b020a076c0b2816707ca3eba082c10502aa092c045848f169a0f94152819b055a00840638123016208dc09781810451066e20781650855022e0aa848f113e2e440b28167175a04145a6806b046e0f5c1588281086606ac6d683571a72355c62e8d5d1a9a2fcc17183270116269c0cd88fe913f123c44f48a5881e048244fc357101f128c25641db891e076c217840f0355152e6b68dee84c33cfc58b41d783322a020aac155175a123c5c8815704c204141468daf0ea63c9445581d70a951dbe1288df11cdd088611084e88d0f06640e0415584c205543b78f29113d055608281550ea6098233bcb5f1791152e4d088ed111625447c681f502ba19dc7ca447b88d232f20aacf250d0e055428b899d133223ec4b6898d0332125c18d847a875315b41d4854a8c8305747d24261820a1904130848f1722055c4078db711d9203e7958a848c8309842fe8f2b101e1904476480f9e5617f4452880f19791906445895102ba1902452cdaf14ea13cc442815d1509227e4458a0112a20574246866b8a3a19022fec51b0a3a24fa130c105091e09845d68b91051a055c28b85fd1e4a22ac0ebc8db03ae3c9445d88e9118e226c6c68351063619aa2fec517153e13c432f8dff0bfa39bc53a8729891a) (ReplayFast.packedGroup 6 0x9442d1439189ca082c1048b1516e90c9e5fe832717f50de65858ca8866316741644329864a0ca432242f18a8612fc20e429d8912121452d40fd81fa0a7452182f1053a27a42428daf074a0f3445c89bc853b03f414e8383066227c450083e90eda02fc63d8137046a3222198c2f101fa0cc41bc831b072207ac3ce4391879a07ac3af4379980a294a198c2f1090a36bc1d288b8859b167416642f181fa0a741d289ff14a229941e689d114820d441f483ff0c4e185c2d280ed129d03f607e8a510f360bc431486611b4d0bc61d28e07148103f614e82f1066238341d2850906621db44f883a50cbe199c2c7862307f60f6405f80fc86630c6c198878e85e30a741bc82f11e921e3c28a878686f30bc4198c485074a382a18fc84b08ca2722178c9f1159a27a214ecdaf10020a743fd84070fc21fdc18d852d074a1fbc1b083e91c7a37ac23b429d85e2200c3f087f7063614b418f87d515021fbc3fe836107d2102414e8476863f0bc440187e1090a0e9423d87ac85e31f843fb831b074a0f343ea8f330fdd0b8609b8cd685ab0fac36742cb93de123446e42c387d62bac31283fa844305841108212853b0ec427a83611b460fa430c86610c26141421a839c84e3122424189ec847f2d446658bd3030a334a11ec297199908ee25f8dba84432bdc21041ef817e37b200ec01d0032032a0f6c0c1017e1f8a0c5c3c9031507ae1f48ab483170ecc1df8a0a82f70fb4514417982f21de41d3878481cb22ac0bd8c7101ca2eea0bdc0e301c22ee20bcc3bd1b3d05563b083bd0ed5053e26c84e7045905360ff82708287121418d83311e1104e60618b3d06f103ce249842e80cf0f941c483091e0d016e1ad829706e1015e27284d704550136124827280670514374402982f200a470e4011829e0602006c447089e13a2005c44502a9001610580b3044100060198001000a30d40058c3105e20ba40f78c368003001461a8fbf1842001461a800d0002019c6128011024e04ac5d88c1f185a01c40f6823d031a30ea006c09d006500060198433001630c40028c3500ce3094026800d00020b2c1408c3300ea2adc18e400d80ce03cc612400180ce309402d8c3700ae30ec0c6818b0002003202dc00b1862019c61282ff187630bc0c6802b00a601d4619405585aa19b2005c17b1842001461a833b00ce3094008812702562ec460f8c39185a02741cc8142800b00cc61d8067184a06346108129024e04ac60e8c1f185a002c09c83970afa37440028e190ab2016c2198ebc8017002c04d8c2900aa12a461e400b829a019c612818d03d630c421c82e5001603ce0f680f31859018e70f806283d7019c612818d029a30cc03a81eb01e630b40f6854508660b3a0f7ca67185d062e0338c25031a30e417a818a83d730cc03a8067184a063461c814d05a60c0c61b80570317018c2a985570aea2b0c6168131025e30741c986eb01ad003602b8067184a01347088071183e04b4006414d98720d0c619413b8a5a12d2030c44d06060b3a019cc2100662ec202dc05b00c2027417682e5186a30bc6e28c30827304a40938c1d0b4e307a079c12b1841019e0f5806701e630f460e8bb100aa04ea079cc1d01e6266461880671762308461581270256307c3758c39185a04e432d40f3802e01945d88c39028a308c014814d184e01cc0798c21024e04ac60f8c2d047607a40c584a9187630d4179809d067a014a0c5cc27184630a40e981af100904e62bb857f1c6617bc0c58139028a05346118c270c6a06b40d78ac71851062e0c08999086630c461d834705ca0a7209dcc21025630b461c8127183e03cc09d8181031610cc61e85a70afa173c31f413b984204ac6168127183e03cc0a68703184d03ce7e48067176203cc02a8059187a308409d8127028a2b243758c39133210cc618865b07320d1c0e3c57f0bde0b0a079cc3b1762064c0ca8c39184630ac614821d043230746168c21024e2b1c60f86eb038e169c6138577047638a40798c328317060461d8999186210cc0c581ef17620b9461c834703d630741cc829d1ba603620f7cc3b00ca165c01c842d1f4a1c3a0c5cc371872266461883910e1904ee61181931875015e09d8a8880ab30ec6158057184a01547e34057886e063402b417b983a04ee0948c2080af07bc610812b187230b40bd85a10ba218fa02acc21025630b461c8539069630ac0698a89009608fc04e8057186a30ec09d818b0c9a392c14e805510960c0c618429d87320b0a11fc12b185a07c461c85390696049c60f80710a6a068475485d1093e10cc11f8a95184d062e0958c2d03e230e429c834b093e04ee5478a8d08663d3410f4069813a014a033c033184100ee19c8279063d00ce01d80671862004461d8033186e3f1461a830b1856391c0328fa5002e087460e8395030210b4435403b80d230740338c3100223f046168c3b1c8e019401d8c231f4a005c0c885c7185230d425486fd030230f461b8c3917320e5429c8a3680d307ac0084067987200cc61b83f7186a0c141ab403b8b2e30dc01d806906160c0461a8fc5186100466128c3b00ce30f4723806d00ca308c169803b030e3e940084067984a1ad461480671876062c0198c371f8a30d41858c2f04ee0b8421c81e100ca391c0118c231f4a04ec14e403398761bf40368c35060e00cc61846b5984a))) (q (ReplayFast.packedGroup 6 0xe8415a80fd1cd906761548537063100f615484a906060e241c5803d0a6202ec4628dec81af2f5418b831f02ea140c11b819d0446089c1268c270a0204ac097830508a2138c06b83a5061e0c241a480bb19b236bc7428aff14ea106473b894486930e9433b838d1e9219f407e40d785a610cc1a48e3b17923d246528d4f1ace035c6b0434989c615fc1a44305860a0c0c5e48f4919b1067628084db03390c5e18b8bd597aa12ca54cc4ef06d23e7218bc503046e309c280834d062e3ebc1168a9916d31424333862308012d9e1f688ce953304a454c4537806e0e2a18bc503063e08dc18b817f02ea1404163830305fa10b429b8a9905c12cf61e48f489533308466c83c91eb114de6028394885b04dc0948a9904590c5e280842c8107020c25942b587da310a159c3b110b909d6159831283d32cf46158dab04a224bc232881c82eb309c28181790a1219a42ed865d0c220f4c11b8d611862357419e8b67063e10cc0ba82b50ff6088c69c8d4500e607a45b48eb7062e3a7c6a68e1717da317413a853696d312cc6b281f304ca30a215acb6916ce14046198eb706223a7c14282b4986714045b48b67186a13a41ac8451057230cc0958cd6986b111c7b741758a060f4c11b817919ae04ac0ba4c33984e14041168d6501a60e8459e4c31984e140c0bc85090cce188c1a68400985f390c50a40838106002c616c5290969309e2788c26985720bc232897e985320ec2328994984f13d459eca3708ca21ca231c9a50b5d0c7e18f8503046e0f543a98d60863f0c7c59e84631ced00fe0ea803f03b10c7e18f846908c62202612ce5701250e267858388984713c41f588ce98430ec41e4878695330f942738bed05522a6260fc0c70c6930761f884f51b5218445c1843507390f2e24683ca8da739bc369868a980b03247bf410582fe041243dc35b018621ec1b94c0187da0ec46214bf387da35b25cdc52d095d2cf61f5863e95d30f0c57449c589de2fca4d2cb3d138a26925bdc3b116f5270e22f89c281ff03fc1f14a6f833229ba193c32717360c941978bb497770a341ca480982c6202208fc12d023d2ee61d889b68a9f15042a7841c976713d47464bb188b63aca4e2c48513892e8e6d8854096f70fa469b4b5f87a2166a5a8c0c31b192cf62448483134d2c8e05f8b7a8fc31f846e4484588ca115c4224b0b8fc2393257bcd771ae20f646624ac58a2e14644e8423d847a397402d4ac3958a2b0a578cdfb08012bbe0bf8f6a864f0c9c5d94aeb89122952574c0c115fd2b662428aee95ab124c33f4aa784960752547c4851d19295628d85429397101411045ef891217ba441c489080a2d7a022c04515d11eb63d6888314aa119c4e5488388c2116c4e347ad909221fc22c88828103020460a8c4b1b05020604087ad18112a2e757820f09861324545439587ca0e3a0a2c4d709b20f3455340d9881e051421540d7872a035c06c446b80de01d46224179831605e21a0c341195a0d0c6574341868e0d0465a4379807205bc205846a8693138c54741c796160de4620832f1961035e1a481c6807f00fc0b7406381c6018c06b41f9813606540fc87da884310140b0842095a70fac1f489bc95a33a642824acd877e289208dc12d02352b163a983b30eb92a562498a9503362c52561c7530f0a0f1c4dd44db89b613942294ab79eca238c2438a58956b1b4c10645ed88b210142f6442188b610823e6c24b0fbe091c3e687c10a3a1fb43ff84850b5e1a041cb880291cf02fc473461b817e39e430d86fb878e3bfa37bc6f709121bea12ac25104a920161f5880484830904131425584c6095473f4a95952a10a2552c489093d2a5654b816708611f9e0cd8f3c8f871f0c061892a8ef307b406187708dff1bfc05f87e68dff1de406186fe951f02e46994a8d905a05844b9433f840a058419f4a8981862b52514c3bd121d082e272820b1e79253e3b984830eed22e624189fe915b25d424b897691571efc0618926802308dc008487b95b20842402c2510cf91fee26d84e109ce054a07bc0b501ed0e761b083f107391fde27a836107d214147b1839c82870fa41a881428fc73eac52947e189123baa07ec3e501f91f5627c8eda8f5b0b746004687890e1a1a268c4651e750cee0c48ac480770c9401d42cd89a20b3202ac33b00a90ea671383a88b5702542d5411d83fe04723b0c0251d0d152e281854a8cb7124432d470389ba13542288523095a0c140ac46eb89223eda374c20b1f211b3e12384a08d6b1244250433f89062bc20f2c33f03c919b62448f4a8a9713c42a5465b848e3262326c2091e051916231887a8c870a04143838c8c7f26cc1f689c08c6b010c6fc45e9836217a20f3c4d903cd02ae29c80aa859b135c27284dd0599186606480c71a6517be14b83bd15490f761e48dd907f50ca62da8ad30c3a0ca41ee44bf8c622c8c24484bf0b5d175e1ac84e31e220dc22e8c3ed0c85173e27c8e651db5171e248867e8b4f0604564840f085516861ac8e1b029d15fe154838a8afb36142eb88748aeb0efc1fd455981da3d120a6c24702991516241848b11590f2e03d8db30389074e0d581d2876b0ed41e545159daa1b12008c011045d127e0b084778b5214842ff85c308ed11ee245816315a111de7b0841e889f3a6454f442d80ae114a20ec3b117450fde1d3805a872f) (q (ReplayFast.packedGroup 6 0xef4159403d88160ab454c4033948212144f4401b962a2a5c214401180d600f424784ed0066004400d82a7176e0f5c27184dd09ae307c783401b803600440ab80430a96036428185090cbe37fc1e98237016235847be8ef11e91010e0198249002200f424784ed008607fc0cd81670356097402681d9001e073a021c06b0a060f4c00d854b01b200440ab8e0901960d3402140cb85a23dba058c0d90a96142433386231b5e02c4284865f0c0e37fc32e844f14ea083426480cb065a244c4888c1d122d032e1b888cb01b502c61fc8c2307da113c49640439b5e29d4795844f119e1ca444940118036140c01e806b0722123c276843108560a9c27184dd09ae05b406c8043002208dc1e980a90162321c6608d611aae3d241ec80c1185d010e247816d0856103c26b83910302097406e82328067006c035803d091e140c06582a7176e0f5c6ed84e309ba135c2078149030200cc11b813100ad00ce065806b007a0a9c5db84e3091e140c00d83d71bb6137426b814900860e2c1c680fd074a055c01981d3025215e4407834d1b32113c6118729112905261c884ed029a0042065c01b0a060f4c0a482230cae053c06581ff048e04c40948272819704b428183d301b203340948acf044a117c0658d990ff908963d387a50a9e1bc20a7c01b0a060f4c0a48223007a01ac0668391029e07fc1238a95159209741398233024e112a0a7c01b0a060f4c0a48223007a0364704814d09ae2dd4146814e829303642818148844700f42478431051a229400d80d9113a1b3c0a7416d891e10c44528b14829b09740a640d9877a0ec406c4169942212144eb414f8a96142432f86071b5e29d479588bf0dce2cbc065845f0f4d0366503845f10b900ce1c8848f0852135c2078133026205b200dc03d00d6123c58e85010776391c2058b03072213b4281814f003608dc04986d91e520f4c0bc80331ee202cc0728f491ac1006e2478b1d05560eec581839104ba04d42bc823102d2006c54380d902363cfa0a7c03d00d62c0c281814f046e0f4c0bc82e0829f00f4035848f163a2c0c2818391113a09741118179029d088e24781ff048e066c4d7414f891e2c7400786d9113a2c0c06682ab077614040b480d916723cfc17f812d02522b3c0a787010fd2153c3f7414f86b22c0c2478b1d051a053a0f4c3b1123d06761de88be829f2a7c6cc865f17e222fa06dca9f1886197c5f88e4281971ed424687dc80d701ac06d81e909e214240a786670c46032c22f8e21136d032e7108840808702a40658043033907a61e281e908be2ee20f4c3b11081053e278846908ba053c5b3886c83cf195c0ec414f88d211741a88854829b05345ba804717da053c119414d89ca05320e9c24d04ce39946d5413389ca04ca0cec43108560ab454b417587e616ec218416d830208aa0a7c48f0b4d053656482328267135c0994149846e0b82099c5a7045d036e2b48bd880d7140c01e848f0a022eb41dd840b008e0f543a9806b07ae3c4c0bf8e470b122a62035c503007a123c0458bad07761d4c1ea80db008e1404158828300d60a042c48b390db2085417040db975a0eec023840b0a0210cc247813307ae3c4c0bf8e471532008400785710142162c16482270ade036c2b04133975a0eec0238501091e0ac414183cf1b5a0a0459c8e470b121b641118215029a0522083c48506363b1207bc2a11efd00f601e8107026603dc6b6814e826700f40838517026605d207bc0f707da053a07bc3ed01ed006600f801902d904ce22b846509122152083c107026505d65a280f6829f21ac22f8a308267220422f8a56820f115c232888481ef140c22b8a3a81af191442286451386210a01ec03d01ae09740ff8247092203dc26982090ff600fa07bc57901ee04a40bf8f3e81af035c1e483b10efe119438640f783fe06ac01f40d7918a309c6d78a748107041c1d4406781da2cd201ec503063e05d406b8c27092a08dc277803d049a019c099814f02fe088c041836901ee3a7a041c083001608040498e171c8e133a0a7c1330a0600f411b81311af104ce280831f02ea140c06b8067007a09346138495046e0b1c75b8131045e079c5f6819d01ef0e942848dab0cd219446144067807a0934281831f02ea035c613823709de1404219834d095204ac098812f060a35e40bf84450446019c2748369055203dc1d2830f06fa19dc7a488ce81ef36bc6138495062a385c1bc81d3118a19bc53a8da90a7a3082033cb6516d62d8c56d8fa3157900f618f81750a06035c0338237007a3adc0bf8c27092a03dc1b4814f05523a7c0698313074a014428481e90cba199c30885850b42039c7a440f78a020c7c0ba850301ae019c01e82371d6e1114613849501ee08b42708133074a14240f486670c460ad47038ee9149104ce27783111d3e0a847ce40f789de0894007800a80cf0c7c06b84a50a02140c0ba8237007a3adc222800f045208b40a78067026610b4150828a80cf13bc07b83e50f66019a114c0d7063e003c254834d007a05fc0ba8eb7184e13bc112812900160da411483a516d108a61548daf092a140c11b83151c2e00e40e98cd7118a30843378da9167a2e0a01ec503063e05d406b8c27092a08dc2778501045608a47588203058a1fec0698daf05720b1c5f682a9007a06741d2850903d2197c32e8dff0c22) (ReplayFast.packedGroup 6 0x21ca08ecbb3146d03ce08e8125092207fc07985c7001e0934732863281e705b473f865f0c6213c4054850318aa06cc07981cf03ca169a0aac3c902a905b6092811d015205b40ce870f10a621f41e48ee682db049424881ff1cfe19746d480a91cce05b427889370f122ba450741e595d20c1208ece7f0cbe14fc09280a9023a065c0fb8e530912079426886f11bcd07de73f86670c46394c0fb86f70fe20f2432341f79cfe197c29f8dff03ee39e453c80bf1d0507de39a8379126d079640c87a31cea21420e7c4d102c22e5448c41b3921e1344426419d83fe047432d85c71c5a385c235856c83130ec41e4878282db3c542588c22824b02a40b681250ab2004468c8d03102905b605481250ab22204472815d150a0ec451b4125815200444628e5281e7140c1e18154819f19142f740a987760006054816d019e000415380f28003140c0bc80010022140c11b8222819f05b40f38ddb051a0044067812482db1d4c2818001046e00440fd41258a16049411240a98152079c3a980a903ce0004008854b0a0a199c311816d039e06246d78e8d033a27ec4d582bb051627c20cec32d080106262a585050cce188c0e786650c0617cc32f819d13fe27ec4b786cb0d9a26ac15a840905ee0aec1d08e3f08820bec0c481e4833b1bac5308da113a105b6008854b0a0a19a42ed86670c4619743088da90cca180c05481e70002394c0d984850cae05b40ce826705760a8412c41b384d607dc0ce839703661f52135c96b1f5224620b6c34902d9096612c83fa84cf19a42ed8fa9128d06767d4819c83ef121420c816c839f27a469589bc834f145c28c8a408153152c00885070cbe02a41de83b1039d02a62a580110a0e199c311865f034e02a40e78e211f35073e4ea8f8f1411069e2a580110a0e02a40d3865f0c0e3b0c60841a7834e121472d87d6834f1b3c3f5419d92221214498416d930612144b1411b924e121448740cf82da06740e78e8c815329fc6eb85191e721b3c40040018776000202bc17f0465000600081e700ad025e27182c51e0d015e2fa81a70002015c0fb826704d6123c6ed88a5012e1e5458a80a90235015e0fb81a70242376c45280570302139426b879504de08cc067811a83ef069c07c80110a060f4c0bc825f1bb622940c08d431a6234443ca81f718dd069e00081e7034e0ace2818178834f0044371865b034d015e09088a50302015a116c4970812112a000c753026600040ff8011034d07ee1ea8d62834f36bc0d384f10ca1069e282865f1bfe32f40fd82b280030eec28180010e02069c249824703ba08b400b8084836b13b4556842a834f069c008850301120f542a581b51b5e3a34159c2b30562236c18f41fb8562121c2468f9510ad000600081338a06022a000c5f50a060f3c0004097826610aa000c8a50352097c04480cd002206d4379800118fe320c642813d03be025c0fd85b31c661f9455146f18f7602fc39645f587761bc2079c3e501e60b142fa470183ce022a378c4a316991bae28c8a8e8dc722746ed46cf81862c9c555850485670acc3db467d8a3216ba33bc21b001d195e4848fa912b519467958cbc8c973db4416431f863e1c9a1e0c3c119551916244848b10150de61f583dc85630ac439483788c7f0ecc71045ef901a123442945ad8e423cba2b8c5710e2a0ecc43841c1838216b479a41bf8b5a06fa2f4c85d10c62134784885e854b20cc41582a51059169e40d85ef1031168675a8db68b133aec4ed45879cc6286a2c2c297110515fe51f83a7144115c61e483b10e19010e0218871074e21922b4c0df0001159e1428bd684530f4c1144559919215622b0c4890a4115664fb848d11c90c9e23c832701be071a2a8cf8312a1153e28b864a8a6f31e41798b73180d14c61f48a488a132b343ce43358f2e1e0419a877482f705ec52683e91479134e7d587e307d2290a262c3e913d1089e64a8227182d12961ec8c0e860b1c3c182871488f338146478c8c88d739a42b3444f95861d4c22744399a46038c64e406980d2014c04a8c5a886b10d421b84391aa510d668f84351a5111962328be5086a2faa232c4371815036e569863e8103036c040445d946a291c1f88a5c889f0f1c1d7878488970664117442d8b0e03a220cc9531c5e25a21e2c6e31a663e720b6c4f309e205b21d4c4f309ea26021d0c4f51db10bc6283865f0cc218c4178439d898a0dda1c4c48719790de6242888e856b146415a434987da3bea18fc487090a1c7218bc483090a1d9a188c0bf0426063c07443058e161f8438442c58192031c54b42b9831e3a0215ac4870b5d0ace24287b085631ca444c42a5877a2c2a06bc0d70f590a8627c839c85170ec43fb4283812a17a2115c4b7045502be1bf80ae8503104c577427380e211aa11dc11307060332003c04f000d08c628e8558845f146423c422d848e1baa0bbc2e502ed08ae28f823a8053061401441e983d20eac1e18730845305e46b1422580220892113c0df197508966d78cbc84470f4c6b141e7854e376a0ecc51d0a3220920bdc3eb02f5074e1ae8aec839f0ef479c416d877a287a0a7c3bd1e6d02ae1a580aa829b0a5c4b7414983ce075206dcbaf172e2fe41738c0281b3102c1eb84291e2605fc01e40cb88162ce41408f12807b0a9401e40b18aa21f52057c0af1ee501ae24987e68087))))) (q (q (q (ReplayFast.packedGroup 6 0xb468e8be30872037c64083850256346c012804b013201bc5958b2d1a4e00dc06681110226129a02ac02d1f86347201bcd29086a02aa01ac129199d00960168d1d1f862f8c01282f31a4d009601b80f9189e00b468e8fc317c6009468b805519de060c01a8e7305b5015601b80f9189e00b468e8fc317c6009468b8099008e0cec2aa8e55050601f468a81ad1d2d00de693802d1a3a3f0c5f18d17189e026466789b1006e0bcc19d87a10ab615742db85e11a4a0cf41aa807b026e097c0fe403785a6345c0168d1d189e01bc1a68ccf17c626c4012803705fe0f0c095806903c6346a01bcbe3199e00be0948438805b00b416982e900da2f8a016cc4f005e00b4282832f013200dc0d685650f5d00de282832f01320d5430085e11caa01fc667820104da2cac0958d1b17c601240378b2d024e04a465f81a1087203ec0f88c811a5208ec253402d805e2f8c68b8c4f006e0cbc2b18141005a06b40d884d519dd00de68b84df17c500be6278065007200dc6778c811a4e106c036832f005e015414d8d1f0bc60c1c14f836f1a450a6e667856300fe03ec0938cbe80ab0cbc0178ccf04ee0a6c2ef85e51a4a01541cc851182523272284c58101d1141619e8d2488df10cc008846e89bf155c19dc33b0ec113560a38d148977004468c4229846e08a2041c00f0106086404944b99496146c4fc8a5f090a0c6c3378de91ce1074628e85210b9219ac0ab8dc103a207cc0cb845e8963003c299421184223ae42e08423073b18341ce41c184a20702239c33d0686363a02dc76900b61e42235ce6b0969117e2488aa688a3005c33a444f9e0221fc0ae88e2883f055c05443c5973e15321bfc5211b4a3a32150cdff0c0e0f12145cb53072d000648189bd06fe26ec15089b510820a2c4db845f1d36055c000437f86fe37f44aa437f86fe26f21e2c20f09923bca138c1f504e10e1e32f815715e50dfe481828b1e4609447ad828b136e125c4dc42a18542058442042a192060a2c4db84051cde16fc2ff884108b63ed420f428b854226d414589b9092a268c59b831b13650d9e76782648543102c15088b519ea055c4d189030cd612144dc42a1835a0dda145c841051626d44dc8407090605844de8367137637f44aa82a103e607d4257849111690d9e0088dd485730d3453842a18da6240a145c50108162eb422882bf1ded09c60ae868708e63e5202bc4e709b2015a133c5db1f5107ee0b381650041077e27f8236839f053c2844177868e05da0d7c839104e0944445419f864a2f1413c8a9a82a7087c10a800a827b201c7dc815d115104c677088cc823b0044063c501018d032602380410941031e063811d01920a34285865f0c6225243338623039e1224138864713fd0326064824b0922031c1f284ef1f5a0e3208ec3a5072a0a346108f0f0311032620a88c5018e03240988519039e047465e41319a060a82064c415118a37ba063c0c704920444281823719b5031e06484ef082a140c098837f018e08dc0a981fb0c9a05bc2198d05035635a46ac83451a7611d409e8d19033d054e281841502620dfc063823709de032414680bb07ca2dbc32684a702a605bc0ef8d051a7635045fa81af027a026c0c78abf0c9d077e0648064818f031c277826682630f9420a850302620e1c26f81df01e6171c0b541df87ca0e1c1b380c9046e0a2c0bf8f7e826303240988503082a0df40ef823703f6031c27783c504060e9405d8e030a1507ee3818c2483bf07ec079413189de031c1be84150a06099c11b837d082a04c400f8255035603241f284ef00ca024c2538f3105a62fd46a48d3b1a0a350401581df035e0ae2098c37d018e0324277861917da00847ce817f001e04c4769426781e6099c12e800e88970584404444187d62f1a1e4c3c91cee28da20cc2d106250f560088df283c3055c3354177813607840bb43c99cee14c20e0c1f503810b8622783d505c10a2e26c828a8787347c1a38d24845f153c1174097854e025c21443c18b1619fa1d8c3cd0a210da62718e0f06d10e861f58df715cd0de60ae887a845f29947c68a63081208ba1bbc5011be10d2629b8d86863f0b346e18428860b222c22d8a6285f7234406187b885ef058c7ae42f189ee13e443642c582c20a860b18810803b0074321429d8a3a146439c428b89ce3ca2137c2af010109ae311863e81ef03dc6ee426784aa18d212cc4d51c6d095600f8e3882ab140c0aa4225882a088e0b580f284171e2c31f8a2a84130a541e041fb969a05aa0f2c0a903ca07ec4fb801101e602a40f281fb12ce095448a41fb83f607940548011041213d474684c30a321fe446c8790841302a40f281fb0022394c51b41fb890a02a414e80a901e607944c9801104aa250a0fbc29706ed079603381e51a0607dc28e80111d1a13d442741f7923214645a2891083cb019c24189ff00ce004407981e5002239fc33485db09e207dc7d4820511b21d020fbcbf31221079673f86690bb61f147d487ba80cf12240088d031b5e3a3425d84f510de20743d3806710d1073e17884b9096e2a420d9c0c1174505160a2850c820f146408340d995020362055c1f10155067627c85d082db03e43bc41258412082a079c01101e504761d28bba81e703cc054811d10b6076414e8124823b02a408e8d03053a22e208ec9f71eaa0a7408e41259766) (q (ReplayFast.packedGroup 6 0x187c2e483eb00e6090c35785750d11091603880730b8a091435d86e104861aca122c5c51bd201c403a807307c20f8c12286b6821b043415b811915c907ae6fe81eb0d1910e624286c883d737f436e807503d61b5221ac4850d9910be75081dc88530f743c8441987e6151a0b7cef902dd104e37f8c74826b14846f685c3040a084c413815d1135013609a804c87f3116c28a421182c2122414b8210878f0f1c1df89ac873f2f8459943899c2e391c0ee42b59afe2a1a159ca37125e09444bf401d803a0b220c4c1890a320ad415980111d3a02a40ab837f0ea60a9c1d280a90a0612042438a810b5a2edc0b3840d00ca2cca15ac189090600447298c2084fb004415a8b1f04fa197a15acdaf0022235c1c4889e84fb0fb41f5827d056a28aa1cec51709123ecc32985d50a7209947638df4847b101411e42b98a42195414ec5c31ec10a6e0608a8a821f050c39a80670e7a145c0878aa50e59043e15c810f053602c2087c261053a167c0878736853b0a7415cc73502871ce439681430e790a76033872f08b61cdc39882610b360e941ad829d1d4a1cb2130c73b0e622dec39941438e66025439d848507d60c6c70a87370b362eb41d2828d04c21cbc0a280b102861cc204ac2b9090a120c0088767012a1cb215cc67d09e20044727429b88ce019a0eac161042608841ce85c082bf36046f140b181621d6a087c45b00cd03866e0866b0a4207cc0ab85c911420752058c39f158a02c424a80e10922043c08b875f0906125c3ac859b095a0e9415c410f816212541cf8ef70ebe125c3ac8bad057e3912070c0b1092a038408b848f021d03861cf8dfd0ebe1c6c033815f0e7e1cac24380e0821f12bc1fc8200816302c408b810f166d02c6000829b0e361d7c2438ac501610fe66fe839e85370e7c6fe839f0336123c0ba83f9068a166c58e8157074a0a3414d86f5026e371c191803d0ea10a6e3af81750eaa043c14d82610ea10fe63af87590eaa041c3a743c582c2019a1d5c48307a90e7e3ae875f002239fc32f8f8f0e9d09b631881611701019e1e280670e1609b438a83ab0e19019e1cf870f0e121224136871500ce047438884571ca61c5a033c715073e1c3c033870884db0f141d287090b361c44386839f04da1c3a1e2c7170e1a0e7c387870909123a8a1e1c163091619aa1e0c3a715750e7e386871707820fb41e184fd0e220e7c38943c3878201546f143c18ae21c541e1865f07821c221e1c0110a150f067c78712873f123c02a8de30e2e135c77684290d021a1414686070c460e7c5db82db0e120ebc77d439f8e160d6c6c9426d8e26122438b819d892e0cea065c0cb10c2219c28b83ed16c20e941fd86271f662132065c4ff1bc60e94065819d0a8209b41a4c48113e506761ad87170e1e3aac38440cb9bfa20b438285410c0e189c31f883a80ab015406581d910ce1c5c444885b090a3d7a065c055079a0b6c38b885b111207647d84055891e0fb402a8bad09fa067458182db02ea032c1ab83491d6e12b20cec055175a0a341f6848f074a3bbc3038617182217a202ac3ed1bfa123c1d284ff07823b44777860700aa0a341848c11096a20b40f98bc680ab13e41f6848f086210a402a84e5081e0d340c0819d07f2093431482330c26034c1cf835b0c950f0624783cd02ea0c7c16d83ed06ae0d221bacad509262a1c7b9842e86df391c5c84355878e34aa082c413020902662798098868b102c67a40d98a02036219dc51701610b8e2428ec082ab05542c441b9836e06e478242db8002205c38382db167e20fa16dc0010e0e0ecc16d829f07ca0b8c414824900da212c11a809308da120475142e390960004145881685b7212c3d08707000202fc31f86271bfe39e440b429f853e055c41e8847090a21240088ac506fd0a7e41e8849158a02a408b884b032e3ecc32f429b81b60f020cbc0111cfd045e4828117032e37f44ab41979086065c4e482510c8222dc4d281d0832f27243e7819712ae09445918756832f37f408bc9c9138e004474d815703ca27244e380111d36055c08b80f312ad045e4e489c709e2004428386690bb6197c29f8e9b02ae09446f2868b078a065c0f9845f116d005600a81ff048e15e408b89ae8513102456c4097891e025c045428385462c7213bc4ff0a1909b676484c31d95010617180410d6907f66d8837483e3058443b41ef83de1fd20e0c5171e8d068620386548307123c04b4141839612ba089c2670a4104460888343069635f2088cd7b068a3622087c7550eb60c6c3a740fb9f7a10aa070c199038102ae27b8b58813313dc27d8a42812b13c4283865f1bfe01fe3cf80a8805f00bc41c407d9dba22040ae88e480f70e9c751406998b2100201dc3d900760fe202ace4716ea3d3c14484188097138c212838c806f1d0c2bf40358d8a18e42e1820d098611da017cf67110d00b64c0845b12fd00960128f491a490096667803517c600bc0168c4f006a2f8c04a804900de00946908ccf025604a46928d1b193a00dc16983030612347c1e18d1d073209dc15e8e4b1ca207c40f18d290952345a01bc02506ae348201ac0251a421bf401a8e3b190100d66918ccf01c21442016ce17005900960128e17004a00b6667802d021e3202016cccf17c6037c2884025805a347401a805517c610e45338c4f199e349402a8035193a) (ReplayFast.packedGroup 6 0xf4002808f0cbe37fc73789010c0e0044281820d042613245d687c3079e0a346ce8371124100f60028377011e197c6ff840b0152055c276850102ca0da401e85251e3a13a201ec0a902ca055c002808f0cbe37fc00883690832102c2768501007a13a4273820316260e32002cb03000a02a4047865f1bfe055c73781e9011e197c6ff81571cde140c1068261097a3bc40ab820d098639bc448891f121e12345a2400583120044249836f0a8e102c14180a901ca33fc047865f1bfe055c737801b09da3e740358dcb000a0044281826107a6089a092c08f0cbe00442d78e530bf903960b380a880130dfc25b84c31cbd001e004800681bf002471140538012014a059c0090639004e0048012814300240e4409d801238d2014c0090b6100964fe88c70332246a00dc40b16ea140428782a3004a0aac5f6850109da102c014810500220eec72380930db2109c00d80b3054e0f4a014c0250a0213b4205801105fe144c1dd8e4701260a8c1558bed0db202cc1538566804b102c09080251aa20b4c2198bad1ab209ec2f58dd105560a8c2058e4717ea04145b784ed0a022c540508f9c804b102c01282ff16e9009606f8b6f0a02102c276844d0dd201ac5d6843306022fd416980df089a00940728d5f013a00a468282a71ac6144c0c58043028e2d1c69d8671027e317c71585530b550396205812481bf037c205850117320a04072812585fa2dd2072cd5f058e102c229812505fe0c0407241259ab2102c0b88d4919f60c9423a8b0713f903962058b6f09da144c18c82ab1f3a2c54059c0b31ee2039403940df833e102c0548d5116ea391c5fa84271ab20b4c219827b0bd6374409282a716de102c27685010db2159c050cb6f014202cc7b88ca71916037c06a419f836e357c0c482d3082a358c17f83071a922fd4015809d033e35620dbc3030312358a0cbc29702c2122410884c70992108c72e81f6829b26540a6897a82fb29f41fb411182c220c2048c93b1f1e244a046c11114a602344e08091131e0ec449f8a15145e2cfc3c740918222294c04689c102fa0244524417d80120444529808d13821b7c0a2878f142a0efc0b485d50c4e0994131806908020fec0f1833d1cfa14d413f85cb04b62cfc1fa4091812209dc50a4111945e107432f89f11f1e2942046c879011a294c2348111149205847bc89f08223023452980a910f2023452984690222142c32f8dff02ae065a046cdfd02fa02343c78111036e28540608a2f06b606fc1a2849302ae2c7414681fc837f28bc50a878f10f2237c0ae81b2836f263c0be808d10f21e3c16989f106aa189c3178dff0bb621d446f83450926066c0ab83f3163a00f473782390b150236524808d02fb05f4524887902c205f45248a4d032e16fc2ff85ed13e1065e737893e82fb21e43c7805905a6123c0ba8879149a11841698a2f063e2dda0b4c0c1054104463c783b7145d024643c8161145e06cc3c7408d94a2120c6d7808d142a28bc765878e811b166c1e689c110f2119c7494061811a024408884a902d20d1c1a1805102fa352c15f830300c2351c5a381eb1ab105f6001817d0252337a0bec303187e1a920b4c343037d04461a58347011a02441a180030222198a048c343069632e40468343196606b41a083430952328465b8195036d02361a1833d196205a40018343067a023434c82c902fa3552046c6991b220d0c19e8d5505fe0b4c0018343067a02340488197086611346b784731a5a00ac0c68fcb00bd04466ad8111173a1a920dbc1b718821e546548303196e07ae17682da836f06b40db81b11936051c64f41bf825233920cbc2d102fb2e4c10b4169867a0d0c6c5412d97d2302421d8c1a821b1f7c4f389db16a2246a085ca030ee20ecc50a81691d4503fe737810e80eb39bc30a8ae280e71dac3c687990a36121418d85b50c3a368c3c24071819a04dc209406f86ea3822004c06f00e20022037c073001200440378a7680e70024039807180e21bbc0cb865f0c2e01d41f086da80e70024008807300df1924330806e80e7002407f83330a3201cc37286c3032e1214745407387760024008807500e6389469e40ff80ea01cc204847f086a11f2047c01100df062428540099b2a0024038807500de1a5c34883e10c3a16d434a8009090a1a3a037c07100ea01bc04786e101fe0d8436b408f9b2a01c403a8a730b1a16546f483e10a421b6c24286c080730e9c777400980121bb400486dd0a3600e430e84390b6900e603885a50da900260f5808f001201c4039810b0072090c29f85d51f5100e6038807300721aaa085c0090d4e01bc039869b03ea05740df8874811f002435486ad00e201cc718815d0d3900e659d86a280130434139806f00ea00240978c60801301d4037810d001231b41f18c6880130434037807504e604bc630812d188231a41228399072631946338a6718c600e40048cf7079100e6139806f00ea2a7412582cf1f2e0c1c0858f490ad22ed2004c06f00ea01cc6298009011e10cc2268c5118d6106c0be8c491c563a442a98c570fb62ed401c867887c714e412283e90dc1091635c86d704a21ac2086c10d15ca171c0388075048a1adc37086d114d6187c2e48aa8848b36540868ae50b8e091431283e30d8219bc24286da87c701c403a83e10c3e17241f18aa90d590f8e038807507c2))) (q (ReplayFast.packedGroup 6 0xe6c6ef80bb041a131c32a80dd017212ac07281c5065e0cac68440e58166223206ec297051a02cc225809905b610540b5819501ca037406d83251a15039645981f5027d0376059844b082a05ac296838f01b6343437e8bdc8173120467e832b038a2232059c52f00aa148c2968f96813337f402a407f9e36045a02ac0550132045c562808f0cbe37fc2d7807f090a02a43cf88fe80ff01fc484409980aa023c32f8415158a118a042c1e3013e02ca038c29b00e5015603888bb121626fc02a801512ba02143e980ed1f0e274a042c08b00ab045c02a89a880e3242c4df807101161f4c07681d7139d01c61e1811680ab1224485866b02c20a7a020c4171b8d006600c839e806737f4019403d88ca04b2019c03304022d8424784b5095e3e2c1848bad094500ce01980850816128a019c0850816135c6f1840d007a0054125809900820b44019834d074a066c0c084e509c603d406e82330172093405d805516ba060c19a40559e922bc4790813f11fa2cfc4c3403d802a04dc04284dd09ae378c02083e7092611b4019803d039610c41848ed0807b06b400a808509ae378c01e807100661bf40cd840b03021272020c14506ae00ce04284dd01ca03ec01984930862066c1258ad5008100ce04284d701f6124c0ba80e50336102c0c08de3002a04dc11f8055006503ee24980e50862021426b819b081606046f18015035a0c3407d8137047e01c401e40fb828a021426b8de309260394218830d09ba0a341d2819b0816060400a824b0d6a2f7c11f805503d204cc43489f319550396042840b081a059c21280e505a23902072c08509ba039456a8ed081cb021421284dd1562072c557819b0816060400a81c9059a01b409b8081037d02160728493010a05c4293810d01f613b427f8ed109d20f5c5f6410d89b2057a072c493085602140e584b5077205c2042c10d01ca124c07d842b1c8e3b440e4846d010a020a086c493085605c41eb8f19021a09642368de30a1e138408c838503f619dc05c410d82e20e045b040e5892610ac72380e502b22b52072c493085605c47238015051a055c27684ff1da2378c1c88309074a2ac40f981cd010613a4072810d0bae04fc08582650baa17646ff86230c8e3df2086cdcf0c1d03960a18db9027e24ac4908bc6813310340cd849303f600840648430806700cc00a849311e620bc3e3809902ae10c435f828d074a04e409f81450002186c3a24099802a258c4c184850cd623ca019c03d002a124c0d6851d040a00cc58781570d7e0264038403381ca00cc591824101da1df2019c251006503963eb84850fd50266102851d033600542498b0f02ae0eec2188181026e165c11f4071874a147402a81e910de213c34f848514e2194c7d3834f06a6093c014403d8012006c6d7803d01323ab400a849300e2121447c88250f7e27cc072832d06a21b9c4848145023501c600a88ef10321eec038834d01cb10045e886270c5237fc2c18311028501c600a88ef1dee2ac424a81f304ca174c6d487d5122100f6004801b007a3ab4538403d802a0d3477b8ab1092a07cc77188fd067623ca004c0a902ae00240548157011e199c311865d1b520044072803d0312152c568809900e238840c540999f0a2472038c0711c4224c2038c485179e378200dc015003606d4086819f013201c42de401b803602640f5866b00e3055c0f3807083d725444998551067504364a684851235026600a801b013103966d7808f0152197c0ab8dff0b5e004473782131156046c24283bd01c902666d784b9013204340f581f7129a15447cc84850a9d07de0fb81b5090a094451f87ff1a6a28820fbc5af1cc217547d4871e83d736bc4a8819f10062a245124071802a08dc170401b802a124c11b80050776006c0458e470126036403841e980aa20ba0e4c14507cd06fe16d80db168506de28c84851cb106d64b684851339067e500848514c905260a481ab002e02142174015848e124c276819b05222a5412e80150961060e0cf818b030606d459f828b143d06d64928ebf1295060e0da818b036e123c4a583ed037e1ef41f281830496025c78d81750b1506fe1f683b30c7e2f1c31386291bfe160c1888822836f0ecc44b894b0a2e06dc3de80bf0c7e06f4313858f020106de4a585170306241c5348916836b062c145851d036a1ff40c189fb139a3c9c2428a60836b239c046419f831623dc0cf81b7040a123c6ff85dd1cde39e40ab80bf03ce1f2c4ac896907ca0d446ed81b5106a265c146824b1e2e0b8c45341b783160ecc2478eef1335067e59f813e8317062c25c89e3011e197c7c78a38831728e44f184850a32062c51881b7140e05140cf8000836f278c0db8a39090a3d7c3c041b78a3228e20cfcf270f01062e0cf81b70316281a0dbc86d147a145c13b800108ce2a944f1418b8f0203040c5886c833f12e4047865f0c6200444368161172a28e20c5c19713c500260088008827f25ec0cf813f12ea25dc4bd88ad09ee062c2a7419f87da25c20b2c65f011d04fe4bb897b0a2e23c409f897900220f5474d848302ae05920c5c48512c104fe4bd859b074a23c40c588a30922067c09f8e6e833f055c1dd8a8c8317121c335815702c605961dd8972827f37fc77789708267015442e406b9cde3804047400580d6001409940e5921e1b3c3dd406b988e) (q (ReplayFast.packedGroup 6 0x10400088311316119c19f88f480c7010402180631bfa1d1a031c08d00c60fb4020806b0085018e020804300c601ae6fe897c80c70104021806300d609dc09f406b87662acc2a040639bfa010a023c3c107ed0106023806b00c601040468517008602e424581630b7a025440f88750baa11ec233807e812b145c772885e80d70104023808d02c616f449c857d103d01060208095011a010c04c8047013e058403583d107ca3dd404d406b80860f34035409f813e02342de892c813f018c04c808d0082025475f83ed014200041e883e5013d028602183cd0215027e020804305a6026e15b806d0b1502665b08042812b0234469828b1129018e046804700c61c8c0b1806703ea1b4c087407f8b3e0002031c1ad0eca1c8c04680410f161214087825103a1017e12880e0808f0234021804700860a2c02f4043811a025403180430132018c047865f1bfe39bc0ab80a900fd026604a80630a2e0eaa04ac099148a018c047865f0a2e025204cc063011e197c05481571bfe39bc49d40959f6627b203fc0630022291473f865f13d6121456b406380c6291c0f8807e8123122428b8655053a158203fca4f00c6291c203808d0a2e27bc2448041174e19b432a80bb14260a341ca83a509a62c12031c9ef00c612145274063927a018c0208015131a0744128808c80c70b2c49e8063097207841dd406391ba24f4165808d045a293a030c29500010156133866880a73b7c047404980662622020c061006601043f887a902c2023428b8049174e120c3f9404980821be403087a900661fc4046851703da09dc02980008083023428b8061006601043c4806702c201540b682770002119c02440558a2e2e9c241878a80830184031808d017e230403f80410002207c05f81611ea21bea020c06100c6023402a807f017e145c27f81370a1a378c035810b019a0e940b08f5f008231f203fc0bf1182017a035c033019621a2031c0550e8e015403080331312023428b898b09061f2405f8111174d018602a8061131a01544c5808f0cbe3e3c4b2406180c6018449e406380c2023c048865e80c301840ab806b0cd6293c24289ee80c30794046828b145901560308dfd00aa023c32f808d0a2e018c1f68015144e3ecc4ef406380c237f402a808f0cce188c04680110e9a125453d834d1ed20ffa030cdfd00aa023c3338623011a00440c4827d04160f7404a405f806624da02ec1690c4d015602a8a47127a0814796807303de12244f74055802a24f446e887702ba0b2c33540538fb2119c5524049954a1d92023c033144d010e0088e53090a244a015c09f0801009e19c832504f2332200cc4710301001e0038e47004e001c02a852900320c3c25a401981ca0064003805509da14ac2758529164a113c70b81dc804f01b40034019899a001c02a84ed0a5613ac2948389044608da003cced000e03b427684ef055e000405980b0800f13ac27783d30032001c076831500aa13ac2778047008601fc58c81951651001e015801905a61334076804900aa13b42778ba516aa2de45c7809b03c60d1c0508553062a2ea4077819502ee017c0038b31004e0e647b9821d154100ae09580e51611006616980ed01b6015417e8061003200ac5608f57170e2d3c5c2839301360654031812f014e2b7a015c24d00aa14a4257849509da13ac277802b17522eac565809902aa0e4c14b8a0b0c66053a015c05502562bd40ca8b0909de13ac021401981da015427584ef00322d2c5bc80d316fd006602a80db05fa03b427584ef00323d5c5a780d317090066076806101ea0b4c024805509da13ac277802b00322ea45658b5b0726038c04c81550136078c14b805d141a154c1f780a0803303b403080f500aa13b427584ef00322ae45aa83930132055414b801114150066076802b01ea0b4c27684ef013606540f187db03f2014c2ad81ad0686173423780191642106c1e440f589de01542758b57174a2eac069c19500850186266821b00c204a4586406180c204a457e406181b603b402a80d305a603d401580fb16aa2ea404d819503c63a04030805281f703ec0948b1081f703b402a82d301f604a457a40fb8056026c0ca81e300a613ac27783ef039d03d617e8129160103b627584ef01ca0f4c54140e589d613bc0bc40db80aa30b2023c04709da13bc2b540b385ea0bac5c440b1970a0bb45d440999cce161a03fc4ed09d613bc0218bc302c2399c51a405589d6026474a807f00a9026602a8011162101fe0088b6c80ab13ac276805515f2113a02acaf909d613b4277816b02f20f4c59240018166015407280db12b208d4000817b16d5000605980db01ca2564483820501320004058807f138a1f4405f820f139a09ac2e040e58166039448380db80aa00cc02a859b074a269456280db1609039605980550066045c16d8b7d0b8237fc31185d51f5227342cd8001074a381c04640dd89063d7a05cc48b05ed026604c8b5f00a9026602a80b901620b6c11a80b3135a25641e380c102d216042ea80e904ca065404c40b981a2015204cc05505b600cc04c811681670154019811705b6116c04ccac5134a127a03fc52f0a5a148c02a807f016602e445e809912be274416d8271121902e604c80b912a602e405988b102c6269c0a888fe81730b6c059844b082a05ac2408ac50b52150c24f8ba70cd6) (ReplayFast.packedGroup 6 0x1402681ad001206fc146804d0152122c09c85170caa101c01b400580022c0c045889d091e0c2c04180d8800300040d780050272066c0e082a70011001600081af000a00a406b81c100f20054047407981ae022c0d781c10a2e0d34146802f81de02a458d814e8053145c00081af051a0a9c00484050052060c0714029854e001400081af0012116c026808e800b00040d78517069a0a3400280d7038203bc045814f1636006c0544005800206bc1a6828d054e002422d80ef0122009c00281ac804f1224099825f0a2e053c0178b1b04a60cdc7d98df500f217541f7802904c900060f4834d051a00cc27f82771bc6009c0e083a510d6220403382f102aa0fb41ff86270c5237fc2f8861300020e8c5c58ca283d337f40c581e9106a2214145882283d3062c5b083cd1bfa06fc0198a5713220a2c4a041e587d60fa408b41db85a60af2000c2f90001075e16e8000839f0b6400041cd85be00020e5c2e9000107261798000838b0b94000405980b200020e0c461000106fe2338000837b0b9c00041b985ae00020b6c2ed0001056e1db800082ab0aec00040c9802e03220a8cc971439007e019801e812f00cc04b414984de00020a2c11906ee06ec0c481db0371050e0048405035a3a22088c2930001038e0d68654803f007c00b8fa10b31037e18d8040818f0d4400040938ca604fa042c0f511ce053a026c49103fe091c12e804d029100c628c85af0d0216d431185210bb6046c0a8815302aa1f542d18ea307da099424c83af010a0ff2002c055003600242418519000a012458781610271001602a801b0012031c2488483000a00c4049828b0219024e02a801b0012031c2488483000a00c419d8495073900c620384830a3205b408e815302ca13e41f6833b1cc20814335849b093200c46de815b1bea0d941b1835301bd001612580550a32045c002805f02cd006e04b801a80ab01540a2809302860a2c08840098012038a024c0090091006e004801a804b002401241bb80123e62039c00900e500be004802e826b002409a41b9801208ba0dac00905f506be00484b8835b002422741a3801206ba0cfc0091f3d066e0048304831300242a8418380122ada0bdc0090f9905e60048f9282ef00247c1417580123cb20b8c0091e4905b600486bc82cf00244994165801223ea0afc00913b5056600488c682ab00244f34153801225b20a8c0090d8d053e00487aa829700243ef4145801226720a1c009147d04e6004888a82670024350412f80122342096c009115d049600488ec823b00244d0411b8012280208cc00912a1045e0048a42822b0024512411180122532086c0091235042e004889a8203002449440fb80121f0207ac009104d03ce004880281df002442c40ed80122352072c00910e102a6004881281270024532408f801220e2038c0090fd901a6004886480ab002401b801501c601543ff80930b8e28844fe85a1052e01c202ac009008201544a64037801223a401b80e302c62adc335894c806f002451f806914ca025c24780371e4a0702034c009129a002403987ff040a02fc10785c10c46299431f8a3e80ab00244738072804f116400040118b4200260138009002a023c32f8dff0152055c7378daf056216ba004c0270012009c2818125011e197c6ff8011012e02a43cf811a80230db428180110451009e02a802700d2004451983ed085101a60088e7f0cce188c32f81891c42009c7c789e080ab009c047865f1eaa296c70989f6804f023c330802715d60102013c055004e0394034811d018e00444b7896312d239fc32e8da907da37844b540c78126171a034c01103ca055c047865f0c622e54034891880ab015400889e909ea141c330804111722952034c1e5070e023a02ac0111cfe19746d4865f0c62009c02a8483172a055c0f280c715ae24440d18c0080ab27941cb8918804f03b4047865f0c0e009c0008041041204fc1da805513ba20144874055811e12fc32f402785a6023c32f8dff0cc201040928aeb0906009c42d8b7d1239009e047866101da2bac33485db0cce188c32f801100aa243c40c88ef14520bbc1368069004d0156076808f002210542688055054903b6079808f0cbe055c0088631172a03b44ec822b1f6503b60ab8011011e197c7bd82970c622e545c680c10ed103961128165011e12ec0728125090623ac02a889881cb36bc2a285ae804f009c611409381ca148c12481ff03ba385c04940e59c8e024e049800f04d20c8a071ca59008228d422e80e281b7036c0de8f0481c70d846df89f481b706ec08085910b26377c2ec821303720992069c35d0651032e5de83d917f50206248806a80a7020400040138026179a016c98300a625fc4b18519019620bc0168aa48197101c28c8489000a13f406980cb0ca9034e14b8293027e14340004053806600164c28745000a034c4bf4005800a014c2818096800b00141d48503027e0eb4060841f1d09034e0088983011e197c3188b950197058441740538f8e07940ab8052800f001c0a940b9800e0cc2006c0070019002e003800a8167001c22440b1800e3e72053c007043d0286003814a813f001c08a409b800e3dc204cc0070c990256003859c811b001c339407f800e0a12035c0070a65018e00384e8809308144a8404387663a8a020c0431bfa0104021804900c6)))) (q (q (ReplayFast.packedGroup 6 0x38ec044800300d20174038801f0af608540bf80cd01e6042c4cc800b015e0c4a085cefd0af603ea00fcf410301002600f8008809301240a6410380920aca080c04903bd03f6024854481f70adc00440f78092054207ac049027903ce024820081df012466a40ed89fe0022072c4fd0011038e1e6800881c301244b740df8092264a06dc04911dd0366024883281af012409f40d1809225a2065c04912cd030e0248136815301243a040a580921d22050c0490e95025e0248836812701244c8409180921c62047c04913290236024899e811701244cd405d80220c845ed8bef03223052001c08900a2000c046805d01160124004807103be004415a80a1079a02bc18c408b80e633cc0c68d0e80bb002401283cd00e20e940338033010601740458540811b00240018051011201c427f8215011a023c057807f0db2003413a408f801201c404480510006023427f821506320c4c1e682c7088e003404d836a811b00240538181015e3d041e683188117181c3138f0c81130224649405d8092002442e806703be378c1d2805d0801022663b812718e601041ec8c90810b0e9403c4083809201dc09f84011cf618bc24085db08d501e66f1800880ef3ab4004402d809200b203ac42d080100a6024802880e701cc69781931c762f9a039c187030a38ec60a407181a20022019c00900e6219c03384ff00661434038888080e70044440885b052e122414d806680e3216c244887302b6031c0ec8a7080d309dc0044065801200cc430405f80c2075202ac16d0372300a026cd83039e3052002c0050a8d009e013804b009a01540b68091177d01566b783d9198501360e481bd0195012e02581c9037a2ffa025cc1302da35ca013c02715ee072c05440499bfa0022021c161036500de06081690a1100c61f58f768053040c09b402596c2002200dc59b0011005e244848310ad004601980098022002400d80488023005c0088153002e0044096848d023a00940204011808205c40084025802e00940188054804b00940f281af1e3e0152012c00900960122008c0110012012408c811703ca025c1b0823101e5004600480490022059c27c83f10a9e05dc58181448023146c0894009802201cc0048517005200dc0218024801305d4004811b022e3ecc31380730766381c02040378ca600a2017c489005d00a600b802d023a0fb40a981650012122427c85170ac218f42e18e6f02c2068a012c11704a2059a00bc025009a06b4034805f006e005c0f9805502ea00a41e58db5033203ea00bc04d00d200940d6816b006e02240398017008207946898d0117ba0654042401780ca005c02081a903ca313468081b119f101a6012805f005201240268025035a00241f2805501f2017c01b825f00d205d4024807102ce04640dd84f9067617e431e8ba70106126c05240719f2a08140cc85bf0abe035c310832b14dd01a607a8075008100960128049009a012a02fc04d02e100de024804d004a049401b804b96060dda01bc04d0012145c0ac85610b8606b4737810a805f04447a94025809a00bc02f8121081e0694012402f80be01246d7802f006e0ab474b802580be36bc0178025008100de6ed8041028e009602a81e51b2e009469f402f835e012404b8069005e376c5ba804102ae138c025838b01fa05c40398037174d00be024828d054e00ba034c049012e11443168ddb03ce0a34017c1c1005d017e0ba804d030601540d78009028606bc22d819b033a0392024c0490116013402f80770201017e02f80c100e5017e0ba8049009a022c09a40498116012402f829b00e5017e0ba808b022a05e404940498092017c096811d0a2e04fc04581530cde17dc03c405f8092047428b808b02ca37347ca808e809301c40248101022a0814128806900be04ba034c11504a2022c0e8405f9f0201a2024c07102ea022c0248491049619bc2fb805f00f31244146829700122eb421881af03c201540c482890081017e0ba811b00be0432024c08b02ea0a3403c8b0f0cd6012403d816680f3055c6ed81ac80e3022c04680c301b201c403c8ba701b605740a740798a2e130c06f813901e60e9c1bc4071811601e428b807081b304940da8ea701d901c606c807100f603ca06fc517022d030e046812f0116045428b85af0baa21d4034408d811605d4046811502260402046c1750116150c30480c3011a1a4c0b340c3811639840ba8491011601e4061825102f60382045c04101be022c08640df81be022c0af40df840a2b7403940d98186036a03bc0770cd5035e7ca815d038502fe1f4818a80f301e408a40a9998e366c1ec8d8e805f067c0174091981a0f64609403780aa00dc06f8ef4811b03ec06181008117121402a402981de0434014866a804b0c6c012408386b22cd40204079818603ca03bc12f02ba01a201bc0bf0295009e60c84a51781005600a8ce119d207145e64015802a07340eb8bd2802b2f2c0e48ce2800b15bc0eb857a8003001400084fd0a1a0d5a002c28d0002001400a830905520bf40138029001205d402a8011034100a60b08008804f00241a6813901de145c013804d01522c6c014814e804f03bc09c834d011e009c014c10501ed00560028009037e005400480ef0912166404781390a2e0d34146802701220cdc07c83e502ae06b403b817b099e124404681dc802b) (q (ReplayFast.packedGroup 6 0x2940478491010a05a400080d7007200b2004c0010032002c0768011003a002450e83bf0019002627b8009010a0b54020401d8022002c3c987910082041c3b3400d801a28da00cc00b003200cc0088067002b030400a4013808205a43138646800700040058003006600444728793143a023c03e80c103ea0d9a001c013003a03b40338085018200440678002803b004400f800b00260084128810f0182004c07680850046084c2e0860d0039008e005815d0082230c08388e08043002427b80ab0a7a07d434086830e4a37fc31580c1041e084c26381911c91007e008800b01ea004c05280c10426170430680ed010a007657380408033000400580648027002c00980010016004409840138002035c00484f70ede0044491400b8002002c009848309122762009c0130032116c28b849e803300040058013109a0004244800906762172009c00b0026000443340138002116c0b0801313b9002e00580c1003a1db400c816108b6004a00ec00b018200640b0845b0a2e161474787688027122401a400b803200740b083f908b605845c684050a3e272c0058213051e0a642dc85c10c1a004c349878680271a0431d84f7001214ec21e801f00260d6c201401f840e0d7c265401d803203b4042801d08b605845c68197080a007c210828f05322c9c10985c10c1a15041b9835f13d2004e340863b001214ec21e843f068e013c0b9801303b5007e31b86390c1a170c766401d88b6101403082208033019c07680850066006414b848915262dc200cc06700663afc427401581b22304410400f8122058c15c400b837e017a002c3eb0081000e72c84c109862b82000c069000a0104001800106ae002c1f483eb006224d447387ee8017339c67581bd19b9000600280410b76002c0008bd319d60fac01880590065002e01283810b760014001801d0029000e1ab802500da0104002800b01760e1400180c7001e012c675400b80160f9432182c8801701b400a800586ae030c00382cf00da00140038f890b8e03ca004c4970a2e125400f80ed00f20e940118009049a002c24884ad069a2bc2005c01110fa204424586528013125c00f8023002221f428b800903e6209434585db0ac2215a004c495092e007c0118009002221f42578b9b0a46124401082c500160944412400b9a0e10dc6784009802221f4004800b095e124416285bd1049002e219801110fa101400c882503e613dc219851704a2081434585490baa03c4005402381da01e41d28011092e145c01181c1004e01643c8802f0ed1009e24a8497003e10cc0768079074a008c03681c1059e302401e815500122fdc128893080470044034802308b6009c3c8402380461e443bb8769047a1e0a011c023004f286475f8a328047145c24f848913ca3afc4ec4021802205ac24881410101007e00f8497012d007e24b80a1003e00b40aa81c108660164167806d1811007e24b80ed002201a403c80d7005a0e9400f85410c16181c2ff8eef09022ec406f401f8022145c05280a908b62a92005c0a700e1002610c8070800f006c003834d00220e9400488c51b5e29c2004c01b000e0f6c08281ab00220d5c07180c3069a0e941258491007e07cc2548703013e010435a8157001236bc00f800b00622d0407f401f81ae2bc4771848901ed002e1ae80c11de636e41d089f30091002602a800f07fe189c6ff86070bf603fa003c071000e0024563813a800f01c40048ac7058201c40048ac7096a01c4061800b01ca148c003801f042a025403f831300a5007e208801b01ca11541638a67050e0f441c680290081001e03884810036030c0058009002205ac56380e5000e2d240338021003e038c30c8f128043030c0058007090201c400d8009002205ac56380c300162d24033812b003e038c08f82c9162d007e01985170b5e175400f82631ebe3db2005ce171c76049c091400780e205fc29180c300122b1c0728007004212cc222800a800f01c410a85230012006c56380e50046038c05c805306f6001a011c07100122b1c259844d018600440a48313024e0112003c00709650026061800907ca2e8407d400f87d61312004c0c3092200245d0809e8013039400d8011018604ac004824b092204a400780810476010401184a100ae0262011c01b0256003c25a8127025207cc25680c301f200441d281571c8e35fc12a80271e9e0dac22180b30162080c011805d038e0c9c23c80a3006203fc06a85b90b8215dc6f4860d0c46095c2b980c506ba19ec0e98cab00760f7a02ec05500ba00b406d8b3f0151017655a826480ab035c22089dc801312441258009001e03240d5809f15f5013628b8e59018201ec3b140298052395c013400b8136002c043401f81ae03d47ae400d8a8206cc01b860f031e3b5a005c0b7016a018a001c04d003601040388003003e022472b857b020201341c2837d001602e41c1809909ca02b40068f13003a017426d8495074a395c2bd802701d6042403580ef00a90176037816e80ab01c42bd800b001a2d241618032803f000c1e880548017007c005400d842a003202ac01b009b01c408080790112000c1678e57003e1964005401f80aa0132005cbfd1aea07146b54003801600cc034808300060efc03340038016000c03a8066801701a40448e3b001602240018011056a01cc5ed400b8112) (ReplayFast.packedGroup 4 0x62c75f800b805a0a2c00540178006062c0038029074e00d2003c003000e005c00f804113f6146c05f848901a5005e0088a56800f001c0c5400580ee0012003c3a500360e9c00f40058022002400880070a2e00f4006803b0062120c0028b04801b0fb475183fb178e120431281f31b52173a003c011004e005c003808f001a0062003c03d001e000c00f800714da00fe00e84831e86010201ec037004f004401a87930f0e009c1e280398f3605f43b6403580420094008807b090200e418b860700b50096008877f0f060f14336876280430044012803d078a19ac08740178022019c0198037006a008400b8ea28003000479c403d8002253a01dc001140900d6000885c80630004504402f8002247a016c00101ad00a60008774804f00043bd402580021dca011c001142d00860008860803f000450f401d8002288a00cc0011439003e0008a0c801700044924009800200b400480d70006002c2488041001e0064068804701150066000802d01ae006c1d28c110c0a181c6f48eef1b46038418d808c801f0004016800901ae0a5c02483a71dde181c2a080a880170004016800901ae03f4005829700920e9c026400b9b5e000406b829b001d002605280010006024c06f80d701ca021406081b70195000e000800901ae000c005801101da))) (q (ReplayFast.packedGroup 3 0xfbc2c0862703c600ac07480e7017a0272003c0110006008c0138018800b014400880130012001428b8015000e006c1d2800d0062120c089802e80270014003801b074a004c00b8005802a00a4002879b003a010c01940058022002400a80050a32120c2d785d504ca00cc0ca8e92805300543c3800f1482069c06e4017800e006c1d28034802b00440038f5500360e94004801500321e4c51b8f5f0692150200ac007002e019c0088015004d005e0038017004f0044004801b074a003401d40178022001c00d83a5006a05a42ea8017004e06cc081402780220024002818f04c9005e00882630011001e0018007002e) (q (ReplayFast.packedGroup 2 0x141e280390f0d000e07680850006001428b8001004a0d6c03d8ea509061da2002c005000d000e002800100060044000877f00f60c5c3c840078002000e1df80368003000c000801f0016062a000c00700360e940008009007e003a004c0050042001c000801b074a00b4006803109062c142d78ee30ca6) (ReplayFast.packedGroup 0 0x40088003000a1e4a000c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21730 : (runProg 6 (evenMask 217) (s21730,get4 s21730 0) p21730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h46 h48 h64 h76 h79 h84 h90 h91 h93 h102 h107 h109 h112 h116 h117 h120 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u111 := (R (R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112) u127 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s21730 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5053 u117 117) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5752 u102 102) u127 127),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R Z6861 u116 116),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,Z3690⟩,⟨⟨Z270,(R (R Z5182 u84 84) u127 127),Z270,Z270⟩,⟨(R u65 Z1689 65),Z6012,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2772,(R Z7097 u28 28),Z2772,Z2772⟩,Z3882⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5522 u93 93),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1848,(R Z6318 u16 16),Z1848,Z1848⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7519 u111 111),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R (R Z4750 u76 76) u127 127)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5620 u107 107),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2173,(R Z6596 u116 116),Z2173,Z2173⟩,⟨Z3433,(R Z7824 u111 111),Z3433,Z3433⟩,(R (R Z4871 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5109 u84 84) u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u91 Z1377 91),(R Z5784 u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2584 u58 58),(R Z6886 u16 16),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3754⟩,⟨⟨Z387,(R Z5236 u102 102),Z387,Z387⟩,⟨Z1740,Z6102,Z1740,Z1740⟩,⟨Z2851,(R Z7242 u101 101),Z2851,Z2851⟩,(R Z4181 u84 84)⟩,⟨⟨Z702,(R (R Z5543 u93 93) u109 109),Z702,Z702⟩,⟨Z1895,(R Z6378 u101 101),Z1895,Z1895⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7592 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z1047,(R Z5652 u127 127),Z1047,Z1047⟩,⟨Z2213,(R Z6680 u111 111),Z2213,Z2213⟩,Z3506,(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5129 u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5813 u107 107) u117 117) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2637,(R Z6911 u101 101),Z2637,Z2637⟩,Z3799⟩,⟨⟨(R u26 Z456 26),(R (R Z5260 u102 102) u109 109),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1789,Z6202,Z1789,Z1789⟩,⟨(R u57 Z2943 57),(R Z7358 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4523 u102 102) u109 109)⟩,⟨⟨(R u1 Z828 1),(R Z5572 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1990 7),Z6476,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,(R (R Z7695 u28 28) u116 116),Z3318,Z3318⟩,(R (R Z4827 u76 76) u102 102)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5686 u109 109) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2256,(R Z6777 u116 116),Z2256,Z2256⟩,Z3569,(R Z4977 u93 93)⟩⟩,⟨⟨⟨Z165,(R Z5151 u84 84),Z165,Z165⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5865 u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2676,(R Z7003 u101 101),Z2676,Z2676⟩,Z3860⟩,⟨⟨Z550,(R Z5299 u117 117),Z550,Z550⟩,⟨Z1826,Z6264,Z1826,Z1826⟩,⟨(R u121 Z2960 121),(R Z7469 u16 16),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u26 Z879 26),(R Z5598 u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u57 Z2095 57),(R Z6536 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,(R (R Z7763 u28 28) u111 111),Z3373,Z3373⟩,(R (R Z4849 u76 76) u102 102)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5719 u102 102) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2319 u46 46),Z6807,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3633,(R (R Z5011 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5061 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5757 u107 107) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2518 57),(R Z6867 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1701 65),(R Z6024 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2789 62),(R (R Z7134 u28 28) u111 111),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨Z684,(R (R Z5528 u93 93) u117 117),Z684,Z684⟩,⟨Z1855,(R Z6334 u16 16),Z1855,Z1855⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7552 u101 101),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R (R Z4757 u76 76) u84 84) u102 102)⟩,⟨⟨Z976,(R Z5626 u109 109),Z976,Z976⟩,⟨Z2185,(R Z6622 u116 116),Z2185,Z2185⟩,⟨Z3443,(R Z7831 u111 111),Z3443,Z3443⟩,(R (R Z4877 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5115 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1388 91),(R (R Z5791 u107 107) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2607 u116 116),Z6890,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3760⟩,⟨⟨(R u65 Z415 65),Z5241,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1753,Z6136,Z1753,Z1753⟩,⟨(R u120 Z2914 120),(R Z7266 u101 101),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4203⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5549 u93 93),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1930,(R Z6394 u116 116),Z1930,Z1930⟩,⟨(R u126 Z3204 126),(R Z7596 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4782 u76 76)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5661 u102 102),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2244,(R Z6694 u116 116),Z2244,Z2244⟩,Z3524,(R (R Z4913 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5136 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u126 Z1542 126),(R (R Z5827 u109 109) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2656,(R Z6953 u101 101),Z2656,Z2656⟩,Z3805⟩,⟨⟨Z484,(R (R Z5267 u102 102) u127 127),Z484,Z484⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z6224 u111 111),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2947 57),(R Z7398 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4547 u102 102)⟩,⟨⟨(R u65 Z845 65),(R Z5579 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1996 7),Z6492,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,(R (R Z7746 u28 28) u116 116),Z3326,Z3326⟩,(R Z4832 u76 76)⟩,⟨⟨Z1105,(R Z5697 u127 127),Z1105,Z1105⟩,⟨(R u48 Z2261 48),(R (R Z6783 u16 16) u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3596,(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z5157 u84 84) u107 107) u109 109),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1638,Z5964,Z1638,Z1638⟩,⟨Z2686,(R (R Z7024 u101 101) u111 111),Z2686,Z2686⟩,Z3864⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5308 u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1831,(R Z6284 u111 111),Z1831,Z1831⟩,⟨(R u121 Z2964 121),(R (R Z7481 u16 16) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4703⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5603 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R Z6556 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R (R Z7768 u28 28) u116 116),Z3384,Z3384⟩,(R (R (R Z4855 u76 76) u102 102) u117 117)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z5724 u102 102) u107 107) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2402 48),(R Z6816 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3645,(R Z5020 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5069 u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5764 u109 109) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u121 Z2547 121),Z6874,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3716⟩,⟨⟨(R u7 Z316 7),(R Z5225 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1723,Z6036,Z1723,Z1723⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7158 u101 101),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4091 u109 109)⟩,⟨⟨Z690,(R (R (R Z5533 u93 93) u102 102) u107 107),Z690,Z690⟩,⟨(R Z1865 u116 116),(R (R Z6342 u16 16) u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z3120 u128 128),(R Z7562 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4763 u76 76) u84 84)⟩,⟨⟨Z983,Z5638,Z983,Z983⟩,⟨Z2194,(R Z6644 u111 111),Z2194,Z2194⟩,⟨Z3454,(R Z7836 u101 101),Z3454,Z3454⟩,(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5119 u84 84) u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1392 91),(R Z5802 u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2612 u116 116),Z6894,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3776⟩,⟨⟨(R u65 Z424 65),(R Z5247 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1760 u102 102),(R Z6176 u16 16),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7278 u101 101),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1945 u46 46),Z6434,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 Z3209 126),(R Z7628 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R (R Z4817 u76 76) u93 93) u107 107)⟩,⟨⟨Z1079,Z5670,Z1079,Z1079⟩,⟨(R u48 Z2248 48),Z6713,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3545,(R Z4926 u102 102)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5140 u84 84) u102 102) u109 109),Z141,Z141⟩,⟨Z1557,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1557,Z1557⟩,⟨(R Z2660 u116 116),(R Z6965 u101 101),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3824⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5275,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6236 u16 16),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2951 121),(R (R Z7420 u16 16) u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4587 u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z5586 u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u48 Z2041 48),Z6508,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3341,(R (R Z7752 u28 28) u116 116),Z3341,Z3341⟩,(R Z4839 u76 76)⟩,⟨⟨Z1121,(R (R Z5704 u117 117) u127 127),Z1121,Z1121⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z6790 u16 16) u111 111),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3613,Z4997⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5163 u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1654 u128 128),Z5976,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2722,(R Z7043 u28 28),Z2722,Z2722⟩,Z3874⟩,⟨⟨(R Z621 u15 15),(R Z5511 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1836,(R Z6300 u16 16),Z1836,Z1836⟩,⟨(R u57 Z3019 57),Z7492,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5608 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6572,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3390,(R (R Z7806 u101 101) u116 116),Z3390,Z3390⟩,(R (R Z4860 u76 76) u109 109)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2413,(R Z6837 u116 116),Z2413,Z2413⟩,Z3654,(R Z5030 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5104 u84 84) u93 93) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1372 91),(R Z5775 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2573,(R (R Z6881 u111 111) u116 116),Z2573,Z2573⟩,Z3737⟩,⟨⟨(R u7 Z338 7),(R (R Z5231 u93 93) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1732,Z6056,Z1732,Z1732⟩,⟨Z2839,(R Z7198 u16 16),Z2839,Z2839⟩,(R (R Z4133 u84 84) u93 93)⟩,⟨⟨Z696,(R (R (R Z5538 u93 93) u102 102) u117 117),Z696,Z696⟩,⟨(R Z1870 u116 116),Z6358,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7586 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4771 u76 76)⟩,⟨⟨Z1032,Z5645,Z1032,Z1032⟩,⟨Z2207,(R (R Z6664 u101 101) u111 111),Z2207,Z2207⟩,⟨Z3500,(R Z7844 u116 116),Z3500,Z3500⟩,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5125 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1459,(R (R Z5807 u107 107) u117 117),Z1459,Z1459⟩,⟨Z2623,(R Z6898 u111 111),Z2623,Z2623⟩,Z3783⟩,⟨⟨Z436,Z5253,Z436,Z436⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨(R u57 Z2939 57),(R Z7282 u101 101),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4435 u107 107)⟩,⟨⟨Z811,(R (R Z5561 u93 93) u109 109),Z811,Z811⟩,⟨(R u7 Z1981 7),Z6460,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,(R Z7648 u28 28),Z3231,Z3231⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨Z1089,(R (R Z5676 u107 107) u117 117),Z1089,Z1089⟩,⟨Z2252,(R Z6738 u28 28),Z2252,Z2252⟩,Z3563,Z4935⟩⟩,⟨⟨⟨Z161,(R (R Z5146 u84 84) u102 102),Z161,Z161⟩,⟨(R (R Z1578 u15 15) u27 27),(R Z5858 u117 117),(R (R Z1578 u15 15) u27 27),(R (R Z1578 u15 15) u27 27)⟩,⟨Z2669,Z6988,Z2669,Z2669⟩,Z3835⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5287 u109 109),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1822,Z6252,Z1822,Z1822⟩,⟨(R u121 Z2956 121),(R (R (R Z7450 u16 16) u28 28) u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4631 u109 109)⟩,⟨⟨(R u26 Z866 26),Z5593,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z2083,(R Z6524 u111 111),Z2083,Z2083⟩,⟨Z3355,(R (R (R Z7757 u28 28) u101 101) u116 116),Z3355,Z3355⟩,(R Z4844 u76 76)⟩,⟨⟨Z1126,(R (R Z5713 u102 102) u117 117),Z1126,Z1126⟩,⟨Z2310,(R Z6796 u28 28),Z2310,Z2310⟩,Z3618,(R (R Z5004 u102 102) u109 109)⟩⟩,⟨⟨⟨Z262,(R (R (R Z5171 u84 84) u109 109) u127 127),Z262,Z262⟩,⟨(R u1 Z1666 1),(R Z5992 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2741,(R Z7078 u16 16),Z2741,Z2741⟩,Z3878⟩,⟨⟨Z652,(R (R Z5517 u93 93) u117 117),Z652,Z652⟩,⟨Z1840,(R (R Z6310 u16 16) u28 28),Z1840,Z1840⟩,⟨(R u57 Z3030 57),(R Z7509 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4743 u76 76) u109 109)⟩,⟨⟨(R Z941 u27 27),Z5615,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6586,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3425,(R Z7818 u101 101),Z3425,Z3425⟩,(R Z4866 u76 76)⟩,⟨⟨(R Z1205 u56 56),(R Z5745 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6856,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3672,(R Z5043 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5056 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1235,(R (R Z5753 u107 107) u109 109),Z1235,Z1235⟩,⟨Z2507,Z6864,Z2507,Z2507⟩,Z3696⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5185 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u65 Z1694 65),Z6014,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2777 62),Z7114,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3883⟩,⟨⟨Z679,(R (R Z5523 u93 93) u107 107),Z679,Z679⟩,⟨Z1849,(R Z6324 u16 16),Z1849,Z1849⟩,⟨Z3071,(R Z7520 u116 116),Z3071,Z3071⟩,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨Z971,(R (R Z5621 u107 107) u117 117),Z971,Z971⟩,⟨Z2175,Z6600,Z2175,Z2175⟩,⟨Z3434,(R Z7825 u116 116),Z3434,Z3434⟩,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z5110 u84 84) u93 93),Z35,Z35⟩,⟨(R u91 Z1378 91),(R (R Z5785 u117 117) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2585 u58 58),Z6887,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3756⟩,⟨⟨(R u1 Z389 1),Z5237,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1741,Z6108,Z1741,Z1741⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z7253 u28 28),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z703,(R Z5545 u93 93),Z703,Z703⟩,⟨Z1897,(R Z6380 u101 101),Z1897,Z1897⟩,⟨(R u126 Z3197 126),(R Z7593 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4776 u76 76) u109 109)⟩,⟨⟨Z1049,(R (R Z5654 u102 102) u107 107),Z1049,Z1049⟩,⟨Z2214,(R Z6684 u116 116),Z2214,Z2214⟩,Z3519,(R (R Z4910 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5132 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1471 u30 30),(R (R Z5816 u107 107) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2651,Z6912,Z2651,Z2651⟩,Z3800⟩,⟨⟨(R u26 Z459 26),(R Z5262 u102 102),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1790,Z6208,Z1790,Z1790⟩,⟨(R u57 Z2944 57),Z7372,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4531 u102 102)⟩,⟨⟨(R u1 Z830 1),(R (R Z5573 u93 93) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1992 7),Z6480,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,(R Z7728 u116 116),Z3319,Z3319⟩,(R Z4828 u76 76)⟩,⟨⟨(R Z1101 u30 30),Z5693,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2258,(R Z6779 u16 16),Z2258,Z2258⟩,Z3570,(R (R Z4978 u93 93) u127 127)⟩⟩,⟨⟨⟨Z166,(R (R Z5153 u84 84) u117 117),Z166,Z166⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5868 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2680,(R Z7010 u101 101),Z2680,Z2680⟩,Z3861⟩,⟨⟨Z555,Z5301,Z555,Z555⟩,⟨Z1827,Z6268,Z1827,Z1827⟩,⟨(R u121 Z2961 121),(R (R Z7472 u16 16) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4675⟩,⟨⟨(R u26 Z882 26),(R (R Z5599 u102 102) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u57 Z2097 57),(R Z6544 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,(R (R Z7764 u28 28) u116 116),Z3375,Z3375⟩,(R (R (R Z4850 u76 76) u102 102) u107 107)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5720 u102 102) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2320 u46 46),(R Z6808 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3635,(R Z5013 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5062 u84 84) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5759 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2535 121),Z6868,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3712⟩,⟨⟨(R u7 Z305 7),(R (R Z5192 u84 84) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1706 u101 101),Z6028,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u62 Z2790 62),(R (R Z7135 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨Z685,(R Z5530 u93 93),Z685,Z685⟩,⟨Z1857,(R Z6336 u16 16),Z1857,Z1857⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7554 u101 101) u111 111),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨Z977,(R (R Z5628 u109 109) u117 117),Z977,Z977⟩,⟨Z2186,(R Z6632 u101 101),Z2186,Z2186⟩,⟨Z3447,(R Z7833 u101 101),Z3447,Z3447⟩,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5116 u84 84) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1389 91),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2608 u116 116),(R Z6891 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3762⟩,⟨⟨(R u65 Z418 65),Z5242,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1754,(R Z6148 u101 101),Z1754,Z1754⟩,⟨(R u120 Z2920 120),Z7267,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5550 u93 93) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1931,(R Z6410 u28 28),Z1931,Z1931⟩,⟨(R u126 Z3206 126),(R Z7615 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4814 u76 76) u93 93)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5662 u102 102) u127 127),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2245,(R (R Z6702 u111 111) u116 116),Z2245,Z2245⟩,Z3525,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5137 u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u126 Z1546 126),(R Z5830 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2657,Z6955,Z2657,Z2657⟩,Z3806⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5268 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6226 u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7409 u16 16) u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4549 u102 102) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5580 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1997 7),Z6498,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3328,(R (R Z7748 u28 28) u101 101),Z3328,Z3328⟩,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z1113,Z5700,Z1113,Z1113⟩,⟨Z2262,(R Z6786 u16 16),Z2262,Z2262⟩,Z3609,Z4986⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5159 u84 84) u107 107),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1640,Z5968,Z1640,Z1640⟩,⟨(R Z2689 u56 56),(R (R Z7025 u101 101) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3866⟩,⟨⟨Z599,(R (R Z5309 u117 117) u127 127),Z599,Z599⟩,⟨Z1833,(R Z6288 u116 116),Z1833,Z1833⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7486 u16 16) u111 111) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4707 u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5604 u102 102) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z6560 u28 28) u111 111),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3385,Z7798,Z3385,Z3385⟩,(R (R Z4857 u76 76) u102 102)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5726 u102 102) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2404 48),Z6817,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3647,(R (R Z5025 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5071 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5766 u109 109),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2548 121),(R Z6875 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3719⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5226 u93 93) u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1724,Z6040,Z1724,Z1724⟩,⟨(R u126 Z2816 126),(R Z7164 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4103⟩,⟨⟨Z691,(R (R (R Z5534 u93 93) u102 102) u109 109),Z691,Z691⟩,⟨(R Z1867 u116 116),(R (R Z6344 u16 16) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z3121 u116 116),(R (R Z7564 u111 111) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨Z986,(R Z5639 u117 117),Z986,Z986⟩,⟨Z2196,(R Z6654 u101 101),Z2196,Z2196⟩,⟨Z3456,(R (R Z7837 u101 101) u111 111),Z3456,Z3456⟩,(R (R Z4893 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5121 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1393 91),(R (R Z5803 u107 107) u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2613,(R Z6895 u101 101),Z2613,Z2613⟩,Z3778⟩,⟨⟨(R u65 Z428 65),Z5248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1761 u102 102),Z6180,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7279 u101 101),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z5557 u93 93) u107 107),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R Z1948 u46 46),(R Z6440 u111 111),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7630 u111 111) u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R (R (R Z4818 u76 76) u93 93) u109 109)⟩,⟨⟨Z1080,(R (R Z5672 u107 107) u109 109),Z1080,Z1080⟩,⟨(R u48 Z2249 48),Z6723,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3546,Z4927⟩⟩,⟨⟨⟨Z152,(R (R Z5142 u84 84) u102 102),Z152,Z152⟩,⟨Z1562,(R (R Z5837 u109 109) u127 127),Z1562,Z1562⟩,⟨(R Z2661 u116 116),(R Z6976 u101 101),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3825⟩,⟨⟨Z493,(R (R Z5277 u107 107) u109 109),Z493,Z493⟩,⟨Z1818,Z6240,Z1818,Z1818⟩,⟨(R u121 Z2953 121),(R (R Z7421 u16 16) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4603 u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z5587 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u48 Z2045 48),(R Z6512 u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3351,(R Z7753 u28 28),Z3351,Z3351⟩,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z1123,(R Z5707 u127 127),Z1123,Z1123⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z6791 u16 16) u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3614,Z5000⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1656 u128 128),Z5980,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2731,Z7063,Z2731,Z2731⟩,Z3875⟩,⟨⟨(R Z625 u15 15),(R (R Z5512 u93 93) u107 107),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1837,(R Z6304 u16 16),Z1837,Z1837⟩,⟨(R u57 Z3020 57),Z7496,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4734 u76 76)⟩,⟨⟨Z921,Z5611,Z921,Z921⟩,⟨(R (R Z2159 u46 46) u58 58),Z6576,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3413,(R Z7809 u111 111),Z3413,Z3413⟩,(R Z4862 u76 76)⟩,⟨⟨Z1182,(R (R Z5739 u102 102) u117 117),Z1182,Z1182⟩,⟨Z2415,(R Z6844 u28 28),Z2415,Z2415⟩,Z3656,(R (R Z5032 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5105 u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1373 91),Z5777,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2576,(R Z6883 u116 116),Z2576,Z2576⟩,Z3738⟩,⟨⟨(R u7 Z340 7),(R Z5233 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1735,Z6068,Z1735,Z1735⟩,⟨Z2840,(R Z7209 u101 101),Z2840,Z2840⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z699,(R (R Z5540 u93 93) u102 102),Z699,Z699⟩,⟨Z1879,Z6360,Z1879,Z1879⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4772 u76 76)⟩,⟨⟨Z1038,(R Z5646 u127 127),Z1038,Z1038⟩,⟨Z2208,(R (R Z6668 u101 101) u116 116),Z2208,Z2208⟩,⟨Z3501,(R (R Z7846 u111 111) u116 116),Z3501,Z3501⟩,(R (R (R Z4900 u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5126 u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1461,(R Z5809 u107 107),Z1461,Z1461⟩,⟨Z2632,(R Z6899 u116 116),Z2632,Z2632⟩,Z3786⟩,⟨⟨Z440,Z5256,Z440,Z440⟩,⟨Z1773,Z6192,Z1773,Z1773⟩,⟨(R u57 Z2940 57),(R Z7288 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4439 u109 109)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),Z6464,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3232 u64 64),(R (R Z7650 u28 28) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z1092,(R Z5678 u107 107),Z1092,Z1092⟩,⟨(R u48 Z2253 48),(R Z6754 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3564,(R (R Z4968 u93 93) u102 102)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5147 u84 84) u102 102) u127 127),Z162,Z162⟩,⟨(R (R Z1579 u15 15) u27 27),(R (R Z5859 u117 117) u127 127),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2670,(R Z6996 u28 28),Z2670,Z2670⟩,Z3854⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z5288 u109 109) u117 117),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1823,(R Z6256 u28 28),Z1823,Z1823⟩,⟨(R u121 Z2957 121),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u26 Z873 26),(R Z5594 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u57 Z2086 57),(R Z6526 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,(R (R Z7758 u28 28) u101 101),Z3357,Z3357⟩,(R (R Z4845 u76 76) u117 117)⟩,⟨⟨Z1127,(R Z5715 u102 102),Z1127,Z1127⟩,⟨Z2313,Z6801,Z2313,Z2313⟩,Z3619,(R Z5006 u102 102)⟩⟩,⟨⟨⟨Z267,(R Z5178 u84 84),Z267,Z267⟩,⟨(R u1 Z1672 1),Z5996,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2743,(R (R Z7079 u16 16) u111 111),Z2743,Z2743⟩,Z3879⟩,⟨⟨Z657,(R Z5519 u93 93),Z657,Z657⟩,⟨Z1842,(R (R Z6312 u16 16) u28 28),Z1842,Z1842⟩,⟨(R u57 Z3032 57),(R Z7512 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4745 u76 76)⟩,⟨⟨(R Z942 u27 27),(R Z5616 u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2164,Z6588,Z2164,Z2164⟩,⟨Z3427,(R (R Z7820 u101 101) u111 111),Z3427,Z3427⟩,(R (R Z4867 u76 76) u127 127)⟩,⟨⟨(R Z1206 u56 56),(R (R Z5746 u102 102) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R Z6857 u101 101),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,Z3675,(R Z5046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5059 u84 84) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5755 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u57 Z2509 57),Z6865,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5186 u84 84) u127 127),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1695 65),Z6016,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2780 62),Z7124,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3885⟩,⟨⟨Z682,(R Z5526 u93 93),Z682,Z682⟩,⟨Z1851,(R (R Z6328 u16 16) u101 101),Z1851,Z1851⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7529 u28 28) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨Z973,(R Z5623 u107 107),Z973,Z973⟩,⟨Z2177,Z6614,Z2177,Z2177⟩,⟨Z3437,(R Z7828 u116 116),Z3437,Z3437⟩,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1381 91),(R Z5788 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2596,Z6888,Z2596,Z2596⟩,Z3758⟩,⟨⟨(R u1 Z392 1),(R Z5238 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1746,(R Z6112 u16 16),Z1746,Z1746⟩,⟨(R u120 Z2907 120),(R (R Z7254 u28 28) u111 111),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z4197 u93 93)⟩,⟨⟨Z704,(R Z5546 u93 93),Z704,Z704⟩,⟨Z1925,Z6386,Z1925,Z1925⟩,⟨(R u126 Z3198 126),(R (R Z7594 u28 28) u111 111),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4778 u76 76)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5657 u102 102),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2242,(R Z6690 u111 111),Z2242,Z2242⟩,Z3521,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5133 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1472 u30 30),(R (R Z5824 u109 109) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2652,(R Z6926 u101 101),Z2652,Z2652⟩,Z3801⟩,⟨⟨Z462,(R (R Z5264 u102 102) u117 117),Z462,Z462⟩,⟨Z1791,(R Z6212 u101 101),Z1791,Z1791⟩,⟨(R u57 Z2945 57),(R Z7375 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4535 u102 102)⟩,⟨⟨(R u65 Z840 65),(R (R Z5576 u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),(R Z6484 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3322,(R Z7737 u28 28),Z3322,Z3322⟩,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R Z1102 u30 30),(R Z5694 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u48 Z2259 48),(R Z6780 u16 16),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3589,(R Z4980 u102 102)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5155 u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5871 u117 117) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2681,(R Z7016 u101 101),Z2681,Z2681⟩,Z3862⟩,⟨⟨Z561,(R Z5302 u127 127),Z561,Z561⟩,⟨Z1828,(R Z6272 u101 101),Z1828,Z1828⟩,⟨(R u121 Z2962 121),(R (R Z7475 u16 16) u101 101),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4691 u127 127)⟩,⟨⟨Z897,(R (R Z5600 u102 102) u109 109),Z897,Z897⟩,⟨(R u57 Z2099 57),(R (R Z6548 u28 28) u101 101),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3380,(R Z7765 u28 28),Z3380,Z3380⟩,(R (R (R Z4851 u76 76) u102 102) u109 109)⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2393 126),Z6811,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3642,(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5067 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5760 u107 107) u127 127),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2541 121),(R Z6869 u101 101),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨(R u7 Z306 7),(R Z5223 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u62 Z2792 62),(R Z7146 u101 101),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4043 u76 76)⟩,⟨⟨Z687,(R (R Z5531 u93 93) u127 127),Z687,Z687⟩,⟨Z1859,(R (R Z6338 u16 16) u111 111),Z1859,Z1859⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7558 u111 111),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R (R Z4759 u76 76) u84 84) u107 107)⟩,⟨⟨Z980,(R Z5630 u109 109),Z980,Z980⟩,⟨Z2187,Z6636,Z2187,Z2187⟩,⟨Z3451,(R (R Z7834 u101 101) u111 111),Z3451,Z3451⟩,(R (R Z4881 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5117 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1390 91),(R (R Z5794 u107 107) u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2610 u116 116),Z6892,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3763⟩,⟨⟨(R u65 Z421 65),(R Z5243 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1758,(R Z6160 u111 111),Z1758,Z1758⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7272 u101 101),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R (R Z5551 u93 93) u107 107) u109 109),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1936,(R Z6412 u28 28),Z1936,Z1936⟩,⟨(R u126 Z3207 126),(R Z7618 u101 101),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R (R Z4815 u76 76) u93 93) u102 102)⟩,⟨⟨Z1076,Z5667,Z1076,Z1076⟩,⟨Z2246,(R (R Z6704 u111 111) u116 116),Z2246,Z2246⟩,Z3528,(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5138 u84 84) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1553,(R (R Z5831 u109 109) u127 127),Z1553,Z1553⟩,⟨Z2658,(R Z6956 u111 111),Z2658,Z2658⟩,Z3821⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5271,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6228 u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2949 121),(R Z7412 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4551 u102 102) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5582 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,Z6500,Z2030,Z2030⟩,⟨Z3333,(R Z7750 u28 28),Z3333,Z3333⟩,(R Z4836 u76 76)⟩,⟨⟨Z1114,(R Z5701 u127 127),Z1114,Z1114⟩,⟨Z2282,(R Z6788 u16 16),Z2282,Z2282⟩,Z3610,Z4989⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5160 u84 84) u107 107),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1646,(R Z5971 u16 16),Z1646,Z1646⟩,⟨Z2690,(R Z7026 u101 101),Z2690,Z2690⟩,Z3868⟩,⟨⟨Z609,(R Z5312 u127 127),Z609,Z609⟩,⟨Z1834,Z6292,Z1834,Z1834⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7490,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4715 u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5606 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2136,(R (R Z6562 u28 28) u116 116),Z2136,Z2136⟩,⟨Z3386,(R Z7801 u116 116),Z3386,Z3386⟩,(R (R (R Z4858 u76 76) u102 102) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2407 48),(R Z6829 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3649,(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5072 u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1369 91),(R (R Z5767 u109 109) u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2560,(R Z6876 u116 116),Z2560,Z2560⟩,Z3733⟩,⟨⟨(R u7 Z335 7),(R (R Z5227 u93 93) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1726,(R Z6044 u16 16),Z1726,Z1726⟩,⟨Z2825,(R Z7168 u116 116),Z2825,Z2825⟩,(R Z4107 u117 117)⟩,⟨⟨Z692,(R (R Z5536 u93 93) u102 102),Z692,Z692⟩,⟨(R Z1868 u116 116),(R Z6348 u16 16),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3124,(R Z7568 u28 28),Z3124,Z3124⟩,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z989,(R Z5642 u127 127),Z989,Z989⟩,⟨Z2198,(R Z6656 u101 101),Z2198,Z2198⟩,⟨Z3458,(R Z7839 u101 101),Z3458,Z3458⟩,(R (R Z4894 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5122 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1427 91),(R Z5805 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2619,Z6896,Z2619,Z2619⟩,Z3780⟩,⟨⟨(R u65 Z430 65),(R Z5249 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1763 u102 102),Z6184,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R Z7280 u101 101) u111 111),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,(R Z4397 u93 93)⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1949 u46 46),Z6448,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3228,(R Z7631 u111 111),Z3228,Z3228⟩,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨Z1082,(R Z5674 u107 107),Z1082,Z1082⟩,⟨Z2250,(R Z6725 u101 101),Z2250,Z2250⟩,Z3547,Z4932⟩⟩,⟨⟨⟨Z158,(R (R Z5143 u84 84) u102 102),Z158,Z158⟩,⟨Z1568,Z5855,Z1568,Z1568⟩,⟨(R Z2663 u116 116),Z6978,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3830⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5283 u107 107),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1819,Z6244,Z1819,Z1819⟩,⟨(R u121 Z2954 121),(R (R Z7442 u16 16) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4615 u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z5589 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2053 u56 56),Z6518,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3352,(R (R Z7754 u28 28) u101 101),Z3352,Z3352⟩,(R (R Z4841 u76 76) u109 109)⟩,⟨⟨Z1124,(R (R Z5708 u102 102) u107 107),Z1124,Z1124⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6793,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3615,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1659,Z5984,Z1659,Z1659⟩,⟨Z2735,(R (R Z7072 u16 16) u28 28),Z2735,Z2735⟩,Z3876⟩,⟨⟨(R u79 Z626 79),(R (R Z5513 u93 93) u109 109),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1838,(R Z6306 u16 16),Z1838,Z1838⟩,⟨(R u57 Z3021 57),(R Z7499 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4739 u76 76)⟩,⟨⟨(R Z938 u27 27),Z5612,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2160 u58 58),(R Z6580 u101 101),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3422,(R Z7810 u116 116),Z3422,Z3422⟩,(R Z4863 u76 76)⟩,⟨⟨Z1193,(R Z5741 u102 102),Z1193,Z1193⟩,⟨(R Z2427 u15 15),(R (R Z6846 u28 28) u116 116),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3658,(R Z5034 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1375 91),(R Z5778 u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2581 u58 58),Z6884,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3739⟩,⟨⟨(R u7 Z341 7),(R (R Z5234 u93 93) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1736,(R Z6080 u101 101),Z1736,Z1736⟩,⟨(R Z2848 u56 56),(R Z7217 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4139 u84 84)⟩,⟨⟨Z700,(R (R (R Z5541 u93 93) u102 102) u127 127),Z700,Z700⟩,⟨Z1888,Z6368,Z1888,Z1888⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4773 u76 76) u102 102)⟩,⟨⟨Z1044,(R Z5648 u117 117),Z1044,Z1044⟩,⟨Z2210,(R Z6670 u101 101),Z2210,Z2210⟩,⟨Z3503,(R (R Z7849 u111 111) u116 116),Z3503,Z3503⟩,(R (R Z4903 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5127 u84 84) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1464,(R (R Z5810 u107 107) u127 127),Z1464,Z1464⟩,⟨Z2634,Z6900,Z2634,Z2634⟩,Z3787⟩,⟨⟨(R u26 Z443 26),(R Z5257 u127 127),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1787,(R Z6196 u28 28),Z1787,Z1787⟩,⟨(R u57 Z2941 57),(R Z7303 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4461⟩,⟨⟨(R u1 Z817 1),(R (R Z5564 u93 93) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),Z6468,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3233 u64 64),(R (R Z7676 u101 101) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R (R Z4825 u76 76) u93 93) u127 127)⟩,⟨⟨Z1095,(R (R Z5679 u107 107) u127 127),Z1095,Z1095⟩,⟨(R u48 Z2254 48),Z6771,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3566,(R Z4974 u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z5148 u84 84) u107 107),Z163,Z163⟩,⟨(R u91 (R u79 Z1585 79) 91),(R Z5862 u127 127),(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩,⟨Z2674,(R Z6997 u28 28),Z2674,Z2674⟩,Z3858⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z5290 u109 109),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1824,Z6260,Z1824,Z1824⟩,⟨(R u121 Z2958 121),(R (R Z7465 u16 16) u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4643 u109 109)⟩,⟨⟨(R u26 Z875 26),Z5596,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u57 Z2089 57),(R Z6528 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z7759 u28 28),Z3359,Z3359⟩,(R Z4847 u76 76)⟩,⟨⟨Z1128,(R (R Z5716 u102 102) u127 127),Z1128,Z1128⟩,⟨(R Z2316 u46 46),(R Z6803 u111 111),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3620,(R Z5007 u102 102)⟩⟩,⟨⟨⟨Z268,(R (R Z5179 u84 84) u117 117),Z268,Z268⟩,⟨(R u1 Z1677 1),Z6004,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2744,(R (R Z7080 u16 16) u116 116),Z2744,Z2744⟩,Z3880⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5520 u93 93) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1845,(R Z6314 u16 16),Z1845,Z1845⟩,⟨(R u121 Z3046 121),(R Z7516 u101 101),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R Z943 u27 27),(R (R Z5617 u107 107) u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2166,(R Z6592 u111 111),Z2166,Z2166⟩,⟨Z3428,(R Z7822 u101 101),Z3428,Z3428⟩,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R Z1208 u56 56),(R (R Z5748 u102 102) u117 117),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),Z6858,(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,Z3677,(R Z5050 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5060 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5756 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u57 Z2512 57),(R Z6866 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3708⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5188 u84 84) u117 117),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1700 65),(R Z6020 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2781 62),(R Z7133 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3886⟩,⟨⟨Z683,(R Z5527 u93 93),Z683,Z683⟩,⟨Z1853,(R Z6332 u16 16),Z1853,Z1853⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7537 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4756 u76 76) u84 84)⟩,⟨⟨Z974,(R (R Z5624 u107 107) u127 127),Z974,Z974⟩,⟨Z2183,(R Z6618 u111 111),Z2183,Z2183⟩,⟨Z3439,(R (R Z7830 u111 111) u116 116),Z3439,Z3439⟩,(R (R (R Z4875 u76 76) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5113 u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1384 91),(R (R Z5790 u107 107) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2605,Z6889,Z2605,Z2605⟩,Z3759⟩,⟨⟨(R u1 Z398 1),(R Z5239 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1752,Z6124,Z1752,Z1752⟩,⟨(R u120 Z2908 120),(R (R Z7255 u28 28) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5547 u93 93) u117 117),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1928,(R Z6392 u111 111),Z1928,Z1928⟩,⟨(R u126 Z3199 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5659 u102 102) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u48 Z2243 48),(R Z6692 u111 111),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3522,(R (R Z4912 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5134 u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1541 126),(R Z5826 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2655,(R Z6942 u16 16),Z2655,Z2655⟩,Z3803⟩,⟨⟨Z473,(R Z5266 u102 102),Z473,Z473⟩,⟨Z1794,Z6216,Z1794,Z1794⟩,⟨(R u57 Z2946 57),(R Z7390 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4545 u102 102)⟩,⟨⟨(R u65 Z843 65),(R (R Z5577 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1995 7),(R Z6488 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,(R (R Z7742 u28 28) u101 101),Z3325,Z3325⟩,(R (R Z4830 u76 76) u109 109)⟩,⟨⟨Z1103,Z5696,Z1103,Z1103⟩,⟨(R u48 Z2260 48),(R Z6782 u16 16),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3591,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5156 u84 84) u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1637,Z5956,Z1637,Z1637⟩,⟨Z2682,(R Z7023 u101 101),Z2682,Z2682⟩,Z3863⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z5305,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1830,Z6276,Z1830,Z1830⟩,⟨(R u121 Z2963 121),(R (R Z7480 u16 16) u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4695 u117 117)⟩,⟨⟨Z909,(R Z5602 u102 102),Z909,Z909⟩,⟨(R u121 Z2117 121),(R Z6554 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,(R (R Z7767 u28 28) u111 111),Z3382,Z3382⟩,(R (R Z4853 u76 76) u102 102)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5723 u102 102) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),Z6813,(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,Z3644,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5068 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5762 u109 109),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2542 121),(R (R Z6872 u101 101) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨(R u7 Z309 7),(R (R Z5224 u93 93) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1720,Z6032,Z1720,Z1720⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7147,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4079 u102 102)⟩,⟨⟨Z689,(R (R Z5532 u93 93) u102 102),Z689,Z689⟩,⟨Z1862,(R (R Z6340 u16 16) u111 111),Z1862,Z1862⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7559 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z982,(R (R Z5631 u109 109) u127 127),Z982,Z982⟩,⟨Z2188,Z6638,Z2188,Z2188⟩,⟨Z3452,(R (R Z7835 u101 101) u116 116),Z3452,Z3452⟩,(R (R (R Z4882 u76 76) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5118 u84 84) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1391 91),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2611,Z6893,Z2611,Z2611⟩,Z3764⟩,⟨⟨(R u65 Z422 65),Z5245,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1759 u102 102),Z6172,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7275 u111 111),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4383 u93 93)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5553 u93 93) u107 107),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1937,Z6416,Z1937,Z1937⟩,⟨(R u126 Z3208 126),(R Z7625 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z1077,(R Z5668 u117 117),Z1077,Z1077⟩,⟨(R u48 Z2247 48),(R Z6708 u111 111),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3531,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1555,(R (R Z5833 u109 109) u117 117),Z1555,Z1555⟩,⟨Z2659,(R Z6961 u28 28),Z2659,Z2659⟩,Z3823⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5273 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6232,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2950 121),(R (R Z7413 u16 16) u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4571⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u48 Z2032 48),Z6502,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3337,(R (R Z7751 u28 28) u111 111),Z3337,Z3337⟩,(R (R Z4838 u76 76) u102 102)⟩,⟨⟨Z1119,(R Z5703 u117 117),Z1119,Z1119⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6789 u16 16),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3611,Z4996⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1649,(R Z5972 u16 16),Z1649,Z1649⟩,⟨(R Z2691 u56 56),(R Z7032 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3873⟩,⟨⟨(R Z620 u15 15),(R (R Z5510 u93 93) u102 102),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1835,(R Z6296 u16 16),Z1835,Z1835⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5607 u102 102) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2151,(R (R Z6564 u28 28) u116 116),Z2151,Z2151⟩,⟨Z3388,(R Z7803 u101 101),Z3388,Z3388⟩,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5730 u102 102) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2409 48),Z6834,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3651,(R (R Z5028 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5103 u84 84) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1370 91),Z5774,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2572,(R Z6879 u116 116),Z2572,Z2572⟩,Z3735⟩,⟨⟨(R u7 Z337 7),(R Z5230 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1729,Z6048,Z1729,Z1729⟩,⟨Z2836,(R (R Z7192 u16 16) u28 28),Z2836,Z2836⟩,(R Z4119 u127 127)⟩,⟨⟨Z693,(R (R Z5537 u93 93) u102 102),Z693,Z693⟩,⟨(R Z1869 u116 116),Z6356,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R (R Z4767 u76 76) u84 84) u127 127)⟩,⟨⟨Z1023,(R Z5643 u117 117),Z1023,Z1023⟩,⟨Z2202,(R Z6660 u101 101),Z2202,Z2202⟩,⟨Z3498,(R (R (R Z7840 u101 101) u111 111) u116 116),Z3498,Z3498⟩,(R (R Z4897 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5123 u84 84) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5806 u107 107) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2620,Z6897,Z2620,Z2620⟩,Z3782⟩,⟨⟨(R u65 Z431 65),Z5252,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1764 u102 102),Z6188,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2938 57),(R (R Z7281 u101 101) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z5560 u93 93) u109 109),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R Z1950 u46 46),Z6452,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3229,Z7639,Z3229,Z3229⟩,(R (R Z4821 u76 76) u93 93)⟩,⟨⟨Z1088,(R Z5675 u107 107),Z1088,Z1088⟩,⟨Z2251,Z6726,Z2251,Z2251⟩,Z3550,(R Z4933 u117 117)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5144 u84 84) u102 102) u117 117),Z159,Z159⟩,⟨(R (R Z1574 u15 15) u27 27),(R Z5856 u127 127),(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩,⟨Z2668,(R Z6986 u101 101),Z2668,Z2668⟩,Z3833⟩,⟨⟨(R Z515 u15 15),(R (R Z5284 u107 107) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1821,Z6248,Z1821,Z1821⟩,⟨(R u121 Z2955 121),(R (R Z7449 u16 16) u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4619 u107 107) u127 127)⟩,⟨⟨Z864,Z5592,Z864,Z864⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R Z6522 u111 111),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩,⟨Z3353,(R (R Z7755 u28 28) u101 101),Z3353,Z3353⟩,(R Z4843 u76 76)⟩,⟨⟨Z1125,(R (R Z5709 u102 102) u109 109),Z1125,Z1125⟩,⟨(R (R Z2294 u76 76) u112 112),Z6795,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3616,(R (R Z5003 u102 102) u107 107)⟩⟩,⟨⟨⟨Z247,(R (R Z5170 u84 84) u109 109),Z247,Z247⟩,⟨(R u1 Z1663 1),Z5988,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2740,(R Z7077 u16 16),Z2740,Z2740⟩,Z3877⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5516 u93 93),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1839,(R Z6308 u16 16),Z1839,Z1839⟩,⟨(R u57 Z3029 57),Z7508,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4740 u76 76) u102 102)⟩,⟨⟨Z940,(R Z5613 u117 117),Z940,Z940⟩,⟨(R (R Z2161 u46 46) u58 58),Z6584,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3424,(R (R Z7815 u111 111) u116 116),Z3424,Z3424⟩,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨Z1203,(R (R Z5742 u102 102) u127 127),Z1203,Z1203⟩,⟨(R u48 Z2459 48),(R Z6854 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3663,(R (R Z5035 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1376 91),(R Z5782 u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2582 u58 58),Z6885,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3741⟩,⟨⟨(R u7 Z344 7),Z5235,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1738,(R Z6092 u111 111),Z1738,Z1738⟩,⟨(R Z2850 u56 56),(R Z7232 u101 101),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4153 u84 84) u107 107)⟩,⟨⟨Z701,(R (R Z5542 u93 93) u107 107),Z701,Z701⟩,⟨Z1894,Z6376,Z1894,Z1894⟩,⟨(R u62 Z3181 62),(R Z7590 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4774 u76 76)⟩,⟨⟨Z1046,(R (R Z5649 u117 117) u127 127),Z1046,Z1046⟩,⟨Z2212,(R Z6672 u101 101),Z2212,Z2212⟩,⟨Z3505,(R (R Z7852 u111 111) u116 116),Z3505,Z3505⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5128 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1469 u30 30),(R (R Z5812 u107 107) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2635,Z6909,Z2635,Z2635⟩,Z3789⟩,⟨⟨(R u26 Z452 26),(R Z5258 u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1788,Z6200,Z1788,Z1788⟩,⟨(R u57 Z2942 57),(R Z7322 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4495⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z6472 u101 101),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3234 u64 64),(R (R Z7685 u111 111) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4826 u76 76)⟩,⟨⟨(R Z1097 u30 30),(R Z5685 u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u48 Z2255 48),Z6774,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3568,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z5149 u84 84) u109 109),Z164,Z164⟩,⟨Z1606,(R Z5864 u117 117),Z1606,Z1606⟩,⟨Z2675,(R (R Z6999 u28 28) u116 116),Z2675,Z2675⟩,Z3859⟩,⟨⟨Z548,(R (R Z5291 u109 109) u127 127),Z548,Z548⟩,⟨Z1825,Z6262,Z1825,Z1825⟩,⟨(R u121 Z2959 121),(R (R Z7468 u16 16) u101 101),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4645 u109 109) u127 127)⟩,⟨⟨Z877,(R Z5597 u127 127),Z877,Z877⟩,⟨(R u57 Z2093 57),Z6532,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3372,(R (R Z7761 u28 28) u116 116),Z3372,Z3372⟩,(R (R Z4848 u76 76) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z5717 u102 102) u107 107) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2318 u46 46),(R Z6804 u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3632,(R Z5010 u102 102)⟩⟩,⟨⟨⟨Z269,(R Z5181 u84 84),Z269,Z269⟩,⟨(R u1 Z1678 1),(R Z6008 u101 101),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2745,Z7091,Z2745,Z2745⟩,Z3881⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5521 u93 93) u102 102),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1846,(R Z6316 u16 16),Z1846,Z1846⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7518,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4749 u76 76)⟩,⟨⟨(R u91 Z958 91),(R Z5619 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2171,(R Z6594 u116 116),Z2171,Z2171⟩,⟨Z3430,Z7823,Z3430,Z3430⟩,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u120 Z1223 120),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z6860 u111 111),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,Z3689,(R Z5052 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21730 ok21730)
