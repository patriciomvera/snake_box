import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s32909 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6862891440528599253016) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 1080980466318344246) (lf 14966841503) (lf 14966841503)) (node (lf 6778691653) (lf 1130514569895690302) (lf 6778691653) (lf 6778691653)) (node (lf 15906676909) (lf 101166210678822) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 8486457120597125791768) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229436549) (lf 1080987063388209216) (lf 125906229436549) (lf 125906229436549)) (node (lf 43985633099844) (lf 909828288926007304) (lf 43985633099844) (lf 43985633099844)) (node (lf 2056379) (lf 909834882237677636) (lf 2056379) (lf 2056379))) (node (node (lf 46732801122323) (lf 8486511165991677591580) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 137997836943368) (lf 4228259887) (lf 4228259887)) (node (lf 118761551593620) (lf 7453250294686092181516) (lf 118761551593620) (lf 118761551593620)) (lf 3260711)) (node (node (lf 119309428007061) (lf 1080962874132054068) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638307581975) (lf 1130493677161185312) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025179297) (lf 82470352060438) (lf 123710025179297) (lf 123710025179297)) (lf 98959670804491))) (node (node (node (lf 1597575) (lf 8264916047727113371672) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 981886979388473402) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 1130534361642156102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192058063) (lf 891806191687614506) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647215) (lf 7822194192156302082076) (lf 647215) (lf 647215)) (node (lf 12416508041) (lf 1026932872340865100) (lf 12416508041) (lf 12416508041)) (node (lf 6376005711) (lf 8191246156226359771144) (lf 6376005711) (lf 6376005711)) (node (lf 3187075) (lf 111057654382666) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626117) (lf 954857684640120876) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040452263) (lf 1130525561656688652) (lf 16040452263) (lf 16040452263)) (node (lf 5973385241) (lf 909804097522712588) (lf 5973385241) (lf 5973385241)) (lf 3211591)) (node (node (lf 102814874558611) (lf 918833287144243252) (lf 102814874558611) (lf 102814874558611)) (node (lf 34088820293658) (lf 138001058660388) (lf 34088820293658) (lf 34088820293658)) (node (lf 15504007363) (lf 8781415875692177211418) (lf 15504007363) (lf 15504007363)) (lf 102258876825611))) (node (node (node (lf 10000343173) (lf 83567179120664) (lf 10000343173) (lf 10000343173)) (node (lf 3422904355) (lf 8855419042361449857082) (lf 3422904355) (lf 3422904355)) (node (lf 5436383241) (lf 6272523563778688778248) (lf 5436383241) (lf 5436383241)) (node (lf 62129386946608) (lf 891820490707484740) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 3288473613) (lf 954848888547098652) (lf 3288473613) (lf 3288473613)) (node (lf 90068884532267570048622602) (lf 1008926170412744794) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510223439) (lf 828743704692031500) (lf 6510223439) (lf 6510223439)) (lf 3260685)) (node (node (lf 10256632915856606773254) (lf 1080958476085624876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879686289) (lf 1130534358286712852) (lf 11879686289) (lf 11879686289)) (node (lf 51683154083914) (lf 7010528441314304147476) (lf 51683154083914) (lf 51683154083914)) (lf 83571943604235)) (node (node (lf 17594132414476) (lf 8855464075059188760628) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576148527) (lf 1130522264866586662) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 972878685319921696) (lf 1892455) (lf 1892455)) (lf 1008918473160097803))) (node (node (node (lf 1237127) (lf 8855274908481676066840) (lf 1237127) (lf 1237127)) (node (lf 10773132750418740527108) (lf 112157300195392) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 693629116385280008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 882809985938522174) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 1080949679992602652) (lf 1812111379) (lf 1812111379)) (node (lf 24741830492172) (lf 1130484879457419272) (lf 24741830492172) (lf 24741830492172)) (node (lf 1728707) (lf 828747003226963980) (lf 1728707) (lf 1728707)) (lf 3326231)) (node (node (lf 396334361072549908) (lf 1008900881645305900) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 12550824083) (lf 1130534358420930582) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393756454942) (lf 6272631657866327261206) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 85766202163211)) (node (node (lf 6375612447) (lf 125351036977206) (lf 6375612447) (lf 6375612447)) (node (lf 5570650179) (lf 1130512369932877872) (lf 5570650179) (lf 5570650179)) (node (lf 1071983720075411622) (lf 101166076461092) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1080983764853276683)))) (node (node (node (node (lf 155659) (lf 8043483061248158040088) (lf 155659) (lf 155659)) (node (lf 35736342732825) (lf 119853881704502) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311491) (lf 138001460822078) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 891803992664358950) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293049477) (lf 8412697165899917639704) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144907794593103878) (lf 1080990361923141696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 101164197412872) (lf 130305886871749) (lf 130305886871749)) (node (lf 17181917420) (lf 107759119499332) (lf 17181917420) (lf 17181917420))) (node (node (lf 46732801187861) (lf 1026906484061798428) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 1130488178260787212) (lf 7449468971) (lf 7449468971)) (node (lf 14967054487) (lf 828759097855049740) (lf 14967054487) (lf 14967054487)) (lf 3244331)) (node (node (lf 7969822190145161576596) (lf 918833285130879028) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 531458844581576726) (lf 138001058627616) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1153045214564909216) (lf 828750302701420570) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 981883680853491719))) (node (node (node (lf 873787397950718084) (lf 810731499434704920) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863938193) (lf 102261695447098) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436399685) (lf 138002266128458) (lf 5436399685) (lf 5436399685)) (node (lf 1080995317645164718) (lf 101166881570864) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433745) (lf 810733699129049116) (lf 1433745) (lf 1433745)) (node (lf 12416589961) (lf 8855419056655101018196) (lf 12416589961) (lf 12416589961)) (node (lf 7449731147) (lf 972852292208951304) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 122052770775120) (lf 3260675) (lf 3260675))) (node (node (lf 6641530511650192507012) (lf 94565113970732) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622125) (lf 1130488178797658132) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368537) (lf 675621314945531924) (lf 14564368537) (lf 14564368537)) (lf 3342667)) (node (node (lf 837756402579759250) (lf 8412670159695316156468) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911211163) (lf 1130514568150859812) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139264549) (lf 882790196339834906) (lf 57731139264549) (lf 57731139264549)) (lf 102261695397895))) (node (node (node (lf 11074117765) (lf 1026904284635512856) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 8855446063959214129210) (lf 12013838499) (lf 12013838499)) (node (lf 7047159889) (lf 828743704423596040) (lf 7047159889) (lf 7047159889)) (node (lf 132507124990128) (lf 972886383511928902) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5435957257) (lf 1035913683047727132) (lf 5435957257) (lf 5435957257)) (node (lf 837765199746654370) (lf 1035947768177016922) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62128917192781) (lf 7453151215494289850380) (lf 62128917192781) (lf 62128917192781)) (lf 3244303)) (node (node (lf 711652314142883974) (lf 8855355984270085161004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1080961229026328720) (lf 1130494776001740822) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066907) (lf 972878684514615316) (lf 122610245066907) (lf 122610245066907)) (lf 837753097467133963)) (node (node (lf 88521223397517) (lf 918836583665713206) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819316894) (lf 1130500274902138922) (lf 12819316894) (lf 12819316894)) (node (lf 61029808365607) (lf 8191210140623480274976) (lf 61029808365607) (lf 61029808365607)) (lf 1008922873824018516))) (node (node (node (lf 1677860873) (lf 1008889885857677336) (lf 1677860873) (lf 1677860873)) (node (lf 12148056227) (lf 1026937269984591936) (lf 12148056227) (lf 12148056227)) (node (lf 120410416455883) (lf 720650712538939400) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 891817186803892286) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 8486421093999130017820) (lf 3422773267) (lf 3422773267)) (node (lf 130304007577771) (lf 1130493675550572552) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 8191048000041778364428) (lf 1744981) (lf 1744981)) (lf 3293467)) (node (node (lf 84122774184073) (lf 8855464070661142249516) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557179412) (lf 1130496975293464602) (lf 3557179412) (lf 3557179412)) (node (lf 14967070879) (lf 7010528442413815775254) (lf 14967070879) (lf 14967070879)) (lf 1008892084880637963)) (node (node (lf 4228112407) (lf 954875276826345526) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1130525564072607792) (lf 14161584323) (lf 14161584323)) (node (lf 7584161893) (lf 891802891542118436) (lf 7584161893) (lf 7584161893)) (lf 1035951066443415563)))) (node (node (node (node (lf 548899) (lf 702645111867277336) (lf 548899) (lf 548899)) (node (lf 53328528744465) (lf 1080987063388209206) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907840311429) (lf 1130522266879852612) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584211047) (lf 7231979454286396899370) (lf 7584211047) (lf 7584211047))) (node (node (lf 918820095555379332) (lf 1008889886529028120) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503515811) (lf 8855392030659290234956) (lf 15503515811) (lf 15503515811)) (node (lf 129756131049668) (lf 7305793433487435923464) (lf 129756131049668) (lf 129756131049668)) (node (lf 7449862207) (lf 8191264204709729747014) (lf 7449862207) (lf 7449862207))) (node (node (lf 83418980840616371454885892) (lf 7527082324569524437036) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 1130496974353940492) (lf 11879702699) (lf 11879702699)) (node (lf 122060287918278) (lf 7453340366678639755276) (lf 122060287918278) (lf 122060287918278)) (lf 3211569)) (node (node (lf 50031738740763) (lf 1026919677798383668) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 1130514567882424352) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 6494019610548032061466) (lf 6913040483) (lf 6913040483)) (lf 1080962874132037643))) (node (node (node (lf 2483101701) (lf 7822230218754297856024) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821472912) (lf 8265060181606887161914) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5973352519) (lf 16845176912) (lf 5973352519) (lf 5973352519)) (node (lf 1974385) (lf 891809490222497840) (lf 1974385) (lf 1974385))) (node (node (lf 1695879) (lf 8264952078723155656732) (lf 1695879) (lf 1695879)) (node (lf 101166211170440) (lf 8855446078252865290324) (lf 101166211170440) (lf 101166211170440)) (node (lf 13893198023) (lf 999873891047030792) (lf 13893198023) (lf 13893198023)) (lf 3178761)) (node (node (lf 7822230220957683957892) (lf 8043618180232095678508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446929) (lf 1130496974890811412) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272277) (lf 7010483405318030360596) (lf 15101272277) (lf 15101272277)) (lf 3211615)) (node (node (lf 981886983952621714) (lf 8265123228703135580212) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126004372998013082) (lf 1130496976098770982) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 55531914428452) (lf 999883785980477466) (lf 55531914428452) (lf 55531914428452)) (lf 116553870213131))) (node (node (node (lf 13221798021) (lf 837753097870065688) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 1035930175990972474) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 828744803935240200) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 118759604551760) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 8043618171436002656284) (lf 9731940489) (lf 9731940489)) (node (lf 102266259726498) (lf 8855464099248444571744) (lf 102266259726498) (lf 102266259726498)) (node (lf 1728595) (lf 666609717644263436) (lf 1728595) (lf 1728595)) (lf 3178773)) (node (node (lf 48929945346069) (lf 954857686116761644) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187619) (lf 1130507970141470742) (lf 3557187619) (lf 3557187619)) (node (lf 1126021967331868826) (lf 972858889278717972) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 954846692946640920)) (node (node (lf 87971467575444) (lf 1026922976333217846) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356162593) (lf 1130514568553513002) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 891800692518862880) (lf 131407143526599) (lf 131407143526599)) (lf 1080980466318344203))) (node (node (node (lf 221195) (lf 1080947480969347096) (lf 221195) (lf 221195)) (node (lf 12148121765) (lf 1008926169741606976) (lf 12148121765) (lf 12148121765)) (node (lf 113263389532354) (lf 7305658325498614562824) (lf 113263389532354) (lf 113263389532354)) (node (lf 7986798647) (lf 104460584615998) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 8486457122796149047324) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 138001058430984) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734747664404) (lf 7453205258689818394636) (lf 46734747664404) (lf 46734747664404)) (lf 3244321)) (node (node (lf 101715631349911) (lf 98960341909556) (lf 101715631349911) (lf 101715631349911)) (node (lf 99517816152213) (lf 1130511268944838682) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690018337) (lf 855766397941694486) (lf 53332690018337) (lf 53332690018337)) (lf 1080949679992307723)) (node (node (lf 10805829783) (lf 1035940071326974006) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 138001998348358) (lf 15235342531) (lf 15235342531)) (node (lf 60480320979018) (lf 828759099599880230) (lf 60480320979018) (lf 60480320979018)) (lf 1035953265466703883)))) (node (node (node (node (lf 1335429) (lf 6862963498122637312024) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 126450951569462) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026932878448541828) (lf 138001997496390) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960527) (lf 855777394668585002) (lf 7449960527) (lf 7449960527))) (node (node (lf 139275) (lf 1035911484293300248) (lf 139275) (lf 139275)) (node (lf 12416508069) (lf 8855419052257054507084) (lf 12416508069) (lf 12416508069)) (node (lf 129756131000460) (lf 882780300735184904) (lf 129756131000460) (lf 129756131000460)) (node (lf 7382745150) (lf 108858631127110) (lf 7382745150) (lf 7382745150))) (node (node (lf 117110136283283) (lf 8412526040109193527340) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 1130512367516958732) (lf 11745452199) (lf 11745452199)) (node (lf 122059885166742) (lf 891789697402585100) (lf 122059885166742) (lf 122059885166742)) (lf 3244351)) (node (node (lf 85232590957989897477251082) (lf 7822338320538517733428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576115739) (lf 1130534359092019232) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181459491) (lf 7453250302382673575962) (lf 7181459491) (lf 7181459491)) (lf 119855827861558))) (node (node (node (lf 4630618117) (lf 8486313005409049673752) (lf 4630618117) (lf 4630618117)) (node (lf 2885984291) (lf 8855392020763685584954) (lf 2885984291) (lf 2885984291)) (node (lf 5973270537) (lf 138003608305758) (lf 5973270537) (lf 5973270537)) (node (lf 62129454063665) (lf 8781623053369664536624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927837191354318982) (lf 8855247889082935050268) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747504683) (lf 1035944469642133588) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 6051198665889813790732) (lf 16040714439) (lf 16040714439)) (lf 3293449)) (node (node (lf 10256524826167014998022) (lf 954857684640202796) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11216124835161333678096) (lf 1130512368053829652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909905995) (lf 6272631656766815633428) (lf 52232909905995) (lf 52232909905995)) (lf 3285391)) (node (node (lf 15944730714125) (lf 8486511179185817124916) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 1130511269750145062) (lf 35738356244527) (lf 35738356244527)) (node (lf 129757741858980) (lf 7010528447911373914144) (lf 129757741858980) (lf 129757741858980)) (lf 125351036977163))) (node (node (node (lf 188423) (lf 8264979098121896673304) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 981896874993221696) (lf 1351717) (lf 1351717)) (node (lf 58829174300739) (lf 828747002958528520) (lf 58829174300739) (lf 58829174300739)) (node (lf 811059) (lf 118759604682840) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 981870486714056732) (lf 11879456905) (lf 11879456905)) (node (lf 24741897609229) (lf 8855473108646722584676) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 6493929530858903093260) (lf 14698586323) (lf 14698586323)) (lf 3211543)) (node (node (lf 18143619751945) (lf 8486484153190006341676) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550840499) (lf 137998776270870) (lf 12550840499) (lf 12550840499)) (node (lf 6510338139) (lf 828750302432985110) (lf 6510338139) (lf 6510338139)) (lf 810733698323546123)) (node (node (lf 1302559) (lf 112155286831158) (lf 1302559) (lf 1302559)) (node (lf 35738289045536) (lf 138000118644778) (lf 35738289045536) (lf 35738289045536)) (node (lf 130857387704486) (lf 87967910199328) (lf 130857387704486) (lf 130857387704486)) (lf 1035947770123173978))) (node (node (node (lf 24740152582149) (lf 8855355973274968883224) (lf 24740152582149) (lf 24740152582149)) (node (lf 15369412773) (lf 1080983764853276736) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 7305703361494888349704) (lf 1679437) (lf 1679437)) (node (lf 17181638840) (lf 891820483728162884) (lf 17181638840) (lf 17181638840))) (node (node (lf 12013756563) (lf 8412697168098940895260) (lf 12013756563) (lf 12013756563)) (node (lf 1062946280693858444) (lf 1130514566271811592) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 828755799320117260) (lf 119311307415701) (lf 119311307415701)) (lf 3227941)) (node (node (lf 119309428007063) (lf 1008905279020384308) (lf 119309428007063) (lf 119309428007063)) (node (lf 99517749035156) (lf 1130522264061280282) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332622901280) (lf 8191246163922941165590) (lf 53332622901280) (lf 53332622901280)) (lf 954857684640038923)) (node (node (lf 12819095707) (lf 1008922871206674486) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 138003608961118) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 909828290939273254) (lf 16175177957) (lf 16175177957)) (lf 1080990361923141643))))) (node (node (node (node (node (lf 155653) (lf 702645109048705048) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 1008926169741606966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 138001460625470) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 1071957877524906022) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 954846691000483864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8412526040113556504708) (lf 125351439925312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43985633099788) (lf 101164197216264) (lf 43985633099788) (lf 43985633099788)) (node (lf 2105595) (lf 909834883848290372) (lf 2105595) (lf 2105595))) (node (node (lf 29139004497941) (lf 1008892085552283676) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 1130534357481406472) (lf 7449485359) (lf 7449485359)) (node (lf 14564352199) (lf 765688907835981836) (lf 14564352199) (lf 14564352199)) (lf 3309863)) (node (node (lf 101715631349897) (lf 837768491032854580) (lf 101715631349897) (lf 101715631349897)) (node (lf 65425170161703) (lf 1130494776672829472) (lf 65425170161703) (lf 65425170161703)) (node (lf 141302345490593) (lf 972859989864153110) (lf 141302345490593) (lf 141302345490593)) (lf 837768490630152203))) (node (node (node (lf 1335443) (lf 8412490000317058220056) (lf 1335443) (lf 1335443)) (node (lf 123705863954585) (lf 1008908577555349562) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893165251) (lf 138002265931850) (lf 13893165251) (lf 13893165251)) (node (lf 132507192058031) (lf 909820588586516522) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81605370723245044590002182) (lf 8412490002516081475612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589989) (lf 8855473095452583051340) (lf 12416589989) (lf 12416589989)) (node (lf 7449747535) (lf 891787499989942280) (lf 7449747535) (lf 7449747535)) (node (lf 3195139) (lf 999917870841004112) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 981879282806997036) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040583343) (lf 137998105378828) (lf 16040583343) (lf 16040583343)) (node (lf 6510288921) (lf 8781559983183671934988) (lf 6510288921) (lf 6510288921)) (lf 3227975)) (node (node (lf 120407060603027) (lf 8855355988668131672116) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088820228122) (lf 1130507971080994852) (lf 34088820228122) (lf 34088820228122)) (node (lf 15504007331) (lf 101165405175834) (lf 15504007331) (lf 15504007331)) (lf 981886982408585274))) (node (node (node (lf 11074084997) (lf 954846689523843096) (lf 11074084997) (lf 11074084997)) (node (lf 6644129827) (lf 8412724206189379584058) (lf 6644129827) (lf 6644129827)) (node (lf 7047159877) (lf 7305541231908302716936) (lf 7047159877) (lf 7047159877)) (node (lf 132507192107185) (lf 107764488208452) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435957261) (lf 981870486713974812) (lf 5435957261) (lf 5435957261)) (node (lf 90068884532267569981440010) (lf 8855446081551400173658) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965263) (lf 7010429357724455305228) (lf 7583965263) (lf 7583965263)) (lf 3293453)) (node (node (lf 10268893331) (lf 8043699245025388494892) (lf 10268893331) (lf 10268893331)) (node (lf 16174686381) (lf 1130488178931875862) (lf 16174686381) (lf 16174686381)) (node (lf 51683154083866) (lf 7453250299084138692628) (lf 51683154083866) (lf 51683154083866)) (lf 123154362793995)) (node (node (lf 15944663597068) (lf 8855473082258443518004) (lf 15944663597068) (lf 15944663597068)) (node (lf 4228341815) (lf 1130525563401519142) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616135) (lf 1071957877122252832) (lf 61029942616135) (lf 61029942616135)) (lf 1026932871938015243))) (node (node (node (lf 1368199) (lf 918817891968090136) (lf 1368199) (lf 1368199)) (node (lf 10773348923200854310916) (lf 1080976068271767616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 828750301493461000) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 882809987549134910) (lf 2056371) (lf 2056371))) (node (node (lf 5570207763) (lf 7822338307344378200092) (lf 5570207763) (lf 5570207763)) (node (lf 26391299260428) (lf 1130485978969063432) (lf 26391299260428) (lf 26391299260428)) (node (lf 1728659) (lf 7010456379322219577356) (lf 1728659) (lf 1728659)) (lf 3195163)) (node (node (lf 396330512580509704) (lf 8855446056262632734764) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 837768498751226002) (lf 1130491477735243802) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101321435) (lf 6493992586751244533782) (lf 15101321435) (lf 15101321435)) (lf 918820090991050763)) (node (node (lf 2080595991) (lf 126450682822710) (lf 2080595991) (lf 2080595991)) (node (lf 6644392003) (lf 1130514568956166192) (lf 6644392003) (lf 6644392003)) (node (lf 62129454243941) (lf 855774094523088932) (lf 62129454243941) (lf 62129454243941)) (lf 1026943867054456839)))) (node (node (node (node (lf 286731) (lf 8264843990133075312664) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 1080983764853276726) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182403) (lf 1130534361105285182) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584211051) (lf 999890383050244134) (lf 7584211051) (lf 7584211051))) (node (node (lf 112710479093893) (lf 981868288764755992) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144912192639614982) (lf 131948912394304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 1071957875511640072) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986864223) (lf 972885278631592004) (lf 7986864223) (lf 7986864223))) (node (node (lf 46732801122309) (lf 1035913683316555804) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243495) (lf 1130491476795719692) (lf 4228243495) (lf 4228243495)) (node (lf 14564253847) (lf 7453277316283856453644) (lf 14564253847) (lf 14564253847)) (lf 3260715)) (node (node (lf 1269787) (lf 954862082686713908) (lf 1269787) (lf 1269787)) (node (lf 531454995955236886) (lf 1130507970812559392) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 140752589668512) (lf 7010483408616565243930) (lf 140752589668512) (lf 140752589668512)) (lf 1008905281637974068))) (node (node (node (lf 1089541) (lf 6862999526919656341528) (lf 1089541) (lf 1089541)) (node (lf 725166411895472272) (lf 1080966172667019322) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5973270597) (lf 1130534361910591562) (lf 5973270597) (lf 5973270597)) (node (lf 131957436039342) (lf 7305766433879904206896) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695889) (lf 7527082315773431414812) (lf 1695889) (lf 1695889)) (node (lf 828759099600830600) (lf 8412724220483030745172) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989319) (lf 999873890375827464) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 1071978764487606352) (lf 3293443) (lf 3293443))) (node (node (lf 7822122132367603810436) (lf 1080958476085542956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446959) (lf 1130491477332590612) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843417) (lf 828747003763834900) (lf 1843417) (lf 1843417)) (lf 3178833)) (node (node (lf 981871590655615122) (lf 8486457135990288580660) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 102816351084699) (lf 137999715794980) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 891797393983979546) (lf 57731139018789) (lf 57731139018789)) (lf 102261695397899))) (node (node (node (lf 13221601413) (lf 1035911484024471576) (lf 13221601413) (lf 13221601413)) (node (lf 15235063971) (lf 8486529196882861523002) (lf 15235063971) (lf 15235063971)) (node (lf 5973352457) (lf 7305577260705321746440) (lf 5973352457) (lf 5973352457)) (node (lf 1153054011731837104) (lf 999907981276201030) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288604689) (lf 85769020948508) (lf 3288604689) (lf 3288604689)) (node (lf 95669055742114) (lf 8855473103149164445786) (lf 95669055742114) (lf 95669055742114)) (node (lf 7584096337) (lf 666609716033650700) (lf 7584096337) (lf 7584096337)) (lf 3260687)) (node (node (lf 1253401) (lf 8265096202707324796972) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 1130496975025029142) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 855765298430066708) (lf 122610245001371) (lf 122610245001371)) (lf 83567178874887)) (node (node (lf 86322065875085) (lf 954865381221548086) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015844126878) (lf 138001058709546) (lf 105015844126878) (lf 105015844126878)) (node (lf 65428391780391) (lf 855771897110446112) (lf 65428391780391) (lf 65428391780391)) (lf 1008922871206674443))) (node (node (node (lf 9739988966106397196292) (lf 1026904284635594776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281699) (lf 1035944469373550656) (lf 15369281699) (lf 15369281699)) (node (lf 120410282221763) (lf 720650714149552136) (lf 120410282221763) (lf 120410282221763)) (node (lf 137454121795762) (lf 909831585313407038) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 5570256915) (lf 918820093004709916) (lf 5570256915) (lf 5570256915)) (node (lf 95119232770189) (lf 1130494775062216712) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 8781343810401557757964) (lf 46734814781461) (lf 46734814781461)) (lf 3326235)) (node (node (lf 101715094462613) (lf 8855473077860397006892) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140413874196) (lf 1130500273828397082) (lf 29140413874196) (lf 29140413874196)) (node (lf 1008928926708908190) (lf 101165136740374) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1026906483658555403)) (node (node (lf 6375596055) (lf 981896874993221686) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 138000521297968) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801099) (lf 8191246171619522560036) (lf 61030076801099) (lf 61030076801099)) (lf 123154362876000)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855139800492854706200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 1035953265466703926) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 1130525565414785092) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584211023) (lf 7453340383171314171946) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891648401540) (lf 8855446045267516456984) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15503581351) (lf 8265123241897275113548) (lf 15503581351) (lf 15503581351)) (node (lf 112713499443340) (lf 7453367386077380771848) (lf 112713499443340) (lf 112713499443340)) (node (lf 7919747166) (lf 909835983359918150) (lf 7919747166) (lf 7919747166))) (node (node (lf 86321931657363) (lf 7822230229749414133804) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 1130500272888872972) (lf 11879702695) (lf 11879702695)) (node (lf 122060287918230) (lf 855760900383555596) (lf 122060287918230) (lf 122060287918230)) (lf 3244337)) (node (node (lf 50031738707987) (lf 1035926877187342388) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515673) (lf 137999447359520) (lf 1515673) (lf 1515673)) (node (lf 7181475939) (lf 7010528444612839030810) (lf 7181475939) (lf 7181475939)) (lf 102258474139655))) (node (node (node (lf 4630585349) (lf 8043591147639215128600) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837687255184) (lf 8486421110491804434490) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7047094343) (lf 138004682096720) (lf 7047094343) (lf 7047094343)) (node (lf 62129856913489) (lf 972874282441506864) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433759) (lf 8412526031313100505116) (lf 1433759) (lf 1433759)) (node (lf 101166882275464) (lf 8486529211176512684116) (lf 101166882275464) (lf 101166882275464)) (node (lf 14966972619) (lf 5534689831825006821388) (lf 14966972619) (lf 14966972619)) (lf 3211529)) (node (node (lf 7822230220957885309060) (lf 8264979109117012951084) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215908654132681342992) (lf 1130500273425743892) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368537) (lf 720657309608706068) (lf 14564368537) (lf 14564368537)) (lf 3277151)) (node (node (lf 1286173) (lf 981883681927544884) (lf 1286173) (lf 1286173)) (node (lf 1126002723126591642) (lf 1130500274633703462) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57181383196708) (lf 84669375315994) (lf 57181383196708) (lf 57181383196708)) (lf 119852807749643))) (node (node (node (lf 7231862348606289805445) (lf 7527109335172172431384) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 8855473085556978401338) (lf 12013887651) (lf 12013887651)) (node (lf 58829174317131) (lf 7305586267904576503816) (lf 58829174317131) (lf 58829174317131)) (node (lf 974931) (lf 122058139484240) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 8264979100320919928860) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 8855473106447699329120) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 8781316788803793485836) (lf 6107603027) (lf 6107603027)) (lf 3195157)) (node (node (lf 18143619768329) (lf 8855392013067104190508) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187603) (lf 1130511268676403222) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331803290) (lf 999880487445594132) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1008889888475185176)) (node (node (lf 87971467575436) (lf 1035930175722176566) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738289045536) (lf 138000118448170) (lf 35738289045536) (lf 35738289045536)) (node (lf 127008828350631) (lf 8191246169420499304480) (lf 127008828350631) (lf 127008828350631)) (lf 1008926169741606919))) (node (node (node (lf 352267) (lf 7822338305145354944536) (lf 352267) (lf 352267)) (node (lf 11611185285) (lf 1026940568519524416) (lf 11611185285) (lf 11611185285)) (node (lf 119860593524939) (lf 747672311913824264) (lf 119860593524939) (lf 119860593524939)) (node (lf 17248755897) (lf 8191327250706466537534) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161191059) (lf 954848890023739420) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907620) (lf 1130507969201946632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48384216432660) (lf 7453223273088327909388) (lf 48384216432660) (lf 48384216432660)) (lf 3277089)) (node (node (lf 119307817394327) (lf 918833285130797108) (lf 119307817394327) (lf 119307817394327)) (node (lf 101716973625493) (lf 1130512368456482842) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332689952801) (lf 7305793441184017317910) (lf 53332689952801) (lf 53332689952801)) (lf 810742494416699403)) (node (node (lf 12819112095) (lf 112157300195382) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 138002266783818) (lf 14161633475) (lf 14161633475)) (node (lf 60480320978986) (lf 855785095410728998) (lf 60480320978986) (lf 60480320978986)) (lf 125351439925259)))) (node (node (node (node (lf 1597573) (lf 774702703086764056) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 1080990361923141686) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276495052932) (lf 1130522267014070342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960495) (lf 7453367404769078444074) (lf 7449960495) (lf 7449960495))) (node (node (lf 253963) (lf 1080947480969691160) (lf 253963) (lf 253963)) (node (lf 11208532105) (lf 8412724216084984234060) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 7453376393276635529224) (lf 1695823) (lf 1695823)) (node (lf 2105585) (lf 972886378143219782) (lf 2105585) (lf 2105585))) (node (node (lf 86321931657349) (lf 810742498040643628) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 1130514566540247052) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 891789699013197836) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 85232590957989897410068490) (lf 8043699249423435006004) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 1130494776941264932) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 765696604417376282) (lf 15504023779) (lf 15504023779)) (lf 123154362794038))) (node (node (node (lf 2483200005) (lf 810731502924365848) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 8265123232001670463546) (lf 2886000675) (lf 2886000675)) (node (lf 7047012361) (lf 1130534363252768862) (lf 7047012361) (lf 7047012361)) (node (lf 62129789796432) (lf 104465953325118) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1187857) (lf 837755296490635292) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 8855473099850629562452) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 6124985642184786214924) (lf 16040845519) (lf 16040845519)) (lf 3178765)) (node (node (lf 10256632915856673923090) (lf 981879282807078956) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11879702701) (lf 1130514567077117972) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905947) (lf 6493992585651732906004) (lf 52232909905947) (lf 52232909905947)) (lf 3252619)) (node (node (lf 18143888187405) (lf 1008905279691817012) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592315) (lf 1130512369261789222) (lf 4362592315) (lf 4362592315)) (node (lf 125909249589412) (lf 7453250305681208459296) (lf 125909249589412) (lf 125909249589412)) (lf 7114063879))) (node (node (node (lf 319495) (lf 8412553050711841521688) (lf 319495) (lf 319495)) (node (lf 29140078338083) (lf 1008918473160097856) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979639883) (lf 7231817306008113594376) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 122058139566174) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 1008892084880932892) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 1080989262411546724) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 7453160222693544607756) (lf 14295916739) (lf 14295916739)) (lf 3227927)) (node (node (lf 48930482233365) (lf 981879283881033772) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170915) (lf 1130522263792844822) (lf 12148170915) (lf 12148170915)) (node (lf 6510338127) (lf 7010483406417541988374) (lf 6510338127) (lf 6510338127)) (lf 85765531074571)) (node (node (lf 2214846491) (lf 116553870213174) (lf 2214846491) (lf 2214846491)) (node (lf 4362469408) (lf 1130534359763107882) (lf 4362469408) (lf 4362469408)) (node (lf 1071983720075411622) (lf 765702101975515172) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1035947767908483083))) (node (node (node (lf 42333143932933) (lf 8043735262827291246616) (lf 42333143932933) (lf 42333143932933)) (node (lf 15369281669) (lf 1026943867054456896) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 792708308187611144) (lf 44535388921925) (lf 44535388921925)) (node (lf 1769656) (lf 7969885260326791331908) (lf 1769656) (lf 1769656))) (node (node (lf 14161240211) (lf 981870487788011548) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 137997836746760) (lf 1433647) (lf 1433647)) (node (lf 118761551708356) (lf 7010528436916257636364) (lf 118761551708356) (lf 118761551708356)) (lf 3162407)) (node (node (lf 88520954912905) (lf 1026919677798301748) (lf 88520954912905) (lf 88520954912905)) (node (lf 101167217803412) (lf 1130525562596212762) (lf 101167217803412) (lf 101167217803412)) (node (lf 53332622835744) (lf 891795196571336726) (lf 53332622835744) (lf 53332622835744)) (lf 1008900880973791243)) (node (node (lf 14966579355) (lf 1026937269984591926) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 16845832296) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177933) (lf 101166210482214) (lf 16175177933) (lf 16175177933)) (lf 131948912394251))))) (node (node (node (node (node (lf 286725) (lf 7526974227183351070744) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 1026940568519524406) (lf 1318945) (lf 1318945)) (node (lf 55531042021381) (lf 1130522266477199422) (lf 55531042021381) (lf 55531042021381)) (node (lf 1080994217999302828) (lf 855775194034716710) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 95118293082253) (lf 8855392002071987912728) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 1080989262411497536) (lf 1368103) (lf 1368103)) (node (lf 42336164282380) (lf 972878683709308936) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056429) (lf 972885277557784644) (lf 2056429) (lf 2056429))) (node (node (lf 46731190542357) (lf 8855446047466539712540) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 1130484879725854732) (lf 3154468903) (lf 3154468903)) (node (lf 14564352151) (lf 8191120057635816423436) (lf 14564352151) (lf 14564352151)) (lf 3162411)) (node (node (lf 119307817394313) (lf 8264979113515059462196) (lf 119307817394313) (lf 119307817394313)) (node (lf 65425170161687) (lf 1130496975696117792) (lf 65425170161687) (lf 65425170161687)) (node (lf 141302345441441) (lf 999881587628425238) (lf 141302345441441) (lf 141302345441441)) (lf 98960341893131))) (node (node (node (lf 1597587) (lf 774702705905336344) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 1026922976333267002) (lf 88521223381137) (lf 88521223381137)) (node (lf 15503777987) (lf 1130522267282505802) (lf 15503777987) (lf 15503777987)) (node (lf 131957436235982) (lf 8191264189316566958122) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187975) (lf 774704904928591900) (lf 1187975) (lf 1187975)) (node (lf 11879620745) (lf 8265123246295321624660) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 909801896888844296) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 118754235842640) (lf 3227907) (lf 3227907))) (node (node (lf 117110136348821) (lf 1008900880973873196) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 1130534357749841932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272277) (lf 828744804740546580) (lf 15101272277) (lf 15101272277)) (lf 3293511)) (node (node (lf 120409073885339) (lf 8043735278220454035508) (lf 120409073885339) (lf 120409073885339)) (node (lf 32438948806682) (lf 1130511269615927332) (lf 32438948806682) (lf 32438948806682)) (node (lf 1035953273856082082) (lf 855768596964950042) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 981886979388424203))) (node (node (node (lf 13221568645) (lf 981868287690719256) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 8486511182484352008250) (lf 11208532131) (lf 11208532131)) (node (lf 5973254153) (lf 7453115184498247565320) (lf 5973254153) (lf 5973254153)) (node (lf 140753663541484) (lf 107764488405060) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2214731785) (lf 1008892084880850972) (lf 2214731785) (lf 2214731785)) (node (lf 102816082665643) (lf 1026940568922259546) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223437) (lf 7231790286609372577804) (lf 6510223437) (lf 6510223437)) (lf 3162383)) (node (node (lf 10671562903) (lf 8265060173910305767468) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833297) (lf 1130491477466808342) (lf 132503030833297) (lf 132503030833297)) (node (lf 51683154018330) (lf 891813891221798932) (lf 51683154018330) (lf 51683154018330)) (lf 774702701744422923)) (node (node (lf 17594132365324) (lf 1080962874132480052) (lf 17594132365324) (lf 17594132365324)) (node (lf 96111964126363120197550110) (lf 137999850209318) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616103) (lf 855771895499833376) (lf 61029942616103) (lf 61029942616103)) (lf 112157300195339))) (node (node (node (lf 1630343) (lf 954846689523925016) (lf 1630343) (lf 1630343)) (node (lf 10773348927598900822020) (lf 981901273039798336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 7010483398720960593928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 7453376422963449479230) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 8265060165114212745244) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292645) (lf 1130488177992351752) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 7305604284502109274124) (lf 14698569923) (lf 14698569923)) (lf 3244315)) (node (node (lf 396334361072533512) (lf 8486529189186280128556) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 1482805) (lf 1130493676758532122) (lf 1482805) (lf 1482805)) (node (lf 15101321423) (lf 828753600967917590) (lf 15101321423) (lf 15101321423)) (lf 954848888546885643)) (node (node (lf 4228112411) (lf 7114063926) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 138000521101360) (lf 13356277955) (lf 13356277955)) (node (lf 7047274597) (lf 7305793448880598712356) (lf 7047274597) (lf 7047274597)) (lf 1026943867054456843)))) (node (node (node (node (lf 286739) (lf 8412417942723020161048) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 1026943867054456886) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 1130512371275055172) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929871) (lf 7305703380186586021930) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552966797) (lf 8855419023669752184856) (lf 112711552966797) (lf 112711552966797)) (node (lf 10847144912193109417990) (lf 8265096220299510841420) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871693) (lf 855758701360300040) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986864191) (lf 999906876395864132) (lf 7986864191) (lf 7986864191))) (node (node (lf 83417800140907063963435012) (lf 1080949679992946716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 1130493675819008012) (lf 7449468967) (lf 7449468967)) (node (lf 14161600663) (lf 909828289194442764) (lf 14161600663) (lf 14161600663)) (lf 3309867)) (node (node (lf 50029725442067) (lf 981883680853590068) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416622745) (lf 1130511269347491872) (lf 12416622745) (lf 12416622745)) (node (lf 140752589619360) (lf 6272631660065350516762) (lf 140752589619360) (lf 140752589619360)) (lf 1026919677798285323))) (node (node (node (lf 872488965) (lf 810731500105793560) (lf 872488965) (lf 872488965)) (node (lf 8264866511433774596240) (lf 7822338323837052616762) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7047012421) (lf 138003205521488) (lf 7047012421) (lf 7047012421)) (node (lf 1080995317645164718) (lf 7453340386469849055280) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302663) (lf 7822230220953321111580) (lf 1302663) (lf 1302663)) (node (lf 101166882275492) (lf 8486511196778003169364) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731143) (lf 74773770665992) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 130849266532432) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309074) (lf 837764092986343468) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416605713) (lf 1130493676355878932) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272217) (lf 7010456383720266088468) (lf 15101272217) (lf 15101272217)) (lf 3244369)) (node (node (lf 981886983952629915) (lf 954862084163272756) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004372998078634) (lf 1130525563267301412) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57181383442500) (lf 891797395594592282) (lf 57181383442500) (lf 57181383442500)) (lf 1080966172666970123))) (node (node (node (lf 11074183301) (lf 83569997692952) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 1026922976736215098) (lf 11476983971) (lf 11476983971)) (node (lf 7047094281) (lf 666607517010395144) (lf 7047094281) (lf 7047094281)) (node (lf 140753663541424) (lf 108864000032838) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5436088337) (lf 837755296893321244) (lf 5436088337) (lf 5436088337)) (node (lf 102266259734699) (lf 1080983764853407834) (lf 102266259734699) (lf 102266259734699)) (node (lf 6510223377) (lf 7969660049559096819724) (lf 6510223377) (lf 6510223377)) (lf 3293455)) (node (node (lf 18143619768341) (lf 8412670155297269645356) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 1130500273559961622) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 891794095449096212) (lf 120410684874907) (lf 120410684874907)) (lf 83571943931928)) (node (node (lf 88521223348365) (lf 981886979388424246) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819218590) (lf 1130507971483648042) (lf 12819218590) (lf 12819218590)) (node (lf 61029808136231) (lf 7305793446681575456800) (lf 61029808136231) (lf 61029808136231)) (lf 1026937269984591883))) (node (node (node (lf 684626317392527492) (lf 1035911484024553496) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905692565667) (lf 116555346772032) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 738665112659066888) (lf 120410416439491) (lf 120410416439491)) (node (lf 974951) (lf 972881979022901310) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 8043735265026314502172) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 1130496974085505032) (lf 97318390243469) (lf 97318390243469)) (node (lf 48384216547396) (lf 828750301761896460) (lf 48384216547396) (lf 48384216547396)) (lf 3178785)) (node (node (lf 119307280507029) (lf 1080958476085968940) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557064724) (lf 138001058578458) (lf 3557064724) (lf 3557064724)) (node (lf 1843297) (lf 972878684648833046) (lf 1843297) (lf 1843297)) (lf 85770967531548)) (node (node (lf 6375858207) (lf 1008918473160097846) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1130534360165761072) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 891802893152731172) (lf 61030076604459) (lf 61030076604459)) (lf 123152416636939)))) (node (node (node (node (lf 1106053) (lf 6641602569237720039448) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 125351439925302) (lf 53330676293649) (lf 53330676293649)) (node (lf 1026937276964839618) (lf 1130534361507938372) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449960551) (lf 7969849217236121141290) (lf 7449960551) (lf 7449960551))) (node (node (lf 918828892453732493) (lf 1026904285038542872) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1035923583015338118) (lf 8412697194487219961932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129756131049612) (lf 882780299124572168) (lf 129756131049612) (lf 129756131049612)) (node (lf 7919747134) (lf 972886377069412422) (lf 7919747134) (lf 7919747134))) (node (node (lf 99516339626131) (lf 8043591158634331406380) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 138001058463756) (lf 12819243183) (lf 12819243183)) (node (lf 118761350283414) (lf 7453367388276404027404) (lf 118761350283414) (lf 118761350283414)) (lf 3260721)) (node (node (lf 85231410240267290920763402) (lf 98963160563764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 1130525562998865952) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 7231889373497756303386) (lf 7181492323) (lf 7181492323)) (lf 102258474139659))) (node (node (node (lf 1409392645) (lf 8264952076524132401176) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 918836585679126586) (lf 1335331) (lf 1335331)) (node (lf 5436399625) (lf 1130525566756962392) (lf 5436399625) (lf 5436399625)) (node (lf 62129856913457) (lf 999895880608383024) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695903) (lf 8486313007608072929308) (lf 1695903) (lf 1695903)) (node (lf 101166882259080) (lf 1026937270387376212) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040714443) (lf 5682263784414951669772) (lf 16040714443) (lf 16040714443)) (lf 3227913)) (node (node (lf 1237015) (lf 837764095804915756) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 138001058529300) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272217) (lf 8191075026037589147668) (lf 15101272217) (lf 15101272217)) (lf 3318163)) (node (node (lf 18143888236565) (lf 8855419039062914973748) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 138001058676774) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 6272631663363885400096) (lf 125909316706469) (lf 125909316706469)) (lf 123154362794048))) (node (node (node (lf 1105927) (lf 7822257240352062128152) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 1080966172667363386) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 675614716265152520) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 12348883024) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 837755299711893532) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 1080987063388291168) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933443) (lf 6051207673089068548108) (lf 5704933443) (lf 5704933443)) (lf 3227925)) (node (node (lf 48930482233367) (lf 8265123224305089069100) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959873587) (lf 1130512368188047382) (lf 3959873587) (lf 3959873587)) (node (lf 1126020317460381850) (lf 81370840432660) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1008889885857349643)) (node (node (lf 86321998758028) (lf 102261695397942) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362584112) (lf 1130522265135022122) (lf 4362584112) (lf 4362584112)) (node (lf 131407143297191) (lf 891800694129475616) (lf 131407143297191) (lf 131407143297191)) (lf 1008926169741606923))) (node (node (node (lf 614411) (lf 8265060162915189489688) (lf 614411) (lf 614411)) (node (lf 15369347237) (lf 1035947767908483136) (lf 15369347237) (lf 15369347237)) (node (lf 119860459299010) (lf 7305676339897124077576) (lf 119860459299010) (lf 119860459299010)) (node (lf 2097368) (lf 972881980096708670) (lf 2097368) (lf 2097368))) (node (node (lf 10403111059) (lf 8855392004271011168284) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907596) (lf 1130511267736879112) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 828753600296828940) (lf 119311307530437) (lf 119311307530437)) (lf 3326241)) (node (node (lf 101715094462601) (lf 954862082686631988) (lf 101715094462601) (lf 101715094462601)) (node (lf 101167217918116) (lf 1130514567479771162) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332287299617) (lf 882787995705966614) (lf 53332287299617) (lf 53332287299617)) (lf 837764092583575563)) (node (node (lf 14966595743) (lf 1080976068271767606) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 16845832272) (lf 15235375299) (lf 15235375299)) (node (lf 60480320782378) (lf 882806693175001126) (lf 60480320782378) (lf 60480320782378)) (lf 1080989262411497483)))) (node (node (node (node (lf 1204359) (lf 7527046284777389129752) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 131948912394294) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026937276964839556) (lf 1130525565549002822) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449927759) (lf 7453376411968333201450) (lf 7449927759) (lf 7449927759))) (node (node (lf 385035) (lf 6641602571436743295004) (lf 385035) (lf 385035)) (node (lf 12416589991) (lf 1008918473831350348) (lf 12416589991) (lf 12416589991)) (node (lf 5436465227) (lf 891787498379329544) (lf 5436465227) (lf 5436465227)) (node (lf 2105569) (lf 999907975907491910) (lf 2105569) (lf 2105569))) (node (node (lf 99516339658901) (lf 94562295398444) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 137998105182220) (lf 16040452267) (lf 16040452267)) (node (lf 6510288981) (lf 909804095912099852) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 102815008792731) (lf 8265060178308352278580) (lf 102815008792731) (lf 102815008792731)) (node (lf 32439015923739) (lf 1130496975964553252) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789635) (lf 8191120065332397817882) (lf 15369789635) (lf 15369789635)) (lf 131948911968263))) (node (node (node (lf 4630683653) (lf 8855247886883911794712) (lf 4630683653) (lf 4630683653)) (node (lf 3422871587) (lf 8486484160886587736122) (lf 3422871587) (lf 3422871587)) (node (lf 5973352517) (lf 138004682096744) (lf 5973352517) (lf 5973352517)) (node (lf 62129789796400) (lf 104465953521726) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1140957193) (lf 85766202376220) (lf 1140957193) (lf 1140957193)) (node (lf 90067113590792198824411146) (lf 1080980466318524500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071978770998051014) (lf 6272559594774731063308) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3195149)) (node (node (lf 10256632912558071889926) (lf 1008900880973955116) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 132503030849709) (lf 137998642053140) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 828753600833699860) (lf 52232909840411) (lf 52232909840411)) (lf 3187075)) (node (node (lf 144131132739452940) (lf 8855446060660679245876) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 35738356211759) (lf 1130514568285077542) (lf 35738356211759) (lf 35738356211759)) (node (lf 1062975421309026468) (lf 7010555469509138186272) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 7114063883))) (node (node (node (lf 581639) (lf 8486340027006813945880) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 1026932871938015296) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 7305604282303086018568) (lf 58829979607107) (lf 58829979607107)) (node (lf 64877763379250) (lf 130854232637544) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1204243) (lf 1026906483658850332) (lf 1204243) (lf 1204243)) (node (lf 26391299309604) (lf 1080990361923174502) (lf 26391299309604) (lf 26391299309604)) (node (lf 14295916691) (lf 6125012663782550487052) (lf 14295916691) (lf 14295916691)) (lf 3277079)) (node (node (lf 48929945329673) (lf 8855419034664868462636) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170899) (lf 1130525562327777302) (lf 12148170899) (lf 12148170899)) (node (lf 6510338079) (lf 720658409120333846) (lf 6510338079) (lf 6510338079)) (lf 837755296490422283)) (node (node (lf 2214846487) (lf 119852807749686) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 138001058758704) (lf 1597507) (lf 1597507)) (node (lf 127008761233574) (lf 8191120070829955956772) (lf 127008761233574) (lf 127008761233574)) (lf 119853881704459))) (node (node (node (lf 42334217805837) (lf 8265096191712208519192) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229502117) (lf 1035951066443415616) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 882806691161735176) (lf 44535388921869) (lf 44535388921869)) (node (lf 17181638840) (lf 8191246189211708604484) (lf 17181638840) (lf 17181638840))) (node (node (lf 7748434236364146507923) (lf 8855419025868775440412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 1130522262853320712) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708308) (lf 7231889365801174908940) (lf 118761551708308) (lf 118761551708308)) (lf 3211559)) (node (node (lf 101715094446217) (lf 1035926877187260468) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307680295) (lf 137999044902938) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332220182560) (lf 972859988790345750) (lf 53332220182560) (lf 53332220182560)) (lf 94565113888779)) (node (node (lf 12819095703) (lf 1035944469373550646) (lf 12819095703) (lf 12819095703)) (node (lf 5704884293) (lf 138004682702958) (lf 5704884293) (lf 5704884293)) (node (lf 16175177901) (lf 972878685722574886) (lf 16175177901) (lf 16175177901)) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 548869) (lf 7822122132363240767512) (lf 548869) (lf 548869)) (node (lf 35736342749209) (lf 1035947767908483126) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747289283) (lf 1130525565012131902) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 891803991053746214) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 8265123213309972791320) (lf 112710479126669) (lf 112710479126669)) (node (lf 10846928735012479320070) (lf 126450951569472) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43985633050636) (lf 999900281473581064) (lf 43985633050636) (lf 43985633050636)) (node (lf 2105581) (lf 999906875724660804) (lf 2105581) (lf 2105581))) (node (node (lf 46732801155093) (lf 8486529180390187106332) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 1130485979237498892) (lf 4228243499) (lf 4228243499)) (node (lf 14967054535) (lf 8781415867995595816972) (lf 14967054535) (lf 14967054535)) (lf 3195179)) (node (node (lf 119309428072601) (lf 8855274923874838855732) (lf 119309428072601) (lf 119309428072601)) (node (lf 531458844581576742) (lf 1130500274231050272) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 140752589668568) (lf 6272613645666841002010) (lf 140752589668568) (lf 140752589668568)) (lf 918833285130780683))) (node (node (node (lf 1597603) (lf 8855211858086892765208) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 1035930175722225722) (lf 123705863938201) (lf 123705863938201)) (node (lf 1035941177349128326) (lf 1130525565817438282) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957436235950) (lf 999892582073499690) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302673) (lf 810733698457960476) (lf 1302673) (lf 1302673)) (node (lf 12416491657) (lf 981901274113589332) (lf 12416491657) (lf 12416491657)) (node (lf 6375989323) (lf 909801898499457032) (lf 6375989323) (lf 6375989323)) (node (lf 3252619) (lf 1071975465952673872) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283269) (lf 1026915279751790636) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 1130485979774369812) (lf 1450033) (lf 1450033)) (node (lf 1777877) (lf 675621313334919188) (lf 1777877) (lf 1777877)) (lf 3195211)) (node (node (lf 120409073868947) (lf 8265096207105371308084) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 1130512369127571492) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 882790194729222170) (lf 1876069) (lf 1876069)) (lf 1026922976333217803))) (node (node (node (lf 10000375941) (lf 1008889885857595416) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 1008908578226700346) (lf 11476967587) (lf 11476967587)) (node (lf 7046995977) (lf 630578721601978376) (lf 7046995977) (lf 7046995977)) (node (lf 1153054011731837104) (lf 108863999836230) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288473609) (lf 1026906483658768412) (lf 3288473609) (lf 3288473609)) (node (lf 102815948431523) (lf 8855464095949909688410) (lf 102815948431523) (lf 102815948431523)) (node (lf 7583965261) (lf 7305577262904345001996) (lf 7583965261) (lf 7583965261)) (lf 3211535)) (node (node (lf 10671546515) (lf 918828889097732140) (lf 10671546515) (lf 10671546515)) (node (lf 16174686353) (lf 1130493676490096662) (lf 16174686353) (lf 16174686353)) (node (lf 50033282596890) (lf 101165002522644) (lf 50033282596890) (lf 50033282596890)) (lf 83571943850008)) (node (node (lf 88521223397525) (lf 102258876825654) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819316910) (lf 1130534359494672422) (lf 12819316910) (lf 12819316910)) (node (lf 57731273252903) (lf 7969849211738563002400) (lf 57731273252903) (lf 57731273252903)) (lf 1080976068271767563))) (node (node (node (lf 1122313) (lf 981868287690801176) (lf 1122313) (lf 1122313)) (node (lf 11611185315) (lf 1008922871206674496) (lf 11611185315) (lf 11611185315)) (node (lf 113813212455107) (lf 7305631303900850290696) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 891817185193279550) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 8412634117704157593628) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292621) (lf 1130491476527284232) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 7453178237092054122508) (lf 14698569875) (lf 14698569875)) (lf 3277083)) (node (node (lf 88520954929301) (lf 1026915280154820652) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557179428) (lf 1130494776270176282) (lf 3557179428) (lf 3557179428)) (node (lf 14967070927) (lf 6494019608349008805910) (lf 14967070927) (lf 14967070927)) (lf 981870486713761803)) (node (node (lf 6375596059) (lf 131948912050230) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1130522265537675312) (lf 13624713411) (lf 13624713411)) (node (lf 7584161895) (lf 882795692287361060) (lf 7584161895) (lf 7584161895)) (lf 1035951068658057312)))) (node (node (node (node (lf 548883) (lf 8486204919017992585240) (lf 548883) (lf 548883)) (node (lf 35736342700049) (lf 123152416636982) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747289221) (lf 138001863278660) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929839) (lf 101166478917674) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 774704907479523460) (lf 8412724187497681911832) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 88859811120685952352403462) (lf 954875278302806092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 7969849198544423469064) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986733119) (lf 909835981749305414) (lf 7986733119) (lf 7986733119))) (node (node (lf 83418980732527781374738436) (lf 810742495222071340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 1130494775330652172) (lf 7449600047) (lf 7449600047)) (node (lf 14966907031) (lf 101164465651724) (lf 14966907031) (lf 14966907031)) (lf 3178801)) (node (node (lf 50031738724379) (lf 1008905279020466228) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515701) (lf 1130512368859136032) (lf 1515701) (lf 1515701)) (node (lf 1859683) (lf 828753601236353050) (lf 1859683) (lf 1859683)) (lf 98963160465419))) (node (node (node (lf 1409359877) (lf 7527082313574408159256) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821505688) (lf 8043699252721969889338) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4765294601) (lf 138003608223824) (lf 4765294601) (lf 4765294601)) (node (lf 131407076245678) (lf 891809488611885104) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 8043591149838238384156) (lf 1433735) (lf 1433735)) (node (lf 96768164659336) (lf 1008922871877861460) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449862223) (lf 972852293282758664) (lf 7449862223) (lf 7449862223)) (node (lf 3350935) (lf 1071975465952804952) (lf 3350935) (lf 3350935))) (node (node (lf 7822230218758660702340) (lf 7527109346167288709164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 1130494775867523092) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777817) (lf 828750302298767380) (lf 1777817) (lf 1777817)) (lf 3342673)) (node (node (lf 981886983818403986) (lf 8855392017465150701620) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1126004372998078618) (lf 1130534359360454692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57181383442468) (lf 909811792493494298) (lf 57181383442468) (lf 57181383442468)) (lf 112155286831115))) (node (node (node (lf 13221666949) (lf 1080947480969265176) (lf 13221666949) (lf 13221666949)) (node (lf 12013854883) (lf 8855464078357723643962) (lf 12013854883) (lf 12013854883)) (node (lf 7047159817) (lf 666607518621007880) (lf 7047159817) (lf 7047159817)) (node (lf 140753663525040) (lf 111063023091786) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5436219409) (lf 7527109337371195686940) (lf 5436219409) (lf 5436219409)) (node (lf 102266125508770) (lf 1026943867457142880) (lf 102266125508770) (lf 102266125508770)) (node (lf 101553901350691461298487312) (lf 8191020978444014092300) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3326223)) (node (node (lf 13745439023113) (lf 8486457131592242069548) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 138001058545686) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868874) (lf 891794097059708948) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 83567178874891)) (node (node (lf 720662262378037388) (lf 1008908577555300406) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015844126878) (lf 1130512369530224682) (lf 105015844126878) (lf 105015844126878)) (node (lf 4353927054535982596166) (lf 882793493264105504) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 116555346771979))) (node (node (node (lf 106507) (lf 83569997774872) (lf 106507) (lf 106507)) (node (lf 125906229436579) (lf 1080980466318344256) (lf 125906229436579) (lf 125906229436579)) (node (lf 981897982156300482) (lf 828753600028393480) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974903) (lf 999903577189777470) (lf 974903) (lf 974903))) (node (node (lf 10403094675) (lf 8412670146501176623132) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577741) (lf 1130500272620437512) (lf 130304007577741) (lf 130304007577741)) (node (lf 48384216547348) (lf 7010483400919983849484) (lf 48384216547348) (lf 48384216547348)) (lf 3211553)) (node (node (lf 88520954929289) (lf 837768490630168628) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973740181) (lf 1130507970409906202) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332690018385) (lf 1071957876451164182) (lf 53332690018385) (lf 53332690018385)) (lf 85769020735499)) (node (node (lf 10805829787) (lf 1026932871938015286) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 138001461477438) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 828755801064947750) (lf 58830516477995) (lf 58830516477995)) (lf 1080987063388209163)))) (node (node (node (node (lf 1204357) (lf 774702702415675416) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 1080989262411497526) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 954875284410613892) (lf 1130514570432561222) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076833871) (lf 8191210146121038413866) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 918828892453707908) (lf 8855464059666025971736) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879637157) (lf 981896876067078220) (lf 11879637157) (lf 11879637157)) (node (lf 1062962225558880396) (lf 8191237149027105013768) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7919616062) (lf 999907975236288582) (lf 7919616062) (lf 7919616062))) (node (node (lf 117108525670547) (lf 8264952087519248678956) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 1130507969470382092) (lf 16040468655) (lf 16040468655)) (node (lf 122060287819926) (lf 7453376395475658784780) (lf 122060287819926) (lf 122060287819926)) (lf 3309873)) (node (node (lf 85232590831888008332066826) (lf 1080962874132135988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115755) (lf 137999447556128) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181459523) (lf 7305676349792728727578) (lf 7181459523) (lf 7181459523)) (lf 4295409675))) (node (node (node (lf 2483134469) (lf 8412526029114077249560) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 8855355991966666555450) (lf 2617548835) (lf 2617548835)) (node (lf 7047159879) (lf 1130534362850115672) (lf 7047159879) (lf 7047159879)) (node (lf 62129856716849) (lf 972874283515314224) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 810733701947621404) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 8855464092651374805076) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 5903624713299868942348) (lf 14966972615) (lf 14966972615)) (lf 3260681)) (node (node (lf 84022336846697872777953286) (lf 918828887084367916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645491191824) (lf 1130507970007253012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1794139) (lf 720657311219318804) (lf 1794139) (lf 1794139)) (lf 3342687)) (node (node (lf 18143888236557) (lf 8412724202890844700724) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 1130507971215212582) (lf 35738356244535) (lf 35738356244535)) (node (lf 129757741859012) (lf 828753601639006240) (lf 129757741859012) (lf 129757741859012)) (lf 123151745286155))) (node (node (node (lf 73735) (lf 8043618169236979400728) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 954875276826345536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 675614717875765256) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 130854232637520) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 954848888547180572) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 1035953265735155812) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 6272568601973985820684) (lf 1745107) (lf 1745107)) (lf 3162391)) (node (node (lf 48929945346057) (lf 8412697176895033917484) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959840787) (lf 1130514567211335702) (lf 3959840787) (lf 3959840787)) (node (lf 1826911) (lf 972858890352525332) (lf 1826911) (lf 1826911)) (lf 774704900767711243)) (node (node (lf 87971467526284) (lf 1080966172666970166) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362584096) (lf 1130525563669954602) (lf 4362584096) (lf 4362584096)) (node (lf 130857387704518) (lf 999887084515360800) (lf 130857387704518) (lf 130857387704518)) (lf 1026940568519524363))) (node (node (node (lf 1155085) (lf 8412634115505134338072) (lf 1155085) (lf 1155085)) (node (lf 12148056197) (lf 119853881704512) (lf 12148056197) (lf 12148056197)) (node (lf 119860593516738) (lf 7453250292487068925960) (lf 119860593516738) (lf 119860593516738)) (node (lf 2097336) (lf 1071961172301643838) (lf 2097336) (lf 2097336))) (node (node (lf 12013723795) (lf 8265123215508996046876) (lf 12013723795) (lf 12013723795)) (node (lf 1062944631225090188) (lf 1130512367248523272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 7453232280287582666764) (lf 117112149942421) (lf 117112149942421)) (lf 3178789)) (node (node (lf 119307280507017) (lf 981883680853508148) (lf 119307280507017) (lf 119307280507017)) (node (lf 101167217918100) (lf 137999044706330) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332622901328) (lf 891795194960723990) (lf 53332622901328) (lf 53332622901328)) (lf 94562295316491)) (node (node (lf 10671579287) (lf 981901273039798326) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 138003206307928) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830449360938) (lf 891813892429758502) (lf 58830449360938) (lf 58830449360938)) (lf 126450951569419)))) (node (node (node (node (lf 1335431) (lf 8043555118842196099096) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 954865381221597242) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 138001997692998) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 891806190077001770) (lf 7449927727) (lf 7449927727))) (node (node (lf 647179) (lf 7527046286976412385308) (lf 647179) (lf 647179)) (node (lf 11879637129) (lf 8855446073854818779212) (lf 11879637129) (lf 11879637129)) (node (lf 5436465223) (lf 7969885227341442498568) (lf 5436465223) (lf 5436465223)) (node (lf 17248952545) (lf 999910174259544138) (lf 17248952545) (lf 17248952545))) (node (node (lf 117108525703317) (lf 918828887084285996) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 1130522263121756172) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332377) (lf 8191264172823892541452) (lf 53332287332377) (lf 53332287332377)) (lf 3162439)) (node (node (lf 120407194837147) (lf 8412634130898297126964) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088820293674) (lf 1130500274499485732) (lf 34088820293674) (lf 34088820293674)) (node (lf 15369789603) (lf 765696606027989018) (lf 15369789603) (lf 15369789603)) (lf 131948911968267))) (node (node (node (lf 9463472261) (lf 837753097467379736) (lf 9463472261) (lf 9463472261)) (node (lf 6644097059) (lf 981886980462428218) (lf 6644097059) (lf 6644097059)) (node (lf 7047094341) (lf 5460866824533992112136) (lf 7047094341) (lf 7047094341)) (node (lf 62129789599792) (lf 1071961177267748926) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 2214731789) (lf 918820090991263772) (lf 2214731789) (lf 2214731789)) (node (lf 90068884478223274941366282) (lf 8412724223781565628506) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465229) (lf 6493920523659648335884) (lf 5436465229) (lf 5436465229)) (lf 3244301)) (node (node (lf 10256632915856673923078) (lf 94565114052652) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16174686383) (lf 1130525562193559572) (lf 16174686383) (lf 16174686383)) (node (lf 50033349713947) (lf 6494019607249497178132) (lf 50033349713947) (lf 50033349713947)) (lf 3219847)) (node (node (lf 17594132414484) (lf 1026919678201331764) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362592311) (lf 137999850012710) (lf 4362592311) (lf 4362592311)) (node (lf 129757741613220) (lf 101165807829024) (lf 129757741613220) (lf 129757741613220)) (lf 131948912050187))) (node (node (node (lf 1122439) (lf 837753100688637976) (lf 1122439) (lf 1122439)) (node (lf 55528894275589) (lf 1035940071326974016) (lf 55528894275589) (lf 55528894275589)) (node (lf 99739700883462732043010058) (lf 693629114774667272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 7305793463174249873470) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 85769021030428) (lf 1543675923) (lf 1543675923)) (node (lf 26391299309580) (lf 1130480481410842632) (lf 26391299309580) (lf 26391299309580)) (node (lf 1794259) (lf 6272586616372495335436) (lf 1794259) (lf 1794259)) (lf 3293463)) (node (node (lf 48930482233353) (lf 8412724198492798189612) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550824099) (lf 137998776467478) (lf 12550824099) (lf 12550824099)) (node (lf 6376087631) (lf 720658410730946582) (lf 6376087631) (lf 6376087631)) (lf 85766202163207)) (node (node (lf 4228128799) (lf 123151745286198) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1130507971886301232) (lf 5033746499) (lf 5033746499)) (node (lf 130857387475110) (lf 101166076264484) (lf 130857387475110) (lf 130857387475110)) (lf 1080983766396960858))) (node (node (node (lf 80999653353768227677749252) (lf 8412670144302153367576) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 123152416636992) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 891813890416492552) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056411) (lf 891820485338775620) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 8412724189696705167388) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 1130525561388253192) (lf 3288719399) (lf 3288719399)) (node (lf 117112082825364) (lf 7305676342096147333132) (lf 117112082825364) (lf 117112082825364)) (lf 3227943)) (node (node (lf 119307280490633) (lf 98963160481844) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680279) (lf 1130534358689366042) (lf 34638307680279) (lf 34638307680279)) (node (lf 141302345490649) (lf 999881586957221910) (lf 141302345490649) (lf 141302345490649)) (lf 1080958476085461003)) (node (node (lf 14966579351) (lf 116555346772022) (lf 14966579351) (lf 14966579351)) (node (lf 6778626117) (lf 1130512370872401982) (lf 6778626117) (lf 6778626117)) (node (lf 15906676941) (lf 999900283486847014) (lf 15906676941) (lf 15906676941)) (lf 702645108377616408))))))
set_option maxRecDepth 524288 in
private def p32909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea416982cd16d20b543688b6515ca0a640638b6716fa08ec16187090e0e1cec39f86ff0e223c8c7d083bf0b82171419c8b7f0c62189a817cbef205b0a6414e8ba305aa2f7a815cfe1180140a660084a9181540963409024a04f091c1675025859e0b3401180b31e111b4e11a82ce821b04341abc3c30776279215cc1ef1ebd04361d083a306ae0d541a782b90da63c9408646d185520a9c5b582d516c904361698b6f15e63c9c5a89025162e03447da902103922cdc5c5814d1e4e2d440688fb503922e2c0ee9021166e016409b86d70dba1cf439c86d10e020434791803b176e0a6c5d1502585b20b5c5d182a517bd1b4e33f86811e4a2dbc7938b51204a2e2c0f781b11ebe03bc58b8b37017a053c36950259e4e2d4406281530da53c9e0fb8f268da7408c02b82d300d61ac4359873d0e7e1bec3698f23176e043458b82d905ae2e8c14b8bde821b19fc3409021166e04340d981ad035e029c00b808ea04319fc3409020a04719fc340802d005e2c5c59b902181de072c0d7501f8956129c2508fe116e940760fc83caa0370c8c1e74f7181a63dc2582c153029e2cac7af8b04a0330d3c1d0501796d217b45ba4ec59d8a2b9280ac6830d0a12ec80350138cbe40462ee862ea01f0bf417f8bb0a01b12ec2b5500b87be004a804c0b5200f193c31550058956129c7f4500381de3d02789c0a71e252ca68018b29160a06d45844b29837606dc594500396562d8c0dc8b0a965b2cb40a68b46a00301840fe81489fe71cf43824fd79fe63f5c5884fff82a601aa7fec67f17a23b8c5e74ffb8e761bfa7fccb4b16622bb47fbc14f026d3fd606380c115bd3fce16d82d717393fc63788fef8e761ad27e9c05b1fa53fb62f68bbc9fd719fc25484ad1fd32ef47718bba8d4f01643534fe7819e028a7f2c34f06cd3f8e1f384989fc319fc7efcee318313f7606580c715cd3f6e54386111ef91a9e05186c90d4e1b6c0a04f839f060cd27ecc6350b8a2b727ebc2d5161905ee020817a9fab28743088a189fa700bc0354fd1977a173460b4fcf8e7e1af278ecf1d06693f365dd85c317893f2e2e685c5183d3f2633f8b6716ea17347718b729d973ec47654fc79832143c6174fc59632143c5904fc38092023a7e0cfb11f691bf6039805b04763e8415f86fd1f7f1cfc3834f779eee1bfa7dec6c50e7a1aea7ddc04b01253ee65e78fb7886a2f4a7dac03f011d3ece340860b14a13ec60308faf00da05bc0b481d09f5f00fc02081d49f5b12a42568c168d5f028c35786ce9f571b240514fa983fa3cca7d3c05b00ba2eea7d2c2891f4708d41684fa184760a227cfc50f17c23e762e68f989f370aec5294f9987be10827cbc02305a13e5618d82d09f273d7c5c34f918cfe12a42568f8f97c63b8c5f04f8d8c6e18d46184f8b9dc630727c4c6db026d3e1e0358003026d0cde19b80a29f0b1af47c1c73f0e213e067bc80a28e2f1c5c0514f7f8e761b6a7beca8b0c2a2a227bdc6850d06191a7bcc6db1eef1cec36447178d963b5c09b43378d9a0cdc356c6ad0e2d3dd62f68b569ee701c40398b689edf3dbc5d04f71839a3c4a7b7c2d517953db639e86d69ed7016401880c502a63c6603580a31e321ac27b4c7390dcd2e965d28ae9085e2e9a7b3c681049a0b427b2c5c108413d8e18d83ce9ec30c7c1e74f5f83923d227aec73f0dc53d6e17c8f59848e0b427abc6e30e7e1b1a7aac1f31ea71a047a8c31507953d3e37682189e9b032c10b8f4b81463c643764f498d0219fc0d646a18d421ac40354f478d0207cc1e54f4581461b247a1c6a70db604e27a0c1f91e113cfe07681489e7b0a1c79dc6dd0e721c0279cc13700d61b5c39e86b09e6f1cfc3694f359e2e30ca799c681079d3cc636f823b050e3cbe35687029e5b164c2f84f2b9dc61462794c70301461ab43664f278d0219fc7904f258d020f1a791c23b050d3c8607a81b09e3f0ccc78ec0a31e371c3c78cc73d0d893c5e33f80cf06661c3c35086c50146127424f8f0e9e2b06cc0da81b716822c94789c047011d3c4633f84ab094e3c3e6108ee318553c3605380a9079d3c2e33686949e131a0433f81b08cf3198421384b70a250f2632f85d8878f0f2405983c684a3149c33c424f849e09443354f07899615da782c20b0af13c0e04384989e030c9c1ea4eff8d3619da77ec69b0ce93bee12580289de7135c2938ef29df3134c2a14ef78cde1a5a1c8c11d07213bd610983d69de7049427e439186b20e441bb411f89ae14a408f84fc9de308341eb4eef8d020ebc1d8835f0595169601180250b493bb618c82ca9dd719bc1df83869dd3092412383b29dcf0ebc1d982471dcb0c6c1654ec787da3b1a771c4b107da11da76fcedf195210cc64f4ee18d3a19f276fced9195a10dc64e4edd866a3b6e37d873d0e1d0ece34083b29db311242188ca282f7017c06b817b00d93b5e39c86dc9dab0d641ba4ed3816200a2125c249049619aa768c0d703e205bc1154ecf893a133a766c5590af53b2e06b81f102de08b2119c0d700be0614036422f8466029c1174ec981b60d22763c4b108dd3b1657c853d15fd3b0e03283e5084d3b06140826f00513afe22b85409d7b0c741664ebb88ae17d275cc6030d113ade22b85468c1f03ec0d544dd89b61374014460d8c1a183c0514eb5865e1902759c24d06320a52758c32f05b9) (ReplayFast.packedGroup 6 0x3cec5a8830b03de2d14062809d00ae2d341e8879720593cee0f780671e7641240628fdd170d412604e81ef03f63c9c0ec8057210a0c2c79c904302a62cac5ca9021161601bc84387030e6a4122843c0b30d023c8c1438fa317093ce602b8f870e6a1c0c143800d000a3ce279dc09d03de07ec0ec80b300ae1a04842830b1e76421c5ca81531f0e1cd43818f23050e422e7d18bd69f0f015c35c86df1f0d3cee842830b013a07bc0ec80b300ae031405e8b0b204241945958b85029e037c7918f3b026d421e842830b013a076405a80b300ae421c39c86cb0e020a1c146800b0b82028c3179089895e3c42843c09d20fa421a7bbcf770519421e0f78b97089a2e4a842c09d03f207bc0ec805720462e2c062815300d61ac439e86d7027d420e33f868107762732840cb911dc62e3a83ec6dd03b2015c0a9813ea0ef076402b867f0d02054c09b821701ba41da04ec09d03de07e479380570d022d145a880c5061641f483783d1205a41fe1e187a0a05b3c9c0f78b4503f22d441e881fb16ba41cc0ec80b301461b1439e870f067218c4816507d9e4e07ec5ae907303f22d4418581ef168a03140ec80b50166015c33f868120f6028c362873d0d7641f4583802d20fe410c59380ef035e06cc040847908e62d5c23e8b58a0ff3c9c83e8b07005a07ec5ae907303f22d4418581ef168a03140ec8057016641ec78c46a18d421b1283ecf2703f62d7483981f916a20c2c0f78b45018a076402b80b320f6028c362873d0d624084593802f02b201aa83dc07300de2d2c83cd065160d41ce33f84a709562d5c7718b54813b07bc0fc80b300ae19fc340838120462e2c062815300d61ac4359873d0e7e1b1436b86bd20e6027417f830517be2f34812906505a20b4c58b802300fe41de0d981aea0e707e40f78b8b02a6076402b9073166e037c09c5075894e028a839c1f903de2e2c06281fb180e076402b9021162e01bc0519071894e1284255902aa0df2f7c1c08b4ca0db07747a4867f0d0206c4077820503ae035406e81b3060a08ec03981370dae1b7439e87390dda1b2c380821901460a3c2b6867f0d0206c400e849b0c2e02e42b583171e2230ea835c7350e1941a63408b9f1eb22f22833d06716fd0b9612382e4a0cf0e6c5ed500181da4002832c68105ce0b32831cfbd0145418639f905f8d8e028a7abc39b01463d5c0ca42b9818a02f45c182b9161d417607080df16ce3c9c5a4505b97920e6c5ef42e58d020b941675043829e410a35ac65f0d6941661cd8194a0af3fbc35f505581ca04da829c39b0579414603982bc949b2934051504f82ba055c593504d87760f52825c31105a10c663408318a0931b3405184a1094e12ac7f08b90a08f015c06281dd042e04dc7bf86f0a08b1ce43854b058cfe1a040d68f0901de075c03b8f27160a2c9c821c159168941063868fc38e6a1b0a176c0d505da3f0a357c6af0e5d0c66126831905a140f62178b70a06f1cd4355502d9e4e02d40fd862b16ba1a445b04f67802e00fc0eb81ae9e973d2c10d4a4d8e721b2a388c6cd01451c165b78f2716a11bf60a68368857f0d3c1b4410d8cfe1a040868a4d1e4a40b4793903717be2d4402c87051716032c0ee82bf016602d40fd8c070dfa2f341688f67004e2edc23b82ff180201d42538f1d0c6218ac81f46fd819601cc17e8711181618ac31786310b823c7437e84ab176e17545ff4711895e1c4215fcf27206e2d443828b8b03ba01645ef867f0d0206c40d68023004a03bc0eb903d179a0afc8208c0b0e22126c254847718011c4617e807301961c42820c6611f0612ec81dc4b90a313e0e3418685200d0afe5ef8bcd05fa01cc065867f016e11dc600903b06422edc37e823b0b820afc31287070c623e0a81dcbdf179a0bf403980cb2076302a81ecf2716a2077406580590cfe1a0481282d1011a02dc17d831d08e6302c6008075207712a4388d03d1e391c1681b8bdf0cfe1a040f781b1035a3d7c01180ef03662c5c59b806f018200d403f86bd0d761cfc39e87110e0a40ec16882fb063a0cd481fcc0b207b18dc601503b962e01bc5ef8bcd05fa0afc11d8239176e2e8c14c8beea0730b445e65037950e0d5e3408356a05b3c943408b6f206e0d5e1ab902ca06f3c945438b6e874b0d3c1d24a878d022a1a81ac63714a9409e340902712692a1e1ab8a28949b04347928a4d06ae2a1a813c3c312512a1e813832718120f5432f82a30d0a16e414e893f15060d0c19d8a8b0bc61ad45435027949a409c4f283c317dd409e52683bb17dd2936340893506860cec5148f25204e1a0452a865f0d0a0a7415185b913aa29341df8c090bc6294435ac5d90bba12e4315410d8d6a0434193868113aa28a4368c3bf07a91ad608686811e4a1b4435a8bdf206740b451446b58d0228a481986810d6a40b61df89d48d6b0cb419482d3204a3c9c34087ab0f522d445e6902d05aa0b5c5db8ba3162e08ec153902105862bcc59b87092046053c39d86b500d540ce3408a29204f27541df8bee8da32db45b5810d1e4a2dbc34086d1204e2d9416a8b69063a3dec52a832f1451409e0868f2516de2dac368868105a60a641538ae5018e409c5b380b716de2dac18086810f561ea45b4832504760b0c38487070e761cfc37f87111e463e841df85c120630ce431886248da30c04340810d0f56)) (q (ReplayFast.packedGroup 6 0x1c2283ec09d16ce2edc5d8839b165e2ed4342868105e60dcc1b489828e270b4c02b906505d62ecc5cd830100620ccc0358fef0e250f067ff8b0f013a2d9c1458153018a076405980570d02085c1dc86f307820e6c39c8bb10e2a0b3483282d306662eca7ffc09d16ce01c41458153018a076405980570d0206dc10b83b90de60e6c39c8bb10d820b34169802d00fd0ee6072807107712fee0d98fff042d0a2e340828b078e2fec83bc38120d140e60598681046a08ec81c5069840a417609a809d0406300c21a900f88962ffc2838c049fff3d0c3784f8997fe10d46014bfb8d020a2c1e383bf176d0ee60ca82979e861b92145c153018a02740ec8057052e0a2c5b3807120aa1b5c36e873d0e721ac436583b901462fec5cd8f87806201aa5fdc0c5014e015c035802b005a2c3c176808f17660bac8074ba5805a3e221dcc0b5016619fc32f8feb1ffe2f1c5e1862f04022edc841835708b62ef477185dc8517054c062809d03b241741dc8b6b05162d941728ba516d10a2e0a980c5013a076405a80b300ae08dc79c8f87061a1cd45bf870305150ee60ec905d0772054c062805720aa1b5c39e86b117f62c4c016806aa0bb054c06282ff1e712fee02b815303b2415436e87390e021b5c39e86b1018a02d40598bfb1e7201ac186800500623cec145c28b208717043174f89836e01fa79dcbdb05ca2eba5fdc15303b203145d2c3051e710a5e14b8205013a074c1dcc05702a607641dc90550dae1cf435886dd0e721c040a980c503b202d405980571e7201ac17f8305061a00140189069051641942e0862f17b50ee60a980c5013a07640598f3905fe0c145b5906516d10a5e04e81b302a603140ec80570cfe2d9c03880e520aa1b7436d87390e761b2c3728195032e0a5c5de8ee317760ae621a8bbe852f01c40ec853d178608045db83570772116c051409d83b202d4059867f0d0207e40fd81ef013a3cec14b8ba505722edc5e18b83200a42345d8902505a20b4c0118027035e11dc0d98bbd00ea2fec1e88bb320fa419439c8b0f0d8201fa5fdc153200a0ae410b90470de6417439c8b2f0d82408403f8b0e974b07ec79380b501660c6483b8f81174a2fea7c0c67f0cc201cc03a8f2b17a12fee18c82971e7607bc0fd81f91e4e076402b8bfb179a2e1406281532086028c3648f810e76000c7c45043863202d40598661061e42845ed4f819e7607bc18c8b8502a603143504bfb9e7607bc0fc8f2703b2015c33f8681213a3e04821815317122e2c84f8b2b060e00b407780a3035e1b140d9873d0d7601fc16b8bfa9f03427414b8f3b03f2076402b90a30006408c09b83071f01429e02b8f18a14b0c1c17e8bdea14707ec0fc8f2703b202d405980570cc2427435080a3060e0c2460590a18c5e175428c46a180ae1a8284fcb0b20422caa84ec1ef2137031484cc0c9172541de18c82971e7607bc0fd81f903b2015c6038b9517ae031403983072132028c36286c90e7a1cec37686db20ee0f445fc829d17d142660fd867f212a309c7718c1d093e30ba14bcf3b013a07bc0fd81f903b202d433f82971786301c5ca831917ae2fe4039830705322eb47b59095212f309c7718c1388ee30741f3842f1825425605a80b3094a12a460e8c3b2127175431743bd8bda309a14bcf3b013a07bc0fc81d9016a02cc02b867f0d020a5c15c8bb71706054c7ff9005211a2ec481282d105a6008c01381af08ee06cc5de8075077a1cfc35e807f161e41945d983d106023c7a1dec6c70dde028c1de8216a11b02748028fff1e7607bc5c1815303f22edc15c81d900ae01cc1838f18a00b00b40178b0f20422cba7ffc67f20090a5e05a80b3052e2e9625784a109563c4438fc62f0baa306214bcf3b03de07e402b8ba50e3e1cf43588297006242347ff8b8aa11b0a5c0188ba50e3e1cf435883191e7607bc02b908d170a3ffe0628ffea1230c3c5ed508d974a1c8c39d86c903de076402b806700e60c1c84980a3018a3f745fdc29d170d0a5e5d287230e761b240f781f903b2015c14b829921222e8c5c08073060e423214bcba50e461cec364831903de07e40ec8bcb052e01cc8498ba2852f0c645e5818b021a02d405986830d0a0a5c5fd8bf30bda401c842509380ae0c1c5c4908d818a028a824c3d106712fee0fd8f270cfe19847954ba58cfe41248468ba505322fcc7718bfb08762fc25d2c0b500ce19fc5d48ee308ee0f9c5d2509186322f2c14c8b9ca11b015c0fc90491eca0c64846908f9f6e3ff27b2c0b5016602b433f8c011dc611dc5ff802707ba3d9414a508d80e6412479d81ef03b219fc1838f6b17223b8c5cb843b171d412618c8f3b031604340f781f903b201d482485ed179a2e141878bcb053241ee7b58b9ca093015c824907b0b823e6484285d5174e0a645f85085975e0a645fe507b816a02cc05682950c5e09145d7504980ea0c6479d81ef03f2076405a80b320f618bc03a831900ae17047cc85d517fe2e3c8248bcea0f7302c5cc8bdb20930c1c7b54f3b813a062c0868f2716920c645a58b5316ae17b479d8b6096a702d433f8ee308ee2d541f3842f16a53cee05a80b30c5e17545aa843b16bd02760f781fb03f23c9c0ec80b300ae027479d8b4516a22d74062830b20e6412483d80a30d921cec37f8fa381661a0479182871f462d2a824cf2703f2) (ReplayFast.packedGroup 6 0x76405a80b3015a015c34082d120ca009c11a8b0900de1c642e085cd084e2dca5d2c3c503e207f45d2869117152e9625783d303b2015c03880a316be1b1439e86bb078a07f4348807101661a045e682cd20ca0b4c5d28b1696bf0f4c1e2867f03fa12bc0ec805700e2028c363873f0e4e2d7c77186911f113ca62e68bbe9db710d45ff4b5f80e212bc33f86810d22300429e85ed147e11945a9c39d0c1b1a2c306471387060df61be865c8c2f17b451f43d3878a07c484d43c58516088c04e81d90166015c5a18b4916ba01c41e990730c2e2d2c3898b61061a0f1438c80c7017a41e45a64713844602745a1828b16ba02d434080b30c2e2d2c5a482cd20e60f4c03881d900ae18bc31585c10e261c6417f834316991c6679482888c2f088c1458b5d20e62d241e9809d168601c40ec80b50166015c182861716c218bc2e082890e061cd436680a30e2703245ac461784462d24182828b16ba41cc04e8b4300e2076405980570cfe1a045a98b570a7a17b451f868b0d220e745a88f47168a031405186c70e7e1c9c232860d87c20f8c32e428b844607fc5a483d3013a2d0c038820116a20c2c0fa8b45018a076405a80b300ae19fc32f828b06ae41a43068b610c5e170414485dd16b21c0c771873516ae1b3424e80a28c1b0f4c04e8b4300e20c2c06281d900ae183438187350d9a028c22d84a3095a3f845ab460d86160a241e2c5c516bd0a2e11181ff16920f4c04e8b4300e208045a8830b03ea2d1406281d9016a02cc02b867f05160a242e0860d0c5e2d345b085cd16aa3b8c5ab84a901461b14363873d0e7e1aec38383c516960e6c2f682c28c1b0f4c04e8b4300e22d140628b5103b2015c54390af16c2185c85943d381661a0411a823b05a22d2a145c057044607fc1008b51013a2d0c5a481f5168a031414580710616076405a80b30e061bec39a873d0d9a1c3c1e9906f06722a1c318860d0c562d821e9c1ff044607d45a280c5013a2d0c0388b4904022d4418581d900ae1c0c39a86cd01461bfc39d87090d8602d4059867f0cbe0f145a5823b07360b0c30c8b610c5e17745ac8ee3093a2d5a1e2c09d03fe2d0c03881f5168a03140598681059a41941698ba5160d0a2e038830b03b202d4059867f0d023e8c38186ff0e6a1cec366871901460f141cd8b4b05a2009c23b8b57093a2d62111c28b0e260f4c83b822307023e1c18583b5026a0274841820321563b6a7e1c67f095212b48404edb8d022fa47ff8fc3138d088e145871307a641dc1c08f870616015c0638edb0446420c83e8c3aa107420c7c3507d80e20c2c33f868120fa2f5c1cd89cd2146275283ec1d9016a02cc33f868105a20b3401382d308ee3c7c2548c268447015c1858381018e3b6c7c38071013a0764059907d04461a443408f3520ce42c616982cc9db702d4059862f0c5617043188edb05193e1e04e8f86a157088c7ff818f0ab222f411089de844719fc3408223139941de04e8f2516de0a2c3899039026a02cc854907707a6015c85590b1181642d483780c7215d42d605a80b30c5618bc33f865f0d0217747718c010a7a288453b8343059a24ec15d8bcca16302745b78071207204d40ec80b300ae19fc18684af216641bc85682890e061cd43668725014642c405e8c01162e14f48328a770bda2f32859c30d00ae031c05186c50d921cf439d870f0dfe0ce414486310c1217047ed50af85fe02d4059862f0c56170431882891db73b6c19c455f85a22e121e9c28b013a02cc2af90a907a62dbc7a38b62a15307d41008b8a87a702cc09a828b0abe41dc38980b50d023c9485583d305fe0c1418690a920dd0f4e81c8057215e0a2438187350e4a42c460084a707a542c605a867f1dc611dc5ff83dd09561082857c0b5016617043178c0b215b171460443d380e2076402b86cd0146031c1e950aba07203940ec80572156428414350ab816a02cc34082ff060a0c345ef90a9979a302c16683430c55428638187350dbe050283bcc071e8e2e522afc713051602742af907721064282851c1d9016a02cc33f90a3051a1c0c39a86cd0146116c30c8c2718763b8c80950a3816a02cc2e086150c5e30ea850cc39089a30ba7e1c071061602cc02b86810736063c5eb82d1059a419411a82d316420a1c05e802d00fe3f0c381508387020c2c841509d84760e6c846c2d30579420e0fa907d81ca076402b81410dba1ce43809086a0ef2dec0fa8b628abf0e04185809d0abe3e1e5be844d16ed157e1da8135013a155c10190830776088e072807103b21a042af85590d4e273c1118069107d1c4e1458135013a02cc33f866116ce2e0c7a381f5176e2f0c7c3871320d30efc8414f8785162e0c0fa8bc301663d1c5db809d16ce02d433f86811f0e2ec4168802708ee2ef429e8fff8cfe1a044ee83c314413e1e1458b8303ea2f0c05981351e8e2edc04e8b670cfe1a04330839b0e262882795c691176d1c4e29e8f2b17790a2e792828a8783015c7c3428ba0d207641e0828b02a603141858f3885170f0404e828b02a603140ec80b300ae2d9c5db80e520aa3ffc82386db161e06cc0da873b165e1c64789871317620c1c7a1c39b07890f0604e828b02a603140ec80b300ae41dc5b38bb700e203941bf8fff161e0f040d981b5165e3c4c169871317620c1c1cd907d05da2e6c11c82bd1e86))) (q (q (ReplayFast.packedGroup 6 0x1c1c85a8195001a0b0c85b8c1d18763b8c1de50b7878a42da84ac0b5016619fc85d9089183a425481750bba12630742508c18a17306cc1118319078a42bc0fe90b3060e0e6c04e8f7303b2015c33f80a30d8e1cfc38390b52172307461d8b951dc606d40db8c27167e2c842f68f1305a60b0285cd0b3216f14f43488f0f8cfe3c3a85ac3c5044602d40598c1fa126307c2268c18a16719fc5ff8c071dc614f460050af9ffa14f45eb50ab8bda3002851cbcd0612302a83cd08520f1426605a80a70cfe1a1404780950036012c23b8490a07f07c40fa903ea12f012c0474fb786323eda848c14f027142365a58b07168e3c4c845c2392119421602b81530271420e1118319013a4206086901716fd11962f6846487730274111831916d2076402b83b8a0ab088c18c8b85013a2da40ec8057162206dc3488bd7077307fc5a5815320aa0ee41db8216a0fb0c1c848503f883e40ae33085189e6b12b424f8c329e57054c1dc4b8d887630c21e2c43b086a30c2121c3c504863c945ef4243878a02d405986830d0a090c7c8900717d9090e1118319078a2f24183809d16d60e6c7b981d9016a02cc02b867f0d02028c363873f0e0e2e345f08ee317c6424c5f685ed147e0906161868d0a7e090c120865c9e230c1c1cd800f0022066c22e82c2971b0f1421d8bea878b02d405986830d0a401c1e2809d04460c647b981d900ae3c941318f351e56088c18c8f2504c60f1404e86811e220e148158b63170a0e6c5c68a28870b12a41c2502b83ea0f141118f250632098c7958f11013a3dcc0ec805701461b1439e870f0d222f5c5fc829920562eb2788c09d04460c647b981d900ae2e645ed81f518763c4405186c50e7a1c3c842902b85aa0cca795c22306323c9413183c5013a3dcc0ec80b500ae19fc815903f16fe2e6483381f103ea2d8461d80e51e22028c363873f0dc63cac0cd503f80ae027411183c51e4a0c64131902b06ae41f45c6c5ed016a19fc348903f03ea2e447718477171e0f9c2178b8ca07f02d433f9096870b19fc7e184af207d0dfe1c2837f0cb941f65c2904783ea1a445eb503f895a07d47c3502f9dc6309a815c3191ee6076479ad0a917162dbc6058bcd180e07c48388b5101460394363873f0dc61c9c79a85ed0a7a11941f0819b07c63d96345839d0cb93cd60ec907101461b2439d87231ec90f1605a80b3078a18ac792902b1e6a0f4481f4f35878a088c05a80b30c563c94815902f0632098c04e8f7303b2015c79a809d04460c647b981d900ae184c78f502f816a02cc315903f065e2a1c05a80b30c56088c18c860b17b60b54842502b844602d405983c50c563c9418c809d0cfe1a04815902f14f228ac54582bb17b62da45e686910326063c1e18bd703fe2d2c0a99046a05f0c641e8902f179940ae1118319016a02cc1e2862b1e4a098c04e81d900ae40ac7b98681066e28ac545861920ce302a815c3d1181641f425184a9095a40aa83ec09d04460c647b981d900ae3c727d6cfad184212946155079980e07fc5a8507785aa2f3281ec6c501452d7e1e8839b12590f16341828b8d0a193a131d0a506022f32111c223178a11345df422396be02d405982630c5e17041e281f10516027402b822316f62e5403880c5207a41ce05a80b30c5e19fc32f85dd185e3b8c24e8c26a07b076405186c90e761bfc05986810e323e84845422396be02d405982630c5e17041e281f1013a076402b867f0d02088c5b180c5203e40e41688027046a11dc38c807516e940e67b98b6904761c62111cb5f016a02cc131862f0b820f140f881d900ae19fc03882230abe426438c84a7095642022afc0b30d0208d411d855e844701c41118b5f016a02cc131862f0b82076402b867f0cbe1a0406285dd083e3b8c81c8235001a08ec1688ffd094e14f405186c70d921cfc39d86e30dfe066c1e1828ca0731c642508f8b894e308a78dc0a307a23c6c19c4baf873628ea111cb5f016a02cc131862f0b820f140f881fd0516088c0ec80570e0a2e2c81c8c0700e20314838871896bf02d405982630c560f140fe868116be0c2c17f8305179a0f4c5ef4b5f816a02cc131862b078a07f43408bb7060e0c045d88bb307a70d0c1664263878a07f4131830d87a60c341878bb687a72f1c1858c0a84c70f4c1e281f103fa0a2c04e81d90166015c3408b5f178e2dfc5cc8c0b18763c4403880a30d8a1cf437b8f8b17b60b441668235048e0b4c5d780310e32098c2f28c3c9f1702745bf807103b2015c78880a30d8e1cfc38386e3016a029c33f839b04760af41698f1503323cae29e8c2b1dc611dc61083e7174b10bc60a4b5f87a60f140fe828b013a19fc5af8bc3180e2dec5d28bd707363cac25484ad1f0f3e2c6134f2b974a2f5c11d809d16f601c40ec80b500ae19fc05186c70e7e1c1c16185ed212d2e9604e8b7b00e2076405a80b3015a015c33f868105a2009c11a8477184e12a438c85c10b9a109c60e4b5f87a60f140fe8ba516be3e1c795903d03fa1a4481c503d895e076402b807101461b1439e870f03fa1c6434880b30d022f345ef82cd05a6184419a4f87878a07f404e869116dd2d7e1e281fd03e22e94257809d03b201cc5af8b6716de2d8c5b5823b07a242ca5d2c4af07a6027405a867f174a04345b38f87202e3b8c23b8b731f470f9c81e4f87813a) (ReplayFast.packedGroup 6 0x1a04805460d858214f433084b9096a183428c42c180d219fc34282c1096a0ef62398477004240fa160c2c1060e3ea429e81e700e2015c82c8c230192128405186c90e761bfc1de862f0b8210d460b9093177a0e0411d828ea0f72c6c17a8b5f85ae2d7a7d4c06100d219fc34282c1060e3ea425a847308ee40fe05c83e7207e12627d4c53d03ce01c402b8c230192128405186c90e761bfc7d4862f0b8210d460b90931f422ef27d4c53d077b308c25c8435182d0b0629e81e700e20b041e2822384463ff2160c68117a20c64168809d046a0ef20c9c19103260b0483d83231f52301a83dc0690d023ea482ac3cf180d402e1e78c0085830b048058323208f300c21a90b2a0171a14805867f096a11cc23b83e70932008403480b9207f03547c1500b858214f40348681203630027d4c0710d020e6c5eb8319063a0f141688bc3184e08d4123830b175a00c461780570192127438c80a30b821b1c317873f09721a8c8058c1c8c1b30041918fa8858314f40c880710d020e6c16090af06320c741688235077a0f16340831d05a2009c33f84b508ed0ef602b8c1718462ef425c80c909420c2c1dcc62f073b170438c42c18736088a121c31d17a5088e29e867f0d02027425a8477004e10d45e980a1863a0b4204ec435184501a604e80a101922ddc05080c9044602d4059867f0d02090c0f981f505823f841ce871f077201a46038c2718760e6c30b406987720e7405080c905823f8412181f30cfe1a041de8a3f00d21a44855406983b2027411183191ee60e7412181f103e60ee405980b501420324160871f052e1b9439d86db16c2039402b806902710ef612181f3014203241dc839b18050ee605980b50446028406482c10e3e0c645ed824303e6411c5e6439d858202840648fe11846090c29e80a1019207d461742c1a07e090e84d80a18446027405a80b30cfe0f140508b731dc6424c84140a1878a027411183191ee6076405a80b300ae028412181f103e607d47ba909501461b1c39f86e30e0e1c9c16090930cfe0b0477190b9052e42f4072819b07360e746038c010c1a119214bcb61052e302a160cb55179e2ffc14bc0e50736066a121c0a1078a027411183191ee6076405a80b300ae19fc34083bd040207fc7ba90b504860a5c77183b920aa1b8c39f86c701463cac814839b147e0b0430c8b98a0ab065c0cc80e507362d421dcc0b3016a088c1e282011eea027418c8f7303b2015c84583b90145090e85a83bd040202841e2867f0d0206cc82a824320f63b8c814839b147e1864854507b98423eb482ec4a31fc1090e0d99055216a02cc05a8223078a0ef41008f7503fe0284121809d06323dcc0ec80a700ae19fc05186c70e7e1b8c3838727217641ec77190bd01ca066c1cd905ca17b2d445ab8f1108c941ee5ff839b20f5415685a80b3016a088c1e283bd04023dd40ff8319211641521dec223077a02cc05a83c51e4a3dd21ded0b50446090c1e290950142027418c8f7303b2015c0518f250d8e1cfc39387070dc63dcc0ec867f077a06640cb800f21720e6c5ff8c0b1dc6119460043bd83b2029c33f81b3217242ec1de8bff17163b8c0da81b718022cdc58b85ed008e118c23c8090877b19fc340839b20f628fc7718691077942ee5cc8c0b1e2a0e6c169819b001a0af285ccbcd0d9f2f5c3488bda870b1b3c05140a1878a090c04e822306323dcc0ec80b50166015c33f80a103e607d48598f75215e425405186c70e7e1c1c85a83851dc63c4c83c90b78d22309a83cc39b048317b4120505996ba14f45ab4f13987614f47874385853a2fc2050c3c50446076405a80b30cfe42dc10081ff01423dd47899059052e3b8c849902907363cac16083849e572d842548b568583015c795429783fe08041e2809d04460c647b981d900ae2e3c5aa82c101ca054c14b505986322f3c849908a9eeb3dd4183830917fe424c6054f7586322f345e7909320f93c4e05090b703fe08041e2809d04460c647b981d9016a02cc02b867f01461b1c39f86e30e0e0b04771909307723c4c0ca800d01ca0b0c7ba8b609e2742dc05083b90d921cec36d82010aae07640c9839b20f22e2a1dcc6c90e761b6c362873d0dda08041118319179a0ee45c242c196aa2f3c5ff80e520b1028685b81ff058242d40508385870a2e62050c22306320f1484580a1031a063c0d98243013a3dcc0ec81b5036e42a425184a91fc22d5c59d8b1b05da3c4c5d482d304720af4384873b0db64212854cf0f21471274619508d8e761a92845cffd09522f6a160d0b703fe0804111831921720b04230d07d21450b0685b820103fe42e40c781b3078a090c04e822306323dcc0ec80a700ae19fc05186c70d921cfc39d86e30e0e1c9c36d905520f63b8c8458b9921522e4478885ed08c20b0423c807d05a60254585508b831a063c0d981ff0486027411183191ee607640da81b7210a2c9c58382ed211941ee0d98b8f036a06dc59c8b1905da3c4c8458ba6a0ab027411183191ee6076402b80a30d921cec36d86c50e7a1bb41218bcd170a2d2c5ed905505da41ea85cc1b3078a090c04e822306323dcc0ec80b50166424c5c78b55179e2ffc0db830716320bb47b58ba6a16f027485b8f25040542de11183c5212a0c64857809d1ee6076402b867f03fa42cc1cd8307014642e4363873f0dc6)) (q (ReplayFast.packedGroup 6 0x402a37bcba5031a0c1c03881e500ae028c364873b0dfe1bdc5de8fa10b8e30a237bc18d060e01c40f2805701461b2439d87230d8e1cfc38386e30d8a1cf438782b7076a064c034867f1e2210d415c86f70ad60c9421084390b8218943188be5185a16048248b92974b2e94189809d17cf0634183807103ca015c05186c90e761c8c363873f0e0e1b8c0c98f11086a1bda5d2c41f0326197c5d28c2b09762ee618b9010974b0634183807103ca015c05186c90e761c8c363873f0e0e1b8c0c98f11086a1bdc18b8c328def015c15c84210b8218bc61942b9897630ca0c6c1e5032601c40c6845105721bdc1e28f3520ba3c3a37bc4511ffa19e624f8bd2857319fc259847707ce0f7401080271dc60ed402b868105720c641e282d1061a0c4405186c90e761c8c5d286790dee2eea33cc057084210bc2e68bb885731144847418da186063425184a918450636861830f03ca064c038805701461b2439d86db031a0c647db823f979e143c5a580e50a0e04e40ab8bd4831b430c187807103ca015c05186c90e761b6c0c990c7031a0ae42e4823f182e143c85c8b56847f064c0f2830f00e2015c05186c90e761b6c2e4853f047d172602b8bbb0a1e2d2407285070272055c5e0423f861e015c05186c90e761b6c362873d0e1e0ed434085c9015e1bdc2878507174e19e416782d306660cd41ab86090e3208f411f46798d921cec37f8057004e08d414485c10cf12e9e02b906f17ce2d340ab813e8def1b2439d86ff0d8a1cf438786b1061e01a402b868117c21bdc16982cf004608d41238287174e0e041e08b551827052c0a446f7861e0cd431b8c188b9301a433f86830d0a1a0416682d105a6007c11a824705f2172425b856b0172141c069858c8b931b2439d86ff0d8a1cf437b830f00ae2e9c018826105120a1c1a68c1285730c3c03881e500ae028c364873b0dfe1c8c20f82b9177a3f44144801108410ae603882b908ab0f7c02b80a30d921cec39185c8831b01c402b80a3032601a4340831105ca3ea416682d105a6007c11a818d161a115460b4b0d8cfe1a0c25b90c10ad51156363873f0d461b1439e86bb00e2015c5d38b19006211520c6c07100ae028c363873f0d461b1439e86bb161a00c48698bbd161e0f7c0c650d380ae1c4a586c6c70e7e1a8c362873d0d7601c402b8ba9161a0f7c016818d831a01fa863c30f00e2079402b80a30d921cec3918bd11762434c5e7850f218d434e02b8f9ca187064c1218c2b21462f6c18c8bc7076a0c340f280712016308428790b916c13ee6364873b0dfe1b1439e86b117b60c645e383b5061a01a402b86811e760c4411b83c105a20a1c0a5801f00460e040a48b60848712ec12183190642424c7dc424380d212ec0f290c32086090c866850f0a0e43145d88bd5169643460ab90cf87023ce2866d0cb182e127460c50cb894a127c611504386020c2c5d9424380d2430c25d81e500e2015c05186c90e761c8c37f824321922f3c7d2831d2085432625d81e500e2143c8628bb1218f42e45a550c58d061a1418e90069f4b015c3408bbb179e0c747d242438976015c04e83df0842170421a82430c5d430e33f84bb0ad6197c34183170c5e177403290c18a0e163485fc0db017142e607283810d4d42d611d87138b9a1c620c9c713032619fc7718c1d086a30ba0c9c7130326032461750ab8b86294283ccbc31876197c3408c1d20cb1784823c5cd14a13ea6188906483271c4c61381931e4a301a7a9c0691ea5064e0c98713187612a4038805703ca0c3c05186c70e7e1c1c7d4831920f22f5a7d4c1930e2630ec254807103ca015c18780a30d8e1cfc3838bc31f522f5c2f6839b04760b0a7d4c7131786064c61d84a900e2079402b830f014614fc7d48be906fb0df431a8c38a07f17ac32e45cb8e761c8c7ce45c98b9a10821bec30f01461b2439d86ff0d023c7416982cf046a1c6414385cb0b920df27d4c6c70e7e1a8c362873d0d761c4c03880570d020c4483282cd05a22c841698235005a11567d4807f08aa06360c680128e27064c389903f1e4a411a854cf251805426e31c8c3ca12b1a44619508b818a031c0648c0317ca3d545c943cb87962ffa81fc691207d420e1f3905581aa126281fc67f1dc63084805c43518653fbe2e38c3c98173c946054ba5974a30827d4c02d01050e0e2e28c28847f028c364873b0dfe1c64146823f07061972389c1930a7a1c4c7928c009827172c2e4865c8e2714f4111c6911855064e33f822303263b8c25a8c12877b3fbc38441938446309c29f819300e2015c61780c9093a0ef417d832106460c745e18c0717ae08ec0f280a30d8e1b2439f873b0e0e1bfc1618f230bde1c4a1dec223185e01a434083bd1f522f5c80581e520a9402e1118c2700d21a0482a862f0b821274064807100ae0c1c05186c90e761bfc21a8c1d21263e845e14fa98c5601a434186850d020b34168801f01720d1432743bd84460ef4617453b80d23cca1dec223097210d460e42c1818e02f4589422385820c8c82382c106420bec05b853b0a7a079c0c980710cfe088c1de8c0f9dc611dc1f38c0f086a11046064c0f983218362178c0e877b015c6118bbd0192128411d80a30e321b1c364873f0e761c1c37f82c3050e1654389422385820c7429e8222858301a433f86850c1a0ef4160853d00d2) (ReplayFast.packedGroup 6 0xee6008818d00d219fc1dc849b08ca3cd460a8c191dc6143c7958c331fd60e0430c8a08982b12b461944658cfe11948448c3b095a12a4817906488cb126c33f8bb91dc63e2c61743b983ca0044038806900ae0ee42328f35061a028c364873b0e461b6c6198f290b920ee4008846503ca01c402b80691e6a0c3405186c90e761c8c6198f290aae3edc7e34465831a19fc32f8681096e12ec15c90d5177e17842e68a3d077629d21dcc1e500e200442328c1500d22ee418b862b00ca0d145df8bd3061608ec1dc44658022119460ad095185d30361cd8a3f01d7066c2f7868f01d303ac074865c88cb0794008807100ae12d425c8c23177e30641ef830b01461b2439d872308420e762e38c30802300441ce849b093e128c24e90df1e1d0e761ce801100e2015c23290df061a10d48714465896e3b6a1f1c73f0e4d0e760088069073a126c24f84a3093a3cd4787439d83ca00440c6807100d2015c33f868307c615ac79a830d01461b1c364873f0e761b8c38387270db610d4232908f0b920194771850f0a0e3edc85e858d073a431a591c3110171119621a8bbb1f6e2d54284844b18350f8e00884b709760c341f1843517750f8e03881e500ae028c363873f0e4e1c1c362873d0d7612cc25b80b7031a1a0421a8be7182e3034231845f0bda001c7b04011886a0f84008844d18110f8633f84a1093a3e1a008c3e1086a0f8c1869065002230521cec311217d004633f8ee300e2079402b80a30d8e1cfc393818d08960044591846503ca01c40c686c70e7e1b8c14b850b186d0046032807103ca015c1ee8011073a109a232c465216d2c8e363873f0e4e0634038900f1f710f8e33f8bb9062e18bc0328ee30b820f8c61a81e5031a01c403480570616028c363873f0e4e1134614845f08fa2c8c06a80b887c70f8c61ac44d17890d1634082cd068a02e21f1c01103ca01c402b830b0e310f8621a818d00e2015c33f80b7093630d46038bff03ce3b8c25c8c01061a302c05186c50d8e1cf439f86bb0dc61c9c84e8007001e0f841f1819b21523d945e650a98d023ea41668b1705a611f4041509d88ca117c5e6847d1f522c5a807c691184e2f5c22f8fa908fa2c8261ac43500ae0634807849b00e2079418680a308f6419460a844b09363edc3488b5d0a1630d223dc6c70e7e1c1c37181e500e23c3c7dc8f1108f530565e18691178d11ee363873f0e4e1b8c0f2849b015606340388f0f1f72117c1cd847908f611f40cc8c15164a06cc845c04b0121419660e86911841403e0f2849b016e01c434084b50972305c5dd830b01461b14363873d0e7e1aec37187070e4e303422f80071e223d865e78fa9059a2c641698082981b0c2c055807108f211ec23e8c0d16323ea40258bcf213a024a5d7cbb11f522c3a29dc6830b16063433f868118762e647dc8573175d0f2e2e38c0883272c5c7d48bcc831b063484580690d020f2c7b0819287973c941e5860720ca063433f8bff21ca3b8c81443cb831a064c60583230a75064e0c68c0320ca42a40c6900f0796302c25190e71e4a2f7c1818192a1cf01a4807868106260f3c0c690a920ca403c1e58c0b09463dd40c943cb80d21a0419090930795403e0c6900f1816128c79290e5861a064e8328193031a01c402b90e397fe143c2838b51180a03940f181571e89403e0c990a921be403c870c6830d0a0c8c803500fa0ca064c0c6900ea1bf01a479acbb9062e3cd2616c6830d0a30b2809c41f2025437634081db079e2e2a7aacf5518053ca679483dd07be027486bc67f08ed3ca625680571e521082854c069016e1a040c68193096e0f2c832c18d086a42a252acfb30c2229527d9c6811f66294a51ac6371e3928ce342807708fa12543408a350c2a28ca0c6c19300d2063405d80c7017a03245f290cb0736419486a90d31fc2435a86dc38121b317b44ea50d7a1aa155c3408c1918463f1c5df8065070241744ea85ed1865435625b8c18a1a7018c18980b8a0ab308c61985ed20a9432e58e8fa917a5430e5ed8fa916492ee632f8bb8a0cb06340648b8c84831c1c1205055883e197c3409065177d30463418685094630b4787460d8cfe12cc23b83e70c19303e21c842f1821063633f8193031a12cc60746f78cfe11dc1f3802108e61a141899055017106360c681e503261bdc24d90cb2186305c287850716ae30940ab90d3212630ac2518c22a1270c8484950d396ae0c1c8678bbca187063437b839b08b61a04860c357145142e61e88a28a0bb197c18b862f161a177237bc18d060e07940c9807100ae028c36386c90e7e1cec38386db0dee41741208c170a1e2d5c07285070272055c612505d8dee0634183807103ca015c05186c90e761b6c0c98be7211e40542e4905d1f6e305c2878b56a02b0c8460f9014a11f015c610900b0a0e039409c8157186d307e1898c1ea0bb19fc0c9806917ce15ac2b6818d060e01c40f2805701461b2439d86db0d8e1cfc38386c50e7a1cac1cd85570b9208ec16184571f6e402c80886250c623b3c7e3cfc716b1404602b839ca01730842878b609f6f079403890b89e6b019458643b980ae0ee25f3c4b70976308237bc18d060e01c40f2805701461b1c39f87070dee0274120c39b060e01c41204ba58d1a197237bc1930d061a145d286f717ce30ac25d8c2d8642401a5f3cbe70642)))) (q (q (q (ReplayFast.packedGroup 6 0x300c14b823f001e00440c6839b0d0219fc51f86830d0a192c38f8c32852f0a5c18c800f17a508fe0078c3100e2015c11f8011052e0c6413180a30d8e1cfc38386e30672300c0078011031a01c41cd819b0332003407081b3057a0b4c16b82d5167a2c745d58c2d009a02ac047433986322f4a14bc00f186208fc038805712b20c3405186c50d8e1b2439e873f0e761ac438786e30dfe307c2e48c03031a003c186867f0d020e6c51f8fe1052e3fb45e34297801e30c4038818d0736066c00180dd0d0219fc3d1806900ae3e8403583390296052414b45c9801e300c60f800f186201c402b8959061a028c364873b0db63c445e385c918693c460078c3100e2015c4ac830d047e00440c68f10867319fc34086150c220ce451f4f118d061a145e9864b18663c442e0861108f53c4605186c50e7a1c3c3408719046a41a416782d30665307e00789590022063460f4f0f859e0b4c78e4c358d222f0a60fc65f083e178433f86830d0a2efc3258c330b9a307c5654a4180ae028c364873b0dfe1b1439e870f1e4640441df903092b3003c618807100ae00444ac90a501461b1439e870f14822d4c11f818d177e300c11d90111e521892618c1e5180529064ac8011214a003c0388057177e300c11d81e5073a1c624acc23f001e1a045df8bd318060c2c18e82cd03ca0b4c788423f80222f94007c0110d061a14007849b093e128c24e8f0f1822438432784a3093e127478783e10936063433f86810c560c747fe823f1dc6143c6008bbd16ae1f661cd86d38702273211fc49d093e128c787849b0c4a197c2ee40e98cfe3e3a007cf2500221a0c342800f0c9610d40c6807100ae19fc34080e90da60c64230895903ca028c364873b0db61f6431b86911482185c1cd823e8fb3003c369831908c201c402b818d086a004434186850c9603a44ac81e501461b1c39f87270e0e1b8c0c5867f0d0230c2369c0e900221a0c342800f0c9610d40c687d90da607940f18c3508c91b4e007830d01d2004434186850c9610d40c6807100ae1a047998c0b176e256431b8c1b0b823c7438c82d30da53cce007830d00e2015c05186c50e7a1c3c07480110d061a14325818d0cfe1a04799863714820ce61dd83389e67003c186818d086a004434186850c9603a43ec8bc7089630dc2858fb716c1256633f8c0b17fe2f3431b8ee312b13c460388057031a41a478f4c319e1e2f6c8338f111482131c22f47d98cbe30842f08c1a81d300443418685001e192c21a818d00e2015c5ef8be117da1f640f2830f0632028c5d986c90e761b6c0748ba78d222fa2074c50f0a0e2e9a007c0690d02406c21a8011031a01c402b867f0d0230c40078319185a098c25d84b50972119460b8c1d17fe03a45e7400f886a003c0f281e308ca2ffc61ac50f16a1003e21a8c31186a00440c6807100ae19fc0078bff176e3b8c86282ff18022f34051823b0d8e404439f862f0c4a1b8c39380a90c623c7416982d705aa2c5c5d180490126023c23c81b308c60aec0cc400f80221a0c342864f00e2015c21a8c310602028c363873f0e4e1b8c61a818d0cfe1a043128f330736066c520800f001a131c808845f1fd13cce21a8c31186a18ac18e8f2b889a2f6261ac18d00e2015c05b84bb097211945dd8bff0616028c36286c90e7a1cec38786ff186a17043138f298c6241a419c4c359776015c7d08fa49863004403886830d0a2f7c5f081e5097243148498bc91766410c11d90110c9e189260fc60b1591306e31b847a92b330042f68acc8fb319fc340905b17da28fc38fc60b148111ee33f8acd0c2a2b2a008c0690022018c18c831308f6126c3ec89590e3e306c60584a90ded306e844818d00d2185c5868c1892b31f6424d84a50def1bdc61147d98936127c251849d1e1e424c37b8c1688f70044189806908f61f640f28f5521b91f66008831300d21a041e787d908f600441898319031a01c402b8c150e3e3dd405186c90e761b6c601909512b1305686a8b53171a300c3488616971b30cc5a9c4b918311f6623d8b8c8a7712ec61740e9873603a223dc0110626018c034847b0a76079485f90dc8a7714ec008806906263cca29dc47b00220c4c031807100d2015c21a8f7501461b2439d86db0a761f644ac8c07161a2ffa4acc3130632018c0c680690cfe1a0430b908f0dee08fc1cd8a3f0bda2c3460b423f80ae08fa30bc67f0d0230745eb8c3b1dc60e6c30b8c268fb3424c80a8c1c8a7701c402b847b00220c4c21a8f7501461b1c39f87270632063433f86810fb214ec5e68c0b17fe3b8c4ac8c008fb311ec60f80108a7711ec008831300c601a485f85570d2214ea23dc011062601a434083cf086a11ec0f28465096e2ffa23dc43500220c643ec8461031a01c402b867f0d02028c363873f0e4e11ec5e68bff18163b8c25b8c01180e25662f6909d16a628fa23dc01106321f64230807100ae028c21a818d0cfe1a0c342868108f61a444ac839b147e182c3228a4092b32f5c25b8bce8fb3004418c818d00e2015c33f8681097612d425c8465086a2ffc5e78c1d182e0e6c18380e9947e028c2f7868f0d8e1cfc37180e9033511960f281e7180d004603486811ea200421dccf770145004600883b918050cf66058bb70cfe197c340841f0b9a17843ec8ac9147a02e4305831115962f3419e82bb12b1) (ReplayFast.packedGroup 6 0x2dd45b98b67018e1c94287850716862de40f490d08e4b003c8628b69047601d45b580c7031a2dec80f8a408a7314e432e4341827a00c4616813d083e0e7479383dd00620b0433f868100d206c4077904320260c741a086f7977a2d5c59d86798702053c79c43dd801e01a433f866103d2077c0c68b450ad6160428a42c180d203140638f9305810d061ef84a500ea410c33f868100d206c407780dd1e4e015c05186c50d8e1b2439e873f0e761ac435186db0dfe0d041ee8b4921222cba1eec67f0d0201a40d880ef01ba3c9c02b823b002600bc59383811e450d0633f868100d206c40778f2716622d2c1a08bb0873b003c21d8b7c84c742941318bc8870730d45df8b59167a0d060a78fd2827b12ec09e8f270cc240ea09ec00f09722ddc21a8b728063003c086867f073a00c4605813d0bda30047718f88827b00c43698311179900c61ce80690cfe1a14018813d06320c4c33c85c908e611dc84190d2827b00c400780690cfe1a041ee813d1dc611dc5b98025036104f61ee839d061a00c4007810d00d2015c33f868106823c9c0d8867901ba03bc18884ad0dee17b45de8b57167608ec1c0814f027a1b7439c870107060a3a37bcf2717a22d2c0f48420895b015c5b08bdb178e07a41c08f311ea5108633f868100d206c407780dd1e4e003c086805700ea12a42f68bb116622d2c0a78381026e1b7439c86cb0146031405e8b851ebe2c421a0c00f00d21a045b985c900ca0c44166834101710f761ce830d0062003c03480570cfe1a0437b845108ee009c01283dd1e122dfc5b38fc9095a108439287350e06412c00780571f422da237bc0310cfe01a437b856b083e0e74186800f021a19845a98f270cf214541888581186a2c1421a809d0bda2f4a582c069160a3c9c007810d00ae2d845ed8bc717320e048364b53883e3eb4007805716fe2d9c5ba85c90b9a0f7c172842116ca1c9411b87350e060a2237bc41f0cc210d476d86f68cf319fc3408b528b93003c8404031801e043433f80310cf20c645f38b8d17a617b42e44be7816e02c41ce86f70cfe1a0403481b100460a5432f841f0bad1bde0078b768cf3003c0188717031a02dc1ce80690cfe1a0418686f716ee3c9c0d8802301ba03bc1688fdf186a19e238bc0b7001e0434034867f0d020ae42598b77184606c42f6802305a22f4a37bc41f0062003c3308f1080630e7421a86f700620c64007810d0d9e1c5c2f689598d22256238bc44d187900c600784350dee06341ce830d00611bde05b80b1001e04340348be7161a12cc37b85ed182d00c6064849b016e01a402b867f0d0200c479381b10046037407782d10cf211447718ffd17762d5459c80730702053c38b46798936003c08680570cf201cc05186c90e761b6c7a985ed177a2d5c7958b3a9ea7015c5b08b411e562f1a33cc49b016e015c033867917622d2c03a838101463de47fc40318192126c05b800f021a015c33f868116e62dfc771901716ea0b947d482cd00ea2d9458482d3014600c423e8fbd01053cd60f48b6116ae3cce2f68b4a9e570e047fb4f2997b617345d843e18966003c5bf869116f50e7600780690cfe1a0418b83e1073a2eaa788cb771db73c9c28c4c1f86162ec21cec317001e01a433f8681073a0f865b78c031e9206c400e80ef07c212e476d439d986a0c5c00780690cfe1a0460f839d16ee2d4e7a481b1003a03bc1f0cb5301710e7661a8c1f001e01a433f8681086a0e748498b731e9206c486980ef16a50e7633f8c35183e2ee47718065086a0c5c315839d060e01cc007806900ae417405c818d07c2036c05186c50e7a1cac788844d18513c463188c35001e043422b8ecf089a30e42b98b96986b003c03480c5017a03245c98b1d1ebe2dda60fc00f0976063425c849b073a0c1c039806900ae19fc34080a30d8a1b2439e873b0d621b6c60f843516ee3c9c0d88b5901ba03bc618d0911679307e007806900ae19fc3408b731e4e06c45aa80ef16722d7601787a3829e01aa1cec317001e01a433f8681073a0c645e98b691e9206c407787a321a62d4e06a80db03ad1e8e25c84350ded1b4e00780690cfe1a045b7860d17990e7618b8069073a2ee43158065068a3cac5e9439d8f460c5c00784b5097612e436986f70cf20634185839c8f4702f406490ca873b01d424d805701461b2439d8723086a0e747cc46f7801e01a433f868116e618345e746d3801e01a433f868116ce18345d84679801e01a433f868116ea2f44306cf97036106360f481ed16ba3c9c5bd400f801e031c0648be51ea60632121cbb7181619fc32f85e117fe1734564423f9fde2f1a0c6c069031a003c06380bd019208fc33f865f0d022f946018c3321960e6c3488a3f185e17b430a8c23147a3b8c25986f70bc108fe00780c9017a031c05d818d00d219fc3408be51806432c18b839b0f4602e411f829d17e908fe25c8b530cfe197c3408bbf073a177451e400f9e4a003c33c401187a22882007c243047e126c0078011031a19fc3408c03185a0e6c5df860d18323b8c61184a70da63f1a306c23f001e12942558c230c1a30ba5d5d0691ffd090e121867892b319fc7c3471f87a23ffa33cc23f001e19fc61984ad0952172660c8ee318450ce67c88bec848708fc0088297179a19e47fe8451094e090c5eb42978936431211fcf25001e)) (q (ReplayFast.packedGroup 6 0x15cc2f68ac0899b19fc340839b0d2228ec2b98b98847f19fc340839b0d2208fc51e40eb801e19fc32f868115d62bcc57c8b03073617b451f8ec50a1e17848238af680d3018418b806901b602e403480db001e03ac1088ae481d712ec03480db001e1334075821115fd133606d800f15f208467d88ed081d712e47d3849b00d2036c1ee83411ee614f4075873f0d8e1cc4051821102de15842b682308843177431342118a7a126c0078afb099a1582075c53d097212ec24d80db0d061c9c075816f0422300c5ff83df08be11f458b803f0466161c11842118dc614f433f8681181903ae38386e30a7a003c5758af304760e6c0754069862e01841a0800f04222b945bb8b6301b2033403480b884230c5c1ee83411ee608445dc862f0a1e17042108bc3184e2e54617805b04761274256c0cd0e311086287831700c2003c21084611d891086341850f0b160c5c030800f08420e6c579846181b202e2210c31700c2003c33f8681147602e428580d915fa15bc57d421187ba0d0425d84b900d2108422a8211172a033429d4455984603345c8421187360f84341858b0cfe1a04330853d147614440bb8857042213345c94421980603345c540eb81d60b0a1f0c00f15ce033457d43dd801e2bb41548bca879703647d8833b1f690d061a08307060a2eda1a0cc1f179901a625c8fa70976126c7b9800f014601a41a0839d95ca0aa45b64341893612e47d380a30d921cec37f84bb05d62edc5ff83cb1f410bae0078bab1d8a0aa45f982c18a7a2fe2146cbc301d314f45d5409d8d6a189a034c6cb0e721ccc24d8bd116d22f4c5eb8b850a7a00ce2b98560806312ec5dc400f9e4a003c03480570cfe1a04018803316de1c1479381b10582008c01280dd01de02746008ee308ee2ffc05b849b096a12cc36982d108c2301c03981eb073a028a04ec00f00661c145b7867f0d0201a40d880ef166e053c01882c12046043403a809d176e0c645e682630bda302c07490a703d6301c09ec4bb185903a624d84a521262ffa04ec075001e00cc3828b6f0cfe1a0403481b101de2cdc0a78f49036600c416090231fa61acc39f86bd013a07745c58c031ebe2c5c23e8080813b00c4019800f0e0a2dbc33f868100d206c40778b37029e0b047e986b10e7a1b5c06e8057027100ce0188033013a03a433f8ee3001e01a43408661027a0d045b9413d8cfe3b8c03486810cc204f4175828c873b015c364873b0db610d46188b58827b003c793813c81d312d4616409d8cfe00cc771800f013a063425990d707ba0f9c7938509181e2dca04ec031208619fc0198ee308a2003c0348681013a03a45b98bbb018e3c9c0d880ef0cf10276019867f1dc601a43408661013a0d0679382eb8362009423b84b30a31027604e828d801e04f61f08fa321ad027633f8ee3001e01a425a90d7004a0f9c7848b71085e2dca019c00f021a04f401983190b923c9c79a813d00660c642e4867f0d0201a40d880ef00620b04793907d013a015c1468b5716762f44017814f00e61a84051849b1822308a146c13d00660c642e4867f0d0201a40d880ef00620b04793907d00ae01d414682eb01450a36007810d06320e0c02b86c50e7a1ac414685ed16ba2cc2146c6c50e7a1ac402b8b5d168100ce04e813d0062003c034867f0d061a14340830d00663c9c7a481b101de0a340f481df031a2d345b08b5516ae2d1425b856b1ebe141c113864b16b212545838b5b0c6e11f48278878851b00c409e809d061a00cc33f868100d206c407782c11e4e1bdc09e830d006202740198341051a0bae25490a2851b409403a867f0d0201a40d880ef01ba0b04793805701461b14364873d0e761ac436d8f53073a0a348028b490f462cba146c07500ae028c364873b0dfe1b1439e870f0d760b4c007810d066a3c7c30490690e320a3422b8005046e0e040418b4705d62c1a1cec057169a2ccc7958bb2868319fc3408069036203bc06e8f27084212b2019c00f16fe17245b58b7516e62d9c03a84a9006607a40c6850f168500ce063800f021a015c34080a30d8a1b2439e873b0d621c3c37f803316860e041dc82870c1208d47874033818e003c340803300460b3c16983350c6e2dda019c065001e015c1a083c100d62d940158033048e00a41f28b70868301a40328c12813b04f4018800f021a027418c85c91e4e0b0479a907d0b9219fc3408069036203bc06e8f27083e3eb4007810d00ae0d0403a80a30d921cec36d8383073a17b48488b40873b015c8488b3087073ccc5b0434180ae2f445ab8b3b00e6053c7a241ed97c62f242f68bec813b107c007839d1e4e02740c683dd086a1c5a04ec031027a0c341ce82c1083e3eb421a809d18662efc03a8454827b00c409e8c2d068204f4018800f0e4a3c9c1c181e903da06341ee850716b6112c7e34383806204f41a087251e4e01a4160867f0d0206c40778f83063a037482180570d722ec45a48b2f177a01cc0a781390dae1b7439e87390d621b2c1c180a28d7304f433f806900620d043928f2705821a040d8801d01de009482186b9084e19e235cc13d0cfe01a401883410e4a3c9c1608681036203bc7c1831d01ba410c02b85c114823e84039823b0e06404439a86b90dbe0e0c5ab8b05870205021c1c49d070519e65aa867916712906598867916951c96821800f16d6) (ReplayFast.packedGroup 6 0xb0417581f5072e020c15b82e51f520b3416881d305a608d40c7839d17762d245c18baf17360f7c07281b7006e02fc00986d300fd0e761c08b55168a2c1c2e680bf0e31063e0b48fcd1f9605a633f868113a6281c0c788c88107197c2f08681010605a45dd8bb1178a0e6c2f690aa872f197c2f0867f0d022f1c5b08c21070230f42e389d3140e419c0c78fa903a62322175d02b058300c405a8bb903fe0d1415482c11755064e5ab838113a60eec4f14169870213341cd8b4a81071a041cb806987364362018c031001e0e72018c0310d0201a418882d1003e1a0c3428083181605a420f8b0d079242cc6018645181218cc23d416980d20adc041819305ca2e8c01b8bb700b600c48148c0b180201c4340831105a208d45ff83df0b9a05a45a880e500261a8c39f87211f3105a65db803118162ffc2e6865f0bc2003c5798069056e064c600868106220b44011801f1f521a140a48495180605a40b7847d03aa2ca447442438d061a1432284950d72090c175868f070211ec5df863317890bae37b86151fa9090e5e383810cfe30cc8618f1308fa27aa041c0690d020c44168801f01062c34175408383ca01c4018830d00d23ea47d6845501062ef45ab8c231636030c7db40838d0a3ea424a82e506221a0416682d305a201c40f282430cbe17847d38235056e020c38b872505522ed2392c38116b22c1c1e18a328e2f3ea415b86f70e4a2ebc38b8bbe8def19fc37b8a068e4b173460c8b190e2f11f430a89f28def286422b89f0810701c45b08c3321863cec61080e5010515961cc8ba484873eb47d3824288ab00c432f85e11f5a3e9c340806906220b44011801f059a0b4c7d482e5056e1a1422a84950486036415480b9029205a40bb816f0aca07545948bfd0dee2ebc5e08bbf170615d4472847d17e51bde5f88b8917ea2fdc2e6857512011156018868100d20c441688455068b003c58180798d222bfa018c68100d20c44168800f0cc201e425d84b900620d14572403180d201e425c84bb0d020c44168800f0cc200c4579834588aa146203cc68106220b4400f83450c5500c6038807900d20c4434082cd05a60b447d482e51f4e00c4866824308aa1bdc5de8b5718462c6c185838101ca1c2e06186a68def00c47d380711f521a0418882d1046a0b3416982e50d7203940748c2f183a2eb4590808387be00dc23e80c301061b5e00986d3a11a1afa35cc685092a19fc340905916b22c1c29cc47d145e0f0c4f54243801e090c57c44558046007c330814902ee1442121c00f15d62bec5748adf061600dc23e80c301d7418c04140698cbe1a040348079210207940f1846518022edc5e68c0b16a2143c2f685e117fe090c2e6819114a101e60758b6f03d2063403c8b4281d707940f1846516a201e6287803080d33dcc007806901d6420422a83dd06821a041cd8079177a2d5c615805b047603941c089d50c2a1186850828e80f30d041cd846101b201e4340853907021ad61548b4e8d432eac347c53d20b20e045e14079873619fc3408793139a275422d83830bda11740728bc704763edc0a086dd0db61ce439d86a90e161b9400982bd032a00ac03c82d30366023c59243dd87ba2bca33cc8bb077e233229ccbc70bda4302266c68107022d545b08383208d1186007868115d62b8c86d8b0288ab03ac84080690682003c5768bcd17622d2c02d80e50702050436e87390e020a941e5cb9d046e0a1a1cbcbdb0cfe197c3408bcf0bc23ca44e98a07143208461cc853f0d1a40fa075c069001e0c5c075821115c908fe34783970a7103ae18b8069047e03ac03284b9161a0c5c23083ca87bb0aa45f743cb801e19fc3408aeb15c62bcc76287d8847f0c5c0078aed0423017c06c80eb097202e2075c66100621462034c3dd00d2420407580d904220f74034908108aa08fc287841f01d6036403083410cfe13346008b8b2166302c2f680b91f620f2c47d81b7162d1336287841f21023dcc26689590736143c06c80610cfe1a0425485ed0f5228fc29e824101722e5439f86c7014602fc1e58b20899b0e6c287841f01b2018433f868117323c4c05c8fb10796234425ec1b716490cf661d8683097908fe32f85e101d60364340823f18022edc5ff8c0b067a17342f686a0847f197c2f080d900c20e6c11f8bbd182e30ac2e68fb3067e02e211fc39b0cbe1784340823f0a1213342f68a511f963f32266cc21186e10dc61e423f873608fc2f6869120f108fe32f85e1184230ec29e823e897b162c2668c3288ab02ac03483dd0d0603ac22a84bd096e142c2c38eca897b03ac0b780ab097a1594118453b8bda295222ac3dd00d2126c1a08f730a76143c7d38679177a305c22a90b5185519e6034865f1ee60f74075853b0a1e17842ab80ab06821a0433c8bb717fe302c2e685ed04861a86528818f1f62242a33ccfa7093602ac09a867f0d020e6c3508679147e17b45cc80cd01461b1c39f86e30e0e42ec0cc46a1a0aa3f1a33cc39b0cbe17847d3849b0d0219e42f6824114a21cfc36380a3019a2e0c2e68b8e8cf3126c0558061178e2e6411d80cd01461b1c39f86e30e0e0af41698f15032a03740708b4102d2052229dc4bd083e14ec60085c98446309a29dc6830b16126c1a0853b180e2f0c61d8b95185e185c02d80cd20c2090229dc67f0a7a30542668b8b1816))) (q (q (ReplayFast.packedGroup 6 0x3c57c805f17c6181c82181e50cfe2e441e880cb08aa034401f84610aae12ec2b5856d00da052c10e86f10e761bfc7d084ad8cda1a4a160c05f0581118633f86811442003c57c805f0d06309c2ac8a230582162222acbd117c61a14340907a87a705d4036421b8436237c46c86f308b629321cbc6cb0145089e0748be8828b1a1434082f503a605141cd8227068a14f45ca8b5f16410d1633f8681144224c41e882d71615089e33f8681170e2c4c5f481b70a7a23420a2c67f17922c445c28bd7036e0f4429e88d88023003c33f868115da2bbc5738ec507360042041c0310cfe1a14041839717620e6c0a2828d097615ac1a2822705e60a9c5da434597662ec45df86850d020bd424a8b0f08fa0b5c4974145872e2ec41cd80311766020c02f867f0d061a040a28b8301a200fc1e88a210a7a0d145e143978062020c82181e500e219fc342805b072e0f4c25d856b0b02118422a839b0476089c16982f3095a0af4153870d0e6a1b345fa84bd893a3f9a113c03f01ae017c7da822700d912b634282f3054e2f7222ad04317922f4c5ea80cf08a9118625d867f0ad616042ab90430d0a1a0417a849508c20e6c2568be5163a0b5c49a893108ae24ba256c49d095a2c4c58f80cf1f6e2c1c2188fc4895b12741cd80d700be1a04061847d1f6e24bc16b82d9169a2e7c0b7804300d911868218bc916222f4c5ea80c108ab12748648431179d0f4e02d904303ca0f4c22a839b047603a4617849d01ae01c45f480cf01461b1c39f86e30e0e0af41698fb51ee206cc59f80e1032911560748bd687a719fc342868105ea12541e9839b08c211545f28c2f05ae14f4498446181d22c8222ac67f0d0211f44978a2f05ae14f45f443d38cfe1a045888bd717a614f429c43978062020c02f90430cfe1a0c0a280d1007e06641a2c4bb0ad61634160c52d00d90666068805b03ca01c4121839b04760bac363873f0dc61c1c15e82d31f6a0b040d98199032a039482c42eb85ca2f945c98c2f019641d2172c49d0146033c0668b86858303447e042438d06162c33f8bc9170a2f5c5e9820387a214f42b98a70828b1a0c018867f0d0a12540e981450976063e2b5858d0a120baa0a2c68505ea19fc34186810b1605141cd83970a7a23445178a3b144224c403e820d16150516341858b17922c445c28bd717a611f41e8857314b5020e82181e500e2003c5758afb15da2bbc02d80cf093a0e6c11d80a30d8e1b2c39f87390dc61c1c38d82bd05a60b5c16a8adf15d201240418f7101a62b8404780e103660652041c39b03ca003c33f868315ce0b041e884bb0ad63d0c2c683810a122b8a018c681006202cc0ec808316de2dd45b3807500b60c2c0a2908116fe0b947d482cd09522d9458482d3006e063c07580c316ed063e23e8b76828b2d9c185805b16ea01d40ec80b501661a043178b770b8212740c78fa905a22c2411a8144831f2dd45bb849d016602d431785c116ce003c57281d9014e02b40c780c3019a2c245b1803f0486080a0c7c30b00b640e2041c083031d090e10f806c840702d405984cd0c55051606187188107020c0078af905522fca041c681006202cc0a282d1004e080c04180b5015a197c2ec8426828b00c4121814504060c341a243c98bda40ca1a2c65f0d061a1434086450bb20d141cd853b0cbe176434186850c8a1a045e38b61187a0e044e985e713ad0d165ed8bb108aa17145ec4243828a080c041841f068a0adc7d4841f0cbe176412143458d9e0e6c35083c8828b080c041841f0062029c059868103e207fc1a28fb1028a006401f82d107a5051605380ad028a01b21e9c67f0d021b3c1cd83d30c2e1a4446884bd17310f4e340853d1e262e5459085ed036e23521e4c67f0d0227544e685ed1e250cf629e86910679080e041803103b202d4059862f0c5617041018bbd18520f245ab84610d020f4c5e8446187020394185805b047611821e4cc230892142c6124203806202d4059862b0d020f4c1e48031016602d431785c10c56020c03881d90682080c0fa82eb08aa0e6c2568b49177e2e0c02c80e5093a033405186c70e7e1b8c0ca81b3099b0d0c84c44ad83ea003c25683810d6a2b8a256c23b00b602cc05a862f0b82076405380ad0cfe197c3428681032627544e6828f0922116c38186ff07ca012c39a873b0d9a1c2405182bd07c20b4c84c806d054a047c2dc841a88ab07d403881d917a62e145d88b4b093a033402d838107710bae3428681092a074c22a839b032612b41c08bbf17060bac58744ad8d022d145ac82eb160d11565e98b8517622c445a5847d036e0e0445f42038792020c20f8031001e1984101845517563b1401f82330a25115634286b9092a11541cd86a10325115633f8bd317622c44857847d070227aa1e4c031016a02cc315868107a600c40ff81f10106107c0388341079203a45e1823b00b607fc0f880b3016a18bc2e081d920e62e542568c2e87931a0c2c5867f0d022f4c5c290af17ae0e762b98a03078628ea1cbc68116422e5461782eb836e11f446742c18d06162c007867f0d023b1457f8afb15ce15cc51d41938cfe1a044ea89cd08ae2722041c083031f003c1ee4083806202d45dc865f0bc21a040418bbd18563f440c980b5177230ac0ff90b6810700c405a8bb9061a197c2f08fad1f4e01c40ec80b30d02) (ReplayFast.packedGroup 6 0x15e42b58431096e2fc2108c2110d0228ac1e189e6842318dc5fa4203802203a40fa800f040605f457542038062020c00880e90d061a1432581f503320514101821101ae060c11885810ce90846007868115f618dc10880d304362b8c1c083bb13ad086e0078afb03ea143c0b88af7046216042188afc8423003c57d86850d022b7c24a847d077628da101c65f0bb23e347be4145828a2f720c9c3bb032507b6340839b079106665fe800f160605f606b805f030605a61158faf00d9051634186850c96003c32f8aef17662f941538b9f0bb216e45f585c50c663ecc56c847b07321a342d4853f0cb904ee007868115da2bec1cd85ed206903a604185c9010600c4074813b0d222f0c32f86830d0a191c2ec8c390c6a17147be83bb1f6503a60748c3a82772e9c5f6406985aa24c2008c0830062410c0f280710d0205140598011177a2f8c6158b9100b60f440658223184e07fc5ab8a870702271c1cd86190c162f4485883368023051405380b30d0600c404186850d0200442ab81ff00d20b34168818f02762e0c5cc8b45070205f41ab83bb0c8e182c4eb413b85a62eac29f904303ca01c409d83d101962a1c22d81990bd605a45a4837f02f906665e3816980b63c7a09dcbab0a7e1a045d98bed20de05f41ab8ebf077627240468615027605a20becbab0a7e1a041218a8680d3410c34081ed02fa2e0c5c28b99168a0e04034417d9756079403883d101962a1c22d838300b2028c36587390e3605f42f68fb7176105f60f28bc717b60e047a14011806200441088226828b00c4041904303ca01c4007867f028a2be45de8be318562e4402d83d1019605f41118c270332080c2b5828d0de61ce436587150146184c824420389360ae20cccbe31722032c038867f1636074c0c781b7016e237c2b586190ada3d2a0becbe317220f4461586830d0a1a045e8839b1452182c3258a2a828b00c4041904303ca01c4007867f0cbe05141018211043606645c18ae71732017c01f80d117120a5c2b582bd0a1e2d14036838102fa07442ec8b970b8a05a215ec00f15ce034401f82c100be19841e98514852f016c7e18681016e0b345c982d3019e28d2121c5eb0aca271a0ccd04303ca01c4007867f07a2032c1218bc715d63fac0cc856b051a1bcc39c86cb014601647d3850f169106665e3865f0d061a1425b864b177e17840cc424381960f440f280710cfe016c12184a901461b1439e86ed052e0ae4146856a8573016c34080b7059a0b4c78f429783ca01c4065805b0952028c364873b0e46003c7db8ae30a1e3e7457b424380b6032c1e881e500e2003c33f8b03048615ac14686f10de61cec39c86db0d96028c252900b01ca2c12146c56d01a200fc02f821d0517052c036424380b61a0405b82b9059a0b4c78b421b8aae410c0f280710cfe074c0c780b70ad615b410d8b8317323f0c585805b0182028c7db86c9168a1cec28787231f3a2e3a10dc1e500e20f440658243161e06dc3af821a84870794038805b043606dc59284a91f6e028c58386c90b963f1210dc67f04350846018808304860844146424397321a445ca42118cfe0f44108824314ee182c7bd8a788487032c074853f0952016c0f2807106f9084661d853d0e3d080e341904303ca01c4007867f15de2ecc5c3833917da03a45f48203007e0344108856b05821632120c05b0511084602d8b870d0202dc25b82d117ca2f8411a80cd0e25080e02d81e500e22c4c05f80a30d921cec3918fb71f3e2d320c7c6850d023d6c16641458d0600c4041904303ca01c432f8685064a07b4008814500be063c06880b9096e192c7d385e104060e6c10884bd0d8e1cfc37187070486003411d819b04822f1a121c681058617b45cc83d1213628aa101cbdb170a2f4c1e881998c6e3df20c7c031010607b4342868105ea074c0cc84550062020c34181ed03a606641cd868505ea0d14008867f031e08ec02d839b2086079403884b704061cfc36382e50423415460c4203873601c43838241057a0b5c59241998cfe1a045ed8b8516220f440db88d9119a084446f4145801e1a045818aed15ce17b41cd90b8802300c40418243028a00448218199067a2f0a0f6c68103da416c819408380621a143408083063a0b34168801f048e0be410180d305161a140188083063a1a0c804428b817212e432f86830d0a193c210420381061a0418e82cd05a600c482181e500e2080c5de8be31722016c1e880cb052e3c7a101c68300621a14041831d2012080a09dc5c1046a007c00c904303ca003c5778bb3169a41bc02d80e5051e1c0c39a806d0dbe052c09d42038d0a0c7434082cd05a2091c17c8235003e0b4c82181e500e2003c14b8203097602e4068839d15dd080e341904303ca01c433f828b073a034405c84b90b163e9c1758bbf1706080c5e142eb80e2079482182eb0d921cec37f86830d0a0a242e084618c9e189a1cec00f15d62b9c7ee805b07a23c7a145c67f0d061a045c38be90a7a162c1ce8be48107020c05a80b3051618aa22acb8316be2c3a145c68300620a2a121c0310485020e018904303ca01c40418bbd17a2016c11d839b08aa11840078af9007e1334296c18317e5133606b84bf80be01b2230cbd117c61a1434082f516360b5c06082bd0e0e1cfc36380a31846125425f892e88ab2f441cd8bbd00b6)) (q (ReplayFast.packedGroup 6 0x62c08686811722032c1e889c706660aec169902517a1020e33f86810106017c15082a7013a07bc06b81830362005c036409d9e4e01e403a818b00661c145db8b8b17be30245d181dd05fe032c11b809d1e1202cc05a81fb180e41c438c85c10b8a18bc605409d846e0bfc03a818b021a03740778b370076027438c828908b2084204ec0750b8a171c6058bff097203a460140339e4e01e40418075031604348218bab08b6117422b817d03d2080c05980a700662e1c5c18b810702157c84387030e6a1b3435580a30182427c06f809c806707a48218f2700f200cc810819301960f440518f1f0d8a0b4c39e90251f6a1bb40d981de806700cc0c7821707a23f5c78f421796262e7c5e482d9006e03aa101cf2700f2410c0be867f0d0206c406e80ef04062e0c5c08b2b070208dc01d82870423004c81b8702840719fc34081b101de3d240d981e920863c9c03c819301960f440518f1f0d8a0b4c39e90250dda077e10b814d165a0b54598419380f22ecc5998b9f20de08dc79e814482fb3c9c5a28b4d168e077c06583d11e3e0b4c16a90251695020e03a818b021a3c9c0078af315de2b8c0c6830100b207a47ee8ae702fa0f4481282d301063c7a0c6c07503de3d240e381b31ebe3c9c0078aef15c63fd456f8ae1060201640f48035031a01fc35e873f0d8e12f457d418d801e0b4c16b902515d900c618c805d0f762d54018838282fb01d4793800f15de3f745718ae700b207a41e8817d15c2037c0a6818d03f62bfc2538f44831b003c7938ae300b22fec7a4417d801e2bb4577867f0d0a1a0481080ef15be0bd478482d7204e24ec0fd892d0bde08fc57f416980ea0b940518be501962e4a0a2c0df029a04da034c00f00d20a7414f8af0813b00ec00940698022003c33f868100d207bc0d8802302d20d041ee867f0d0207bc0d8802302d2036c7af818b021a3c9c04e813d028a1a1424a817c813b0aa404e41698d02412a0a2c67f0d0206c406e801d031604347938685062e02e424a849b0976063409f8bd116ae308c58d80730e1504fe0a28baa827b04f45a7413b801e2bc204ecbab001e1a145758af915c60e0422b8495027501a600783dd0022062c793810d00d20aa404e8fa90d0a12540b4409d802201a4154809d054a0c3406c819302962fcc7938079031604341c181e9027a2ed409f86dd0e721c0479183ca83db0644793866101de3c240fd84bf02fe144a0c9c4bf032301040c8417d82fa2fca0c8c67f0d023d9a0becbab0706115c09d8381176217b45e3409d802201a406c8317055202741a1902500220d045f98bab00be3c9c03c818b021a1a1403a845b08ae2f2c5a781e9027a04ec24a9021007e2ed479187030e6a0a2c36686df014604dc06f8b2b019a2cf20b4cbab17e6115c5a7813d0275051622b813a827b0e045da413b8326276203cc05900b62d22034c18b021a3c9c007868115d62be45738ae30616077c1c08069160617b4576831105a2008c78481fb00f101a603a805b001e1a0418b8afb07c2127405186c90e761bfc034828f046a08ec1688aec80d30c5c00785c10c5e12e458085c715ed0046007801100d22b941508b6c80d30044007816900220c64342817d032201a4150829b05e62fcc09d813d028904ee1cd867f0d022f745fc853d12620b545d0406983220e6c0be80110632003c09d81ed00d20a645784069801e2bbc33f86850d022ba4179806883db003c09e8ec48277003c5778af90d061a14581864b027506460088319001e2bb41508bca82fb004414f800f053a2bc20b4caf305422fba0a2c1ed17f900ce06580bf162500c625c909280230044019803103ea003c572817d16d900c6019801116ea01d40188b6f16f605143488b7e828b2dec80f8b6f031a2d9c02d904316d6003c57286830d0a2ddc0678b6d03060a9c5b2864f046e1c640a285c10166189a019c01116ea00c45b7904316d62d8c5b78b67021a00cc041c45b0e3d00ce03a808300662dda041c0cb03be016c78d40338c722df2008c0310d061a14038801118022edc5ef80330106302c81481691806192c067819104062fba0c8cc0b176e197c0f18b510a1e17845ff8c1b0b9a06447d94203801e2bcc1538ba3046e0bfc02d90ad0e3105a60b48083976e2f7c0078af30cfe020c0fa84bb180615ac2c08c0504062e8c1538bee840712ec03880e903c62d44287843117fd03a611b80cf093a0bfc02d84bd0e321b142e0873d0c4a18bc3878631063a41dc19a4083976e01c42328c07094e2fbc5ef800f15e60a9c5d1823705fe016c34186851806033c38c85c101060c74230408397be033c5d18bcd05aa020c78e4033802200c46008b8b006640a46058bdf0196076c5db82ff00b601c432f86830d0a191c2ec8c0901d217147ec853f0e320ee42f5823d033319bc32e4169980e14f4074cc0b17be197c34186850c8e1764604863508f500ce5db803309761a0c34280e90166401a074cc030cfe1a0c2b5858d0a0e2ffc2198c08810718e460440339716076c0388bdf0196016c17f8c07094e028c36587390e6614f40198c028023003c00880e903ea020c57c852d028b035c02f81688107020c01886830d0a19fc00880e90c9607d42ab8205208607940388199028a080c5d5821106ae2ed45fa845700b6033c31b84bd0d8a1cf43958ecf0ada) (q (ReplayFast.packedGroup 6 0x4241b44931869a040c1b4492f869a0da2496c0ff03a9240629286c491d3164c2d748e58a3e1ea246ac4d30a3e041c27748d189b2085a466c59b0cd5232646688c91a6206e467748cd919a362a467c5590a85233669681bb19c523260da81b7198522fe30a8f0a873f0aec1cf425384a6095433548bb8cd609541d947f98c8e11da3fbc1f9075206a2394c0db0e511fc606d87e983ea02e23edc0610e791f6628c84d109d91eee2c985b08f53134c27747a3865e0f523c9c1f30e6608c23afc5910b2a285239fc66d0d2d1cf603285168e7700b423e80808e6f0b5c39b4739809a04ba39bc07f2082414239ac0a904611cce29587208e63415c03f472f863602e2395c0f903611ca60f980b88e4f01647a243bd877a4142392c23b20a11c8e11c82d920a11c8634e86748e3f3e1419a470589621c1238ec5f30e370ed415b81de8e33194434947178a4a105a177c2ef01aa024a38ac08d03ad1c4e2c885ae8e1f0e3c1bb470d84e20dd2099c0ef035104b6099801702591c2e30586948b5316a43f4869d0e1619d22d4c07500e216a435287da8e1716a43ed86a90a561fa2384c31b07991c1e29386da8b5319fc03a80730fee16a436187f88b531a6c2d486888e0b0fb410147038cfe1a2237fc69b0d111bee28e84f28df301bc03986f784ba0b82379c6590b611bbe2fc864e883b01d40378484882b105400d841c8ddb012c24586e787ce105a371c34d06cd1b762ac85788db7136427e46d589b213fa369c3bb07451b3e04684988d9b06940ea46cb8d3e1a22364c5570d250e261a683bf07111b1e33285b90b6e01441f484168d8b135c27e46c38c1617d235ec59d0b6d1ae61fc84fa8d6b069411146ab8b3e00a2354c07100ea1a962ac85448d4701c403a85888d43084c2be468f824613fa1abc59f06ad198626c82108c970694323c4df044518be29285868c2f0cbc16f46138212070a2f7c07500de17ba307c07500e616322f7c4c90905172e038806f0b9308340e045a980ea01cc2fc87f10fee16362c985f68b13134c2a3456586360ea480e455f88e63f8c23b45559eda1aea2a9cd230b9a345a2a8c03f0121153e26f82108a7f07dc07a81a88a77180c24b42958a92183a146c0ab015218aa132c0f906b206a209bc1e9070204da11ec0ef03de071c0d44111851a0a5411e8265022114e60f982308a5b02340e944ab8a5a12842558e8e8a5b3a7c24f8e90897b174433544a987e20fbc33544a580e60c1c7ab4461839a118223dc6b109420a2a232c06103fa02e2231c1ff029111860b3822a88bf02f4016806a88b704ac09980f106e91166028841688ab08640408fcf0ddd0fee1c1841a84cb0fec13244279fe20862210c47f01010f8676b801287bb0d3c1cf43d387ca105a1d0c35507410f2e17f85c50c6a3b7412043c985163d3a1dcc11504d200a214bd04100fd01a60ca8069052d092e1258282876312e476143af808612fa1d6c0ed02910e760f180e502710e661f2841a85cb01ac3588f6d05c90e0e1f583e90cd50dfe3588f6d02710df634d867c84c3098414a870886af1674014434589a60ff427643418e023b5c0a0433d80b61c6219cc041097d0cde0ee8f6a866701cc82943258aae3e02186c30120910bae3408ee685cb077484242c388963b62035c05700d506560388194850f016c143419780e2065a0cdc071033501fe037807e851f016c147414180b2050209cc059027104de02c8136858301d422f42bd80ea118a040c06f01010ae62648480852f01cc161423d8e7608f214ac73b0df10a3639d86d485171cf481e42898e3a1cda131c71d0e5d090e39c8732847f1ce437940138d52004a11ec6a5002503ae0ed80ea845b018c14a42278d020eba111c67f0aa1086e33f8552842f19fc2aa42118cfe153a101c065084d0526030814883db1a041d841df8d020eb20c9c16b200106460228232831f018c759418d801e2bea0bec00f15ed05a60078af4828b003c573413f801e2c0209ec06103e205c40a4410d83e201840b38f3e81d701c407081b50329028e0638fd2813b180c248406d807e017c068806c81071614344407983ea16041164069a08a1b9a019cf25002100c638e87288023020c5f9801101062fba008c031002207bc7a481c71ebe01d40c58f2701060434034818d1756116c22b80330632098c5a7805903d201e414d8fd717422cd458a803b018203aa03cc06901062f72019c01103163c9c041810d006207bc7af8685027a125409f403181062fbc0088069010604ec03a818b021a2eac22d803306320a6c131803104c62f745c481e900b2032c1e88f6f1e3d00c603a8f27168a2d340be83d1006100ce008818b1e4e020c08680691756116c09d80750d0201e409e90430066027405980a703b205a45ee818f17123d6434080cb07a23c7c05189c70d920aec39d8b310db605120c7c1ed002105a67938b45169a032c816409d9e4e062c0869043027a01e45d5845b0322017c33f86811e9206c406e80ef03ae0344036814b169e07a409b8f7902d1020e03480111e4e003c0418af918022f8c5ab82a1054e410c02c8bbd17520e0411b82870e061cd4361809d03de3d7c7a48b1b036603a603780c105b600dc03f409d802201a4041800f15f20a845de82a7175208dc60090431e4e2d5c02c8381050e1bec39e870f17c6) (ReplayFast.packedGroup 6 0xcd205fc1bb017e0202292c06500be0b0c64f8b2d00ca017c1618c9f0b0a14945b1805f00ca05f422a42c380ca017c1618c9c88ab2d5c344418183761152007c181001e2d8e032805f16c6324464e843f19452d8e02f8b63161632625b1c42d0852017c6564b61887e3272585c43316152d7e2148c989683155c03280612055109e0a9842700d506065af8447088206045a04b5f8302003c0328b539cf2113473f4b4d8ce61a225a4c5f9150d1f6e0328e7e830310ec21a842f1d12003e59487db001e2d340c08b4900be31325a6c18100be10d42198c4e8d5f1abc267418180ca017c0c08b4c870b0e14144856083032ca43ed800f801e155c010801d002a13e45a98181083604bc1b985b916bb019403086650a312cf630883bf1e152ca602f8b5d16522cf46414b2996ba10d45944b5d80be019463f8b37966e391a5acc6690a311f6e00785570fb52cee05780ad07992cd605880af0042435c7a38010964f019402f8b3b164d003e59a8b59001e2cea5adc25d06d92d660078b3516a301945a74b3b886a10ec21c8ea4966b003c032805f1dbe328c032805f164f3b7c657806500be3b7c2188cac961b17f4344400f801e1cf4593805f161a2cd46588b270e7a003c5868b350afe2cec214805f16a232645a9c4f916ad2d4602f8b47827e1a2259dcb0d001e017c593873d195a2cd602f8433085a32540c68cab09f22d5c2bf8688961b003c39e8b2700ca017c010801502fa3274650857f161a10fc5ac8c90961b003c02f80651945003e39e8b27168e003c292842f08820fe40328061003a005459d8e971aee06042c0812f025637441b981b3018a054c0ee8b351bd1003e5938065001e06045868e47167b10ec72a4b0d80ca10d459b400f8e7a2d1c5938b510afe003c0328021002a2c345ac8b3c961b2c9c39e8b4716a216042bf8b53161a1494062800f00ca018400e8015025e04ac1b981b30d122d5c5ae84351ae62d6c6f24b5d818a01846ba8de716b7077459a4b578042005420d85ff082d2d4e0078065004200545ac8dcd086a373a5a8c00f00ca008400a8b5316ae10d45a88e8716b313e420d8b55082d2d462c28b5096af019401080151cfa374c27c841b082e16145aac5ff0d112d4e586806500c2007400a80c516a639f47258d7909f206040ee812f02560dcc0d98b351bd52d4e21a843b1d512cd621383c0961b003c03280610042005459a84f90836105c2ff86890b0a15fc5a8815316192d466eb84351ba52cd6032806116a210d473e8d730b022cd25a8ce871aea16040a98dce969f2d3c225844d1d352d3e74a844f1d312c9e032805f164e2d366258d4d089a353a593cb27086a2d2621d8d54964f017c5938c4c968f15b439e4b458b3616e210ac21506792d0e2178e889683019474c4b2d815a02945964b3f889e10e47264b3d9c8210ec7224b3b9c8e2ce62178e42966f11347264b3582a63732599c0df05c92cc62a5856a8d9f180c3674549846e1522597c021002a17ec2fc8418965b061c1184b2b89a613b2590c25d0b652bd62fd84708e8f2c6463f473d95ea1cf43a38527015a02940a58231003a00545908b1f164a0534593812f071e2ca6032805f18fe10cc6444b2780ca017c627843318952c96032806100be315c2198c5296430194030844d086a35ec0a98dd4963f019402f8c6b0866319a58ec34d14511d1e3a38af4963310d42208e40962f18043444b0f820e13ca57ac06500c22c3c28b473d8e7a2bd45874b1580ca018426b85148e7b018457a873c962719b43088692961f02c4056806500c215ac26f8514960f32140aa8c5095eb1d1c57a8b06961305346284b039606054c0ac8d24960734bc0a78d5895f70d041474af998aa05346264af5816202b42b5867f0a4e2c2457a867315f22c0c3444af98042005420b8b0f15f60194030815315f12c3e032805f195a3274585c42d19292c0e05785fb014a180c1a4806300be0e3c58182ae960f149c3a38b0715eb052c05680a504622bd2583c74700be2c24655814b003a00545878b0716152c3e0328061161b361421d8d789617053c0a98d349613052c05680a504612c1e1c7812e8e8f14bc3a68747160b0efc77b4b03802a007c2ff860305052c060d281d095ff037c3934afd82a605646934afb9b9e111c6ec4af99aee2bde21d8d8095eb018402f8d6b1906054c6df473780ca018c374c59b0bb9152617f833c873703e407881d0866712e41014173816a02ac0b98230800b15240d8400387360b5c00281950006003439b40058dd23da483586c10666001403f473785fa1cda579c05903d61c42578c4e107ea19aa577c0a507ce013c01446498c921a1c3264aed896a0fd42384aeb95d62bb4406810711dd2bb6081810910fd2bae41b88b3020a26a2574c6810d112b9e2008ae58b2616b2571c4df04221c1428c4ae183e61cba56fca3f0cae17c2275c65709d616c256cc1d303a2011c0494a878b3616da52ac5e514a316442d646e78b7216dc02886e6949b182c7964a4186ba04641bc4a3f8ab2150251ec603011a0bd251dc3bf07ad28d66378df5085e37da519cdef1bf217b47014a2f81fe0daa515c27106f528a633885950cb9279e1aa83c3073d2766265863a93ab13242bb467d8a5619f24e4c0ff09e1271e20185ac92b317e434441b79a5e34ac0db8cc0926b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189c2a584c300ea01cc0378d01091e189423c86b101aa0bbc7118fbb007e386c2208c768d6301cc03a86870c9a181c2fa44c38a9611ec24f86270c4a091426180a905960b3412383470bb717e4038807500de176c6738cf3075217861e880d7055d176e06882ae898711ec24f8625048a152c31385f900ea01bc2f085db0986091c1418d210086014462284471a29176e038806f00ea339c0fd824506fe190c1888d211a460b2c2e2801f04aa16a459184b70bb5130e037807500e2339c0fd82af00be192425d831d01710f4603a806f1a22342c67883d109861dda2f0c245091e11e40498019007e01241658311055d152e23d849f091e189423c807100e612cc2388473004e006c1f383f507da152c2f08d951b2e10a46cd46298b2a17da2f0c07100de091416580a9063a024c6758ce519ba17362e685e10b51189e247862508f218163bf860500ea01bc03982e1090a17dc12c83f90b1e16ea312c6010bfa15fe30787f48aa31fec2fe877c893f127c23d452588061de224fc49f091d130e12e87b8866b069419a448f80ea01cc24785f90bfe13063e286c30f8d123e24787c30bf61fd43f9849d80ea01cc361448f8df21274301848e893b183c3be448f8c1e1f1223dc47b00ea01bc247849d0f21127e03a806f093b131c241447b8f0e17fc23d448f8bf211ee3c7860f0f1911860768017004a1b1420d445586b2089a217c31d0c51109e026813087bf100c3dd4181886a0cda016c02d0301001607d8004850f08dc1858286878303442a843bd92be100c4a5433589b2088a161c66b070609362d18028848b09347764181817a1cc4035414581f615340d8413783e2034c230411189662cc2041c69f1619018e0fe83cc80c3091411640558c4a02dc313403d85ce425a00ec03d022100561a6865c801f0184007805f002a2c9462a4015803a003c030843515ed003e00e8015085e10d421d800f1d1100565b1800f802a0b0c594800f01fe017c02a8063029e020c63489011659020e0418b571699020e02f8b350289018e161852705860fe41e0851b00ca01843a8852b0e7a155c3ec405580aa15b41618b290ce61cf45a0852708a90156007814d07820b0c2958752802b0f04161800f00420054041814d066a1d4c38b800f010605341e083350e8203340ee801d086610d4594806300be11e40c08c4718e6122c653813718f6015401d82a318d904de0a6849f0779015600e83df00be10d4219806318e6003c0a683c10e82037c594805518f60a8c3a68c6d046e004c76b813707a9060601a81808107109c00e8433086a0b0c594805f08f62cd424e8c47091e020a24ec2c316520074219843500be008400a8419188e2cd4052801501261804041447b886a2c7a213c427058600745948435165a2c7a213c00f16520b0c21380ff1201109e5ab8021016201dc21390d71699109e0108015082e2d5c24a43c18a5e0b0a1dec0df05fe0a260ee828886ff01bc03a8cf685872c9c00e428981961c9a0bec1dd0193037c09c40a383d604e200ec28900ca2cdc00e8b51051100760078289003a061c0be806500c60b0c0a780df0e822cb42c080c9089a381c7178e97014607ac1bf40c9829e019403180551c123a647188e9d05fe032405181eb08f50b0e032806105850c1619783da82fb05f40328305066f2d4c22084471d310c1605780a50042005459783490c06180420c42e5854616e20bec065169e019402f817d0107020c596401d851200740328dd100ca11346ea42c39aee11346bd401d85ca0cd4144844d003a003c062802f05860c1219ac56d09810c1603280611af50b96144800f00c201946bb80df02b2031401782e4803b0a240078159018a02b4052806500c6018400e8015036606ec0da83351c0e35dc68c8dab03ba023c0d482d3072a0cdc17682e71bd2387c1e08237060a0ef219bc01d015a06a41ca806100ca35dc0318e071c5e130c05190cf0d62399c7f987f70e4a387a19ac28900ca01842268d7b0512113403280631c12003c0d98289089a0cdc0dd80651a3602b400e81ab0512003c05280150122023c21382ed05ce11342208065093a15fc24585251bda388403a83348aff113422087da893b0194250849d0a4a122c2a58e7c8a4b0194749442783ba007405681a9089a05640628065098615fc2928427093a3a4a2bfc4c3014a005404881dd0882056406280650916433c59d8e5e8a4b01cc03a8e1d0752433c73244c380ca007417f830b060a38ac3fb8e0c884f07740ac80c5005e015478c4337836a01946d64335860a0cda161c1dd084d0a26032805f001e31fc1618c9f0a4a319c19a8c9d0ada017c032806118a6077406f814d02723dfc37886e1051205f405680a5003a00540668219036606ec0da8c4318ba024404781ab0c0614dc344857f194212842b0433580be01940308c53001e31fc2928c6703ba037c0a681391efe1bc464e80cd098208640d981bb066a310a260c5730e790cd6066805f00ca018462981dd01be053409c86df0d5a3b5c0318c71014a015400a808f05a6130463a833505ce132c2618c790e860bfc1cb44c1819a017c032806118a6077406f814d02723dfc37886d91f7e018c63880ad003a01cc182823b0e4e41442608395043206a40da8c5c866b029400a808f05a6018c032805f18e20b9c63c82ff0196) (ReplayFast.packedGroup 6 0xc6c24584110596074c56f801f15c12ea633382ea974f14bc33a4b7f8a5e3bf232dc4ef09e6196c1fc8b7f06d52b7e04381d315be07525d2c20507b52e8e106820910692e8610685c905ae0f625cfc95113fe2e3455a4927925e249a5cec07d07fa12125cdc3ff09092e661b3834d13d12e5e1a68eea972b3cb41718607064e19225c9c25d080616c432b84ed1723146c77e4199869a06625c7c60715ed2e3612e86e29717100c2c6848505b20f7a5c4c109125e24a25b9c10916ed2dbe03e8b6f0c2509863e58b7308e108e62ca86150be101ee2c684031e5a0c2424283df00fa01ec11c82610e452e1e37188ca96e71a6c5b9491b923626fc4d08403170b01f42424b83869a2dc25c0c20d14752dee5bd836a96ff09642df4b7d88062d925bdc65b09e12de630a8f2c96ef3bf45bac51b08412dce25a864496e309641b34b6f8316191a5b6c4e7034e088a5b5c92f13e52da64848109125e28525b3c07705f12d8e34086fe95670ffc5b145f5956a18a455985f70bea163c30385d696cb042420fc41f09e12d8e262848096af0fb4258847096a70efc4fb4b5199c633ac3488ce8911f0834104888e969f06840ea4b4d841615f22e3c5c711b92d0605a83cc967708344084b358bd216ca347c40f0d1d2cc60778128965f02d40a44b2d8046009416880b708ed233e05980b5119d2ca6012801b025d2c9e32885f6964b29bc5328b1f06fe299a058c3b5070d008601080b0961715645854b1f8d3a1a2258ac6650bad2c2e58289fe95ef19bc1df8694843f087c05c4ae788ee0f9c3674adf844a04ba52ac58901fe062c0ea40b1816211da480c52b0a210c7625a831d119d1f2e1fa87ca84ab095412385b8919f0b4401384768fef199428847f383ee03d40d547db877e25fa3ecc51b09dd1f2e1f385b68f8712d431547b98b36175a3c8c20d03891e3e2c885e30b591e363928acc8f0f2af43088ab88eff24340848abc8efb182c30a8ad28ef3182c30a8aba8eef0fcc0128753829214623a8c60b0c2a270a3a6c55909963aaa3a1c4e30cd51d061a186488e63042408388028e532abc48186b7141d1c962698a3e8b171a7c2c5471789a6233a37cc01f015e0b4237bc0b304611b8612385bc8dbf014424c46b7821224ba358c1ef017119f620884988c9b09641b64643820e042440546258b1e17da302c10906d917861dd83d68bb709d42df45cd8b2a20e22e3c20b10d515fe08484f28aa3003c014454b8bd22b9a261c20d094b132c2be449f841a06fa247c2130ff911ee2e48a6c884313bc20fc65b06d1107618e862a80070c0400143b984ee0ee21e8c1e509490f3e1ff8a54878b10ec585437f8c162b7a192c0c308410c6618a8728861b04d419242ef81960c32088c1fb022100f606a803c817f00d405f429580e219fc03a8b751dc62dcc0398b6906322d9c1e28b7f0cbe17320d6c67f0d0206bc01281ad016a11dc0fc8010847f1a0405780ad004219fc0588477079e004204ac35903bd00160fd800480cb149c58a405f8d3a19f2021c1fb052900fe2fe85fb007e010c055809501261b5400d8474808717f42fd803f08e611c436a801b012d00fe2a5806b0125000624f847b091e11e426180010c0a18042bf4001800201c40378075007e339c0398d0105de347c2fe824506fe010c05b82cd0752344402f86911a45017e03a806f0c4212e469085a90b8e345a021c001007e0bbc021806f000201cc03a803f1a0217f412285f900e2339c23d80a905960b3412383a919e60d1c2f0404380ea01bc68f806f00ea34740218d170bfa01cc680847b0d0e017c679824705960c74188864c80bf0194037807300ea34040388ce70d0e08fc691864d164607e43488d10808701bc03980751a0217f412285f908f6017c67982470506010c21a8c4480bf107c1bf807500de10d4622805f047e154c2ef85a8847f17e42fe807100de01d467380731a02190c75e831d075202e40f783d0807f11ec24f84c3091e11e4358803f0c09026e1f384fe807f00fc000806f00e6340c23d848f08f2026c25a84b119fe10d46208cf90552192204dc06f00e6340c23883e707da33f42148cfe80d7006400d82cb016e11c201fc47b093e1ac412284c3091e11e403580b7063a11c41f6803e80d7091424784790596009c23884b5096200fe03a80730bbe18a42d4400188f6127c17784c3091e11e420e86250c0a000434380d30b160354261862500ea01cc2fc803f1c4a388c6dd85730c1e1f9201fc0a9048a0b2c16682470bb500062618625091e11e40498047007e02540d980990002026c038807500de01cc2a88e251b3231dc6a181c91b76056403586b7047e08642b984828aa311e40498019048a0b2c1888479012600fc02482ae883b11ec24f82ef0986123c23c8551015611cc238802700360f9c1f982230c4a152c04b81cb09fe181423d848f08f2025c2fc828308391546261848f08f21ac47dd80950126006400d80490aa211c405b82cb083a181236ac1a50a4b088c33483b2883b123c343807100e617e420e85251b1a37746ed81c90b1636d42b987e508061f2a292c52507fa1f32292c25d0a491ac631284c380de01cc261462780e201cc1d245518036011c36a84748a9702a405582cb004e11c2177c49f08f601bc03982ef09871fec2a885f90dee1fca177c47b093e)) (q (ReplayFast.packedGroup 6 0x1a3c2cd836708ea09641f385ba835715643528a3f0316195c32985f70d2e0adc379409b807e0cd405884510c520d3404d834d0bfe10340d58b710b7918a65088629140506ae33281aa8c53182c36181bf0be20adc1da865703da062c2a345418bba12d4190862a81370da423a80ff07e6026a15cc65906cd06fe30585f10ca21a52058c0b1057206fc5cf8629037e0ae40588b9f16d209745c3810908022dea268c36b05c201dc49644858a5e19ea241c34d06d20f6c0e2c0ff040a07420e0c96d04ba1b8c50e40b18c9611440df82b9090612140e080b104ba1b8c0e24485807e2af44a88ab504ba192c2288ee3154e15642a084d10cae194c2d786930a2218cc28d857689071b6c15cc72909060fe40df803f08a2121415c896112062e1454e44858e52120c1fc81bf0bfe10443a6803f0efe0f9c1fc84510cb6121428e8b6d07f213b427984d102121db416188ca890b1bec08484848cb7147432d477f957a254447984cb14da083419783d90af61a4431f474d955e2d94481472989060f9c0df803f0efe17fc56f872907ce11dc25a8ee308a21e344a783e708ee12d477184510f721d3445281c08e9b29dc7ed874c914b122c1fc832f114a03fc37d48a5974a075a394c1bf09060f9c394877f8c9611d2394caaf07f211442ff848b15be2b042698a5509e1177e1978baa89b309642dd44838bbe06fc01f84510e52136415cc4830efe1144452810905722daa452c8eb07fa22923bfc77f125e2872241cabd12a22a3c47984c900fa120a26cc729007e06fc2ef84d9135217fc4868a871196191c0c5890093cb18444dfc32f0c7d232e08488df1216184457b88ca921b1dfc48686470316127c54549a98bfe2af45438ab90c2229b457b89fe8cb71dfc32d47298bbe06fc39449278b3616ea2efc64b09b300fc0df84511dc613644938473096a1e344a785df05730ff415c494f8f72231a493c4d90bfe1144543878d118e07043928ac914ee2426308832f099618fa463caa7129a2ae23c6c78d157913667718451155e2b04269858903161364288851b0a5e13bc083889089b3199433483f305d611d42ff85bc85871a04014835f058506fe493833509b2088c0c5803f118e26a40df89be914b23ac15c890c837f0fe40df88a5121a253c48449a9918e249c01f8ad512c22b3c2f489a907f22c82463c92709b226fc2068b57118d26fe49389a989b225ea4cfc2db06d925ee29384fa929f097459a494d8ab22c4a493cee309ae231a48fcb8d14111a3e2ff840d09ae16dc0d5c40d09fe17fc01086670b3e0fd4221847701de02d434781aa9237103448cc5ff0b6d244612c82e28e0f156434b46db92c22b3c35cc25d0dc6283a0dfc70709b22a0c35c893f04ba06fa35cc0ff02061b6c299886e837f06fc1b5820b0cb221bc2d885330d711c1e24f80ff0e0d24061b4834d13ca127c46548fb8b3e16da01fc03f11cf149c77e48c78a4e144245bc2130af122ce0c58eee8d1f1a3c01483e70932072c27f444387663b9411344378892110c21b8e789157167c451c26b0b71227e2cf826d0b7122761ff87ba900b013c20c47cb819615223bbc051009a13fa391c5f90f9500fe01f86810dc100fe01f8473016a162e23a8ee30b15149629282ca8de70ed40f646e18bf61bfa2c5c3f30b1518a65c488a48beb100c59545df953a1c9454b458b8eee14bc28845258b3e1b82256c6f306cd121639288fa88f7014420d42978c2a12b2142c3fd04bf14745954245879a3bba0e2c725141107064ad872512c102c65628725159d01ee0c581ec80d70974474403f807e2d8c2fd85f90bfa192c035807b151e23cc4a8807d156a097417082b70a4a062c0e082050b1611ec557407b80d62d8c325803f00f617e447785fd114209745d7407b80d62d8c2fe85fb007e2d5c2fc868708a20714058825d00f609742fd8b98816317ec5ab85f90bfa11442c68f2d129e0adc30385d70bbe199c142892103be0d3433780b0838b2534534867716f217d416a83db07aa0e4c10483bf108501ee03e8b9480d72d8c2fe85fb0c9600fc4898999115a01f42fc89a90bf626642288b9a807f2d8c2fd85f90bfa1144325803f00d6242445b88a5172623aa035c5fb0bf217f4035891b02122d6c5c4406b954226fc5b78966807f114412f829717162d8c2fc864b007e01ec3438677118e0d341b4839315d500fe14b807b04be2d8c2fe85fb0c9600fc000807d02122db422886130316120c0e282230a4a076c06683f3056e091403584710c520b7c17081310936152465d429784be01ec5b1864b052e17e42fd88e704ba0db40838b7f10090a5e5b9807a84bf01ec44e889f11460e5422884031e5a163430d83df090a120412f872301860a5a451c89d113e2df403d489f96c617f42fd864b00f6227c084892f123d22765b185fd0c9601ec2fc88a30212249a03dcb630bf6192c5ab85f908a201ec44e88b3171617ec45585fb08a226242c683bf056e14940c5854d174224044ce48b3933e2e74459489d80f62d8c2fd85f908a225cc5c5897a80f7192c5b185fd08a20e542fc85fb113a246403d8910975f1b8c46046ab8b7e16e420886aa96f30d9c32c834b0bee17c415b860703be19241da8f00929f25345bc894e975b10fc2be4bab841a0f6a56fcb6d08d2069436a82230cca19a417582270b7a) (ReplayFast.packedGroup 6 0x26f21a2c47906d626cc48a898d068a131434d859f14a90dae23c82850b3226b21a2c98d098a1c745d38832807f0d9401f42cb8096075210ac87b038b131438e403f8e5200fc0d281118c962d742ab809b0e7a08e4328866906c2085c259868b08e21a1c56c801b07ce19dc33a818705962db201fc03f0e5204441f9855d0b82166c1a281c506d608543058483127629645b1851d0996121c276863f0cae0b5c2f9448395ee248c2f589ea842b282c4ae87e1042a29e20e2c483035615640c58457038a2a4454789e88abb0fcc088803f0aba186c35e8acb140e29d4363c60b15ed1af602a86150d7a29e452c84c90bce3ab235ecaf712462424505461b8356156422b829714be2c144f845eb899226fa2cfc60b137d15761f98111007e1ca433e859f031600842ae8409034206742ff85eb0cce23ac2dc8b830f3117ae2ff867d04aa077c1e680af121915762ac8717052e1de44fe8af714d5008633e85ff0041151e5a2867700a2166c20b83e50532177210ac34d0dc62bdc5828eeb1476096c30d86190aba0852241c1ab0e2e156422b8a57160a27a2088c03f0e520fcc088859b068a196c35e818b038a2b3453b895b090628220e2c4d30ab2151c34386750a3613bc0e28578868b166c2ff867d122104461f987290d8e044438483450bd6062c5668a7712b6120e19784828bd715642f546c78e5219f42cf818b0d8d167e2ff859e8e131c5c54b8acd159229dc4ad84c913c91b1e0888717159a2b2453b890912b51af632d8717152e29dc4ad8a09114613141df86e3090e0b6c1ea465b954e2c2c536465187661c24113463d865e18f2326c01900462c922f5c5eb0cde2c147ed86928bd728745898a18868b282450e894d14310b2e39c85ba807f17ac01f82cb0c9a0d1432585570cb6182c34986990ca20ed44cc465b8aae2a045828a10868b193439486c7068a182c32d868f0d790d163268ac3153e1db434383448edb2d742dc82590e6f1b8c50846c7951a2ac43478aa48d172d74363464d96ba17e42a3cabd0b720d2c5b842cb8bd600fc53f82cb0a8e192c2ab8b05141d151e4b08a7f15aa0cbc3948aaf16ba2b042698547056e0b7416f825900ee16ec1fc89c903a9151e0f683b50f190b2e3948aaf153a0b2c2a38ac08bd717fc01f867d0b3f193411c8409015a02bc1e68b2e847317fc32684110e6d00fe0d2818b0e5200fc2cf82390bd61f545388a03069a0efc57b86e3160a28ec77588bf07aa18640f087ca8bd7134c2c48eb70a861db432d868b0bd508e65528a8d1d6e115c347865704722ac42f88aad0bf2181c2cd85d716922d1421284588b3f2abc5608a9d14fe151c50783bf0f19151e34d83458cea146c1a2403f834a1a042ff86ff007e151c3f5860b0b3e1af60588a708b3f182c2ff867d0316134c2c484510f36277c3da834d0b3e28a42db86bd14f91e6e57b879b124a167c19787c892231af454347e78df60cbc3e4859b0fce167a3f5c1a503162b0c54084d30b1228443378af70bd717ac00a45478d0217fc37f81a50cfa062c56089610fd629fc56a84d30b3e0cbc2a384510f9317fc24a85b900ee244201fc03f0e521f2433e85ff03421244204890d95be243256cc09b15b12dce305869295b32b6405482448e470cbc264860b0c7d0b2e0d285f90c960b2c33482170e461b9e259847085970ecc113831b05951b1e37386c7042d26660f682b70be519762ab85768b331d344cc403b8bf22d12009c6e300760d3400a85990025165e2fc85be832b084c1ed40139d7e197475b81e70b2e03840ca8f6900252dbe5ae82eb0886006401384170b752db60e881d501a6024a292c4d31d6d0b2e29282cb16d70064013841696d301141574b6387fa296255ecb5d05d616e247dc27b0b7d167e2cf859d1219228e1fe8a968d7b102435e473796ba17fc2db85b908123ba448646bd8e6e228c4864021804223ec35e890c918f19bc34a467d8bfe022c33e4111918e2af201fc111007d296e0d0819d034a167c2ce8ed314b624325aec6670b3e110a597c22703da0d7c4d44b25825e25b212ac25513512c8647581de935326a44864adf84d61aaa010c02109211ca6314840b0826135c032872912192ae62ca86090be52aa62ee85d7052618aa547c60b0cde1a4a52dc56b16b929564d189b50e9a27124d4c0af059525ee0c582ea92db1ee4113894f83e60742496c8eb044d243647580290342110a2bac90d1cde15d46e4490d8ae215bc6e249019b8e39b42b98e7291d70d7c1b080289197167c12b48b39dc611cc5978518914b132c75a47b983a2075406982308f1b2b543bfc9610f4629fa3b6ca031d6e27b23a6c45703551ca6340835f0b3e19aa1bfc45706fd1c7629186a08df7165430a871d1e151bce32983b50be6150c03dc2b700f51b6e1a583668d1f182c22b8ebb037e17c415b83b50cae07b40c58eb68cb7296c57b89ec8c9b16dc5d485be8c53135c4bd44d981fe19321f9c681066b17e437f40b195ee280a04dc0b304023bba01fc64b0162026c01f8335007e11440d5836b9552182c5328af713ed0cd634084511562182c19a85ff164a2bdc4fc43358c162a942288473151a02dc2f881bf0cae0ed44598eb6813700fc058809b066a114411c81ab0c52182c34785f108ea163c32c83f307ce13fc07f84d906d518a65058acb069a))) (q (q (ReplayFast.packedGroup 6 0xe44779825501360d6442282150806147c27983df01fe09641bc41938722064c12f888a832709140c9425f842628ea12ac2451531026e03d803f01363bcc12a8a61050a29b212ac25508ae2aca12aca63048b1a6c1b5409b82ce00fc52c8a771de6299420184550f7501ee010803f02ce152c03d809b0ab21a643da824504ba3ac415b86db0ab2077c1d983b503161a5c3298542848b156412a409b8042059c01f854b00f6091404d895a848b1f2404dc60b090501ee122807b0ab218c434c8995013609742bd85770a36097c39a886e84bf056c1b6424594ee26342f48712835713242be407b926e0dfc49f403f82ce008434086e1007e01ec5428ac70ab22c1450b407b807e00840b381ab023e097c122855900f607065828a1480f71564305807b03810916562860b15ee28120d5c03f0042059c12f81ab0502259c1978244850300840b3803f04be1e3401081ab0c160cbc03d82c309ae149c36281170f3206740a482808587065443f425f950629cc2ac8a8f13c101ee2ac871900f5070658289fa8357255c12f8888807f1a04370847902ce00fc1dc86f3058614bc08f864d035607044e241ab823e15643b681ab160a24aa0d5c5930ab206cc0d5807b00ea11742f68717160a062c4c0879d04ba13443dd82dd05c20d4c1a88405065a1b5c040476d935e254c12e873d8dc62802326c6810dc2265c545894114de09742c9807b035617b4228867505c21eec343807707f2125a161c6f302ce1a04370803f077215643b682c30fbe226a161c1670d021b8401f83b90de61db42ac873d0586193411c88268c9b13a42c98559035601ec2f68717160a062c326834b09a22602161c5590d021b8416187df104d0b0e2ac86810dc20a5c41284d70a4e18a4362811702460fe420387bb058609744e14825910a1f7e10985230af11db643889971516250412e87bb07f218a446a8a6e8de71a043708ef307220d640b3803f077215643798b0514021c5c0c5896d01fe239442746f38d021b847798167007e0ee42ac8a6f06b20e3c77c897b06e90ee64ae8acd032626d412e86e31415064e3ef868106b20e3c1ba83770df60ee456584a915e213841c185a107ed00fe01f81930ab21bcc3b687b5960a24a23b6c69903251bce0c985590a9600fc0b3832f160a1a64122811f0cb61c5c0c5897f04ba3ac417182b700ee1ed2122c55916262c1439e876d0de61c5c0c5824501fe2394426476d89ae149c31486c5022e048c20382c30eda2262379c19511051a662ac85930c161a643798692832700fc0b3819312b6182c57b89228fd7147c3f3c1070841064e2a5803f02ce064c3e4c91f1365064e3058f2d15ee1f2c12e897680cb135c29386290d8a045c0328123080e1e644758029033a094c14081df032619ea2a5c03f02ce0e44779854b0ab21f243f387eb047220923f5c03f1de6059c1c8854b0f9223443f3c7e712a11f261c88359060a081410987eb0f921c5a3f5c559160a210a2a5c54b0fce256a2a5c7eb060a084c2a5888a8fd71f9c553403f8f36059c01f893b127e22ec48e403f807e059c3f588b71212265446a886e9213059c01f87eb116e23462c9860b00f7156434c87170be60ed403d48bb8ab22a3a45bc7e7132a29b412e862907f22cd2451c10706d900fe77981670fd61564451803f10de147c783403f9de6059c3f585591146182c01f869891471f9c53647eb94ee1f9e305878a8fb30e3c33d47cb88a20cbc17180770f760fe424947b5876607541a58a2e8f33135c314806502461e643da47c983160ecc0e982b700ee185a3cdc52f0e6b0e4c33d445584b21152325c60b0e51134612e84d0848b07443dc80b303e63bba0b3c1a50e6a192c26f85690ace085c3da8b5708e20d641b0801b07ce09145b68629015204bc049852f03a6059c28a4735834a192c26f85690aae085c39e846b0f6a23ac04582450f361cd40e947b58d0222ec221479b8236022c0ea4799880e23aa3c6c76d10451c7638e88888e1f0d64092870e8f17132c2f4863a8edb132c38e47298b2617ca389c93b00d629ca326c64d08851c2600c8023025d1af60838b5a8d171794389463f928e2e344f9461b898a0ffc24087bb08a2097449c893b034a23422f5c51d08022caa2cfc86713ba1576083892e890f0d641758455871e3b521f9c0ff0fb10a062898515096e15aa088c1d103a6011c097409b95161324530402180420694394811100420d640d2845507660c6c325809b0799097e197819484ab2c144bf42398a3e22da057c4b308e5025613c85ba807f1c5c0c583b508a9008601f87290d020a0433e83350042102404a80af1376263c4d389170f1626c44de823911d6062c2c484510fcd02be140867d0d020cd40108409012a00fc3948255122626b44d780af13150956140867d0d020cd40108409012a0fe401f825f136624544da898d015f132c2cf40958bfe09541ac8095076607e40d080af0aba1aaa057c26f015d0a061f9803f090e0a044ce448787e600fc24382811335121e1f9803f050226242ac8b0512e50fce01f872908f20d14140c35905021ca45b7819d0342296c1f984870abb007c0574487882e3b042dd43f389c20fca057c029135202bc1e6809487e71a0452d866a85030484140837886d70e3c33b4345868a26ec4d389b107fa2cac28d868f1dfa) (ReplayFast.packedGroup 6 0x19aa49fc3b7073d24de16c82d71a7524ae12c82f0866f10ec19b492589f2106a355c5ff0d55247e3828494923b009c0128362922b09c408e49138bfa1bfa37cc2f705f21be459147d9804a139410b87d90421069e0d382c71641069e01481a712592446414884302121ffa486c0db05f1242612c8fe4920303540eb48fb858e0eca472c25d1fc923463718846916f09d4459c6010b711bd625d86f486df0ecc1b78361025d007e013801f00322c8244fc45507ce004244cc04f09f5207630585f28e1f180438747f191321fc440e489d8bfe16fa44cc1bb1039220e03980711b3d209e51383c313c5209634e85310ce9207667681b519c11fc60dc8d888fcb0c8c31547e3960e057c0a98d6c8fbf03cc094446381ca065a0b5c16b08c51f660fd81a88fa701cc0388cde8707009c012836307051f2e30085b68f93035c0f882308aeb15d448047b98f7207c40e847b5808204ba3cec0d704611e6625784a30aed0f8634382f2871717f41794139871604e402c83e08f1b3dfc064477f80a20a0a3b6c38f04f20dd42eec6670cee1a1c2dc43878b4210942ee4139870e0e2c0f481388e9b19fc37f47378cd2144a1eec2b707b91cd602284be8e47014424344ef83d60322238c01b08e1039e07380df09dd1c760a7814d18d505f60a6817c8907155c241453b811a14ea2edc6010bb51c66300889e88bb1a0422e4713933e0f6a387c27516891c1e027841687b30cbc1ec46f5862e1fc2311c0b3016a18aa19fc33f0c4619222fac8eb0052044c0d084e30be91bce2ce840b0b6d000e060800286ff003c1bf4413882623ea36bc3bb107d1b2e2fc85b90cbe1b2a35cce591c9210ec64246999ec607cc0fc81d28d1f02a437b465b83de06c2326c04f025d18fe01481a11259186e27083f68beb050c07e45eb83e619422cccb0318c62c24624454b83e63c3411845438bf216e2292ce5b1cba1a4471e432983460ca2192c0510b6d00e601c832489a30d641bb44ab83ee03d40a4423f847e074c0eb845d01de400c0278011090f0f9c0144483894e12aa22ec027004619fc0d88f41016a115686b801088a712dc10143898cde0e22202c4e7034610143738216880b0844111847103463b4a1f9c19f04450f7e1dd834f073d0f36219844d18fd0ef62dc866706e9045608a802887730d6c1ae802886a30d443dc439187761a5a1bfc4dd0052045c27e4379811a125208ec11d06f50d4e50f83c313b503ce07880f30cd5089605580b50461087e112821e86a307d40e84345869e0d344e7432d81de074a194c4e704450c564b883c313050b8626289a285870f94131c51508c61442126c00f11d5091605480a70799085615983af0559071618a83cc83831ccc00940af815e22ca0c9c4250bad059e33580b18b420932032c2630de900fe13482770051008633787068027019401f8021141a004c555870f136e0d340cc83688027019401f802101622a6c4af8a7b159e1f943f181b3072a059c55f84570da2134c292818b090e26dc1a686e306d20b545938012816300fc0108065141a019401f802114f61a043708ad10d8e2b3a032c03f00ca258405886b9137502c6032803f0722224453f80b1153a059c56081931de62aba0c9c4d308062cac278815b1476283a058c065007e1a043708ad5141e29fc1df877e80cb02c40328167007e00840c981c112aa251422b8f2d0502182c34d8962838318a41fc82810d361eec12e89b1133a1a3c4de4193832625544a283bd12961a3c5958b9112c5064e0c981c107be091412e89b0838326745c689ec832707044d340b180ca059c01f83911de602c44aa89451042252c29085f4816302c40c9824510ea10042908b2a832702c45338a8d13f2115c1df858d07aa0b5444e40b194e21f543e98a93140607144438aa5171619bc34b845314760f54065820706520e12032c6810dc200fc19680b1007e1a043708065137a097434086e10e6d0196058868102ce00fc03282c30b26064c10a82e08327299c4ef8193131d02c60b3803f01610cb649e89630c162bdc49240b19de60d6434086e101620cb455884d3071e0ddc1f9867a865b11542f488e885c31f2c52640b18d021b845388ac30c1602c2161c9b104ab2e34501421584ba1b1c4bc41c5877e280a0e0c94b171a27e20ccc0ff00f5064e26981988137062c0e8407b8a4e1b1201fc02102ce00fc03d809b032615640e2874d038107162ac8b0513dd064e4ab8ac5152a1c8c56384c516fe1c7204dca8314ba1d34539407b807e059c03d809b0326071410a874d04aa1a6c2f582810cb509562ac8b051439085610a863f134108562ac821512921f7c77e852f103908562ac82150d360a0412a825d00d61eec33a851b087e15da12ac5eb0b31085658289f4838b00fc03d81930ab207143a685eb098a29b42bb811f0a4621ba0e2ca630d360a042f58a568327026c03d803f02ce064c12a821512ba1a6c0e28ba7103d08560b3809b0f92059c01f807b0136064c12a83b90d360a045d382148503149c33a4215842a0f7c12e834484ab250c4cd825d0dc627aa0c9c98d14b229dc49d825d07be186a04dc03f0722026c0c98ef30ab20a0412a874d050a220a12ac2130ab20952140c2810bd621ca140c21304ab15e428d87d8848b115c5c54193813601ec0b3819302ce28240b3803f00f6)) (q (ReplayFast.packedGroup 6 0x253c1564a2985620ab4022894f81b212fa3dcc4ab0f7113de0fc894e801f003c27b46b1801e1ac22c3c00f0b0d26660078998917b003c45e41a9801e06a24bdc00f12f52656007899486f3003c1bc48ed801e23b2058c00f0161059e00781668fd3003c3f44723801e1c8a0d3c00f034d0d5e00783568deb003c37a463f801e18fa2fac00f0be9087e007821e890f003c24343b9801e0ee201fc00f007d24b6007892c8d57003c3554a27801e2b82397c00f0e5d0c660078318944b003c76040b9801e02e226ec00f09b925fe4bf81c09433062c15b83a493e7097415c409b813640624f8c603011a0bda36ace8d1d0614f46d440d581aa0d2235ac64709562b8a2ddc00f0b7500a600786d50d6a0b1c01449ef83de071c11549ed880e13ea08ac00f024204521dec023058e196a13ec27d0c020ef24f5cc63190e15cc64149e5820e107a4f0c08d0dad274e09284ff0cd20dda4e4c6090c750b2e02782ca922b06046568b431d3106060c08915194518ce26284cb146d0d561aa834f12f117b673b8e6b0bda386227bc0f309ee2662067c6330c7238e2060c0c11a1e033c68440c18182030c71449c59e4a11524dfc6c51377106c20b85ff1689251e2168946936f3a2c74d84291d49240e037807519cd00a627384e50051161e33289028ac71a742b18586884f109c09885bc8efb1df456a49b389be144a49bc53b1026042441e48eb926e002a0d7cea70c6a38ca0d4c3c711d61942056c1a9035e02b43ec83b8936307ec2598f09004a435a4d6c603093126ae4d585230a42269a4d5c8350a3a20c2495c40114a119e60b8822e80ef01dc495424f849e19e245ec26704e600a2127c3bb1179090e1278363048522f61e188bc87970f2c43d8109106525be1df83bb12dd240e07e80b087430edc1d048df9a6e1c746af430786160c1c6f7489191be29fc4818209112126a64498871041a204a4d2c1b50bc1268e284853f0c8d25261dd9018835f03e40d74915886625223ecc46b0fb110160118404847f1a0411f400383ca000a3e4c17f06710e361c6891482df05bc3e4499d896a1072048c1cd01211f4e03787d283ef07dc79046ff95ea1bfa202c0170809018603082b29333013477d43c1891601b4376811f078126560fc872e8e3f030438f807e8e8f1d1c723497b8246045c05848df92f6082c10988de92f72cec43742518a4e05ac128483b8bce26723edc83b0d36271439989bb099626544bd87da90771ccc4dd8995174e266441d49a192fe004a3edc67b0fb62652123c24701411f6e39989bb0fb60e4c77a883a933f2d1414c86e89333084c4cc409b81fe026a4cec6110c7514d629a83931dc1266e348863a93331f6c1eb497f8c062ba24bdc51b0a5e15f4109883a8b7709ac2dd49739b8635bc0a98c8a87e715a41f949538b460b42492c6110581247627c895291eb013c49242d591ea0b5466b40db81b608c2254c91d0951259e28a80ed04c5258e6db8d6502a631ba0b5c4d70d8a13ec0278419004a0f94288816b0a292586264864092bf15c41eb42b9857216ba4aec4bb0c55256e20083ff1521255e081810711ad254e0278b29083523d603b82d51ac20b6c6b348ed8046009c5b586ab083522d602783fa86e70dcc39c4881916a22040828109107122064408103135522e60e9804703a10126026804903a90246069804701211fa61dc84550cd51f8e01382ce8b770d5c2dd4711899218ea375c40f09fd064e2d081928daf180c17c46c18bfa193a356c105020e22c229dc53b020a041c45c453b91ea040c4d743cb879623b408189a48797041408388ae86f312cc3f4433d9ad60bbe6a3814f19050b6622b85448583178c31d42418fc60b620f4c5290d89065e1fc84510a7502960528f030e4612520c1c6030025031e3018378801b032c00640318dae0efc1e18850800f1284061847d0a7a065c3758f6900621b0416080070101002e668800b030630fa006c3031f55002e1e58ccb001a33440058cb30866331c28584491999002e668800b0866331a005c00b196e077417f805b19a218e4063895312ae33340f487110d5a0bbc6618cc1067a0a9c6698241197107a625081e892af1124668495380ea33240388cb500e632f404f82ff018e1c142e080090aca330a380c31304591a9e07c80fb048500360068cba8ac314dc23b44cd844e0b42121c5d30cd509060058cb7097209042e0820307ca1332120c2ff0196077411b82410e023cbc1218507199e1284579857300ea332477185370ac11336662843f19a10a1e1c08286851f094c16840c78196031c65b800b187d07a62838cce83071134665400d85423302005c00b03060114266400b998a334421f8cca801307a402c838100123eac3538ffb001a0a3a004c00900162bea0c1c18319810f2e65f82a919810cf631a85c5067a01cc038800b197a32d41e583a9063642c219ec2ff00b60cf478e823504760b4c7728cbc8fe302140eb41b78fe206da4a8c95113c20f0c5124951877e0eec4e84827904e0efc1dd89d291e3140c335406180c20ad216ccdc118c6055c6ac42d793be0f0c51142d585ae0b6416a8cd885af335416b8d628263013c09848b5901e23c408388b48daf1b5c420494d8426210a4a5c3bb077e273a0d4c0f90351252621a8b5e928f10fc74a49458032009c20d494389ae) (q (ReplayFast.packedGroup 6 0x1db401f8277051e046401f89d305d60dd413c80970b42175a175c669152d0a3e08c83f50bae1db401f83e713a6025a056c28f015d025e1e38061015a025c72f843f1ccd02b673480ad1ce104761bd811d12cd046601f81211dfe04642128054835f0fb40904119878e06bc08c80110dc20baa176c4f309d613b2175c03f024206bc08c805506d61a1c248802507d20fac55480b70f361d4a08cc1af1dfe00fc090846b023201520d7ceff0eda06bc01f82770242186c02a42779de61052137c0a9015618b2134c29b079906be5768eff0a820152099c1af086e04cc74484311cfd06be4db89471d0a10cc73d4133887a10ac74c412786a60eec1df89ca807f00fc33d41198b423b8c0d740af856a1c04158406192a2209c4398060807f14bc01f40ad8852398a04bc433085a398201fc05f007d01862c885ad079e10044ae89e9076e295a01fc03f04e2018438686630cd20d6414783f680fb142c3a34061807e1c3433182710cd20d64147835b1456049c08c806106b60ecc38e4061807e28ac386835b0232049c33182710cd20d6414784f90e1a0d6c13886eb0e3900fe01f806106b20baa030c67b007e3bfc3b6845b06f60ddc12c827706ba0ee40308a1700da0364053828d0cee268c0c981330d0e01f424c826f092901f611783c7122a1a2c2c988271192242a030c27707720d74333866904d23bfc03e80ad0fb2025c04782ed01520a340304097845e02bc04b8598815f0f1c1178031149e2324408880113ce1ffa04bceff029202cc3118a8d00c3064c030407d8eda3bfc1e38415012e02bc03e445b807e3bfc3b683c710ea285c036804101b202ac22d868504b20dc452f88b50cee163c3438499122a268e1e3822f0b8e25a44a88a551b9524562d785e912b616c243ac03f07ee09dc3b6891487ef26944ea42c38d0e126201fceff007e09a413b8a950a4e0094134827709ba0b0a01fc375148219a41ad803f07ee0b0e16184fa87ef0dd41ad8a41007e0dec09383f7142e0a341ad8193015208b415643f786ea0d6c5208875007d02be4d1850b015e0fda43ac37b06ea0d6c093871d09f21baa147ca1700da0364054828e90e7209c2f2895080fb08bc2cc803110ea3984689887300f92a3605980a7069129566de86391b891c7638e82ac8fb31f642a84a4f902e20644108a55103d285e1d784bf00820dea147c28f05e125a64b48a4f142d21ce4ad8a8d07fe1004265833d10e52a7655a83fd15412a361ff84011519293e5278ada922b04ac012841b13a91a1633f86850022227c48a4a9988a6080c54c85128dd710943a344759aae1bac65740af815e009423a4a9b8a7a329a46fc8df02b2054c69441678e86059c2a84a99816a0eb243cc0250835119e0fa900c824b0494233471d8e020ad235cc71d18ad18de31b86b890eb21e444984c710e9292e5258c6e952b0ee454a4879898a132c43c4a919bfa055c6b24a4b9bee10d46fd4a13809e106a48ac49908e509be39183e704de106a19bc337122925962f385e9142625944f38a4a93ab2754548844d087e31f2548cc89088239121e6c3cd15311d1e3a38a911672320a233c40708cd18de59f8c83086231fa067c0cf1d5e38dc31b8ea49533322472a84351c992a5e33383f6952b04641bb4a939f3625aa548cb19085231f24eace551906111c72149a595220dea4a4c4cb16991e66200865789da195c2d6471193c227c4188828e8c8325244d282be84cb132438881ab13aa19043cc830303c23d32099c2650265241631f89050aa129864768a250d55119e2338376810719fc04149438b36250a517c7ef12af172c3b849378412223a398c73112ae2192482c1a109ee06a2243c6cf090e031a481cadb167a2b5a470c9370a762212458c6fd0711123e5d1848e911f238410989048b8f22c444785c714f5119e334846691ff1a0451745638a56158a202c025080923b62ce8a60861701c448140a5810e02920f3c01911d900261858008800f079c00346ffa1ae1bfa458c8dd101a084c47f448f891e22c2548c04f08b50cee17c833b05ed28b64f889e106770cec1684a2788020ffc439495d88020ffc51646eb829e360a01fc119007e0dea131c025084a098a1d9c4250765119e1ad81190dd60ee2175c2eb1da906be2338aa8819f033c0d742578522095a3a9c62312ba1d4a30dc5a10c35095e163825693a321241df886a92bf06842a841739fca1b8c4e8413382660dda090c12104ee09a40b943f387e6137c194875284c7138413143b38cd20d74131412186ea0dec09083b882e704541dc837681fb068431f81d50766074407e80850b0a05cc513491b960a0efc4af43c58b36246a19bc337078a2d8464843cd879a320c21d8e46951f0aec27686570be5293e4f38a4e94ff02c42ec4a618812246252fc0f302551aae2ff86aa84f709ec135855094bb2d14455827b0aa1296e7718507065107e60fc901a8d5716fc20486aa8b4b169407946c186861b0203ec80d10ee01f441143f389be0fca08cc127023119966b581531905174e33285d30a31226644c84fc80a301445b444d1840202e208cc1190aa1059e270816685d709dc17584d101de04aa52cc60b0e21242648489e094ab0f0c010462f8aae18ba526c5fb0c9d28de12982ce945f2c34009494f86c2098a190c0a9064212fc15742ad8562) (ReplayFast.packedGroup 6 0x109a02ec05d00ff37f406c8dfa80f30e746b2405d9bf613e46fa80bb08821f2463740079bf60794003814b00da001c0508db7029602ec637805d00fe34f40e68137152201e404883ed096208ac0f787f881233dc404e809080ff01fc637405d800e02846db80bb00ba34f403fc14f02ba0e9c6b2405d87ca052c0e68f71045607c454884f9142609f40964007814236dc0a58bb5094637d402e8d65000e02d40f9807f18de2a440a78d3d009e13e40f283e51426080c281859b0fd203cc2dd41e5949601fe2518df5029602ec39a400780ba35940508db7000e37f4548815118de05ec69e4007894637d410a805d1aca016467a80c3014236dc0a580bb176a0c3c637814f1a7a013c0e28df30456036c4f781b30b0216146c786891bfe0394250800707a237e46f783e706220ba449682cc80bb02846db81f1029602ec0a483ad002e34f402e850b1bfa057425f8c6e80bb33d40508db7042a0b240618df700ba02846db81f102960eb469e80350956363c0dc814901ba009400b80230b6a37cc0f283d11bde0c44496807e8b6b025c18c45a381da16ea10ac14b01760852251c43f1c010b2625184a11c061bd46ff40a1859235940a68d3d014231bc05d81550f9237f2164c0a118de052c1648d3d02b637f405d830f1c0237d4285842d1bed0c3e02282ad054a0852164c14b014231bc05d833881430814033815f12c637f42858067040a057c6fe81591a7a258c076814b007e16ec51a407f80de0b2405082d31c0601fc18790628b0710a46fd44bd886a37da1d3c50b1bf902ee6fd80bb05fb37f406cc4491c0102ee6fd80ab176a157c700844d087e31bc6fa80d901a2035c1f285071be233d46db82030a16140c6ff86390ae607846b2805901760c0418182fd1be6380c6f784bd074e160a05dcdfb094201bc05d86af070a11e423e85371d8e37e22c1c3011e1a37ca2afcdfb1bee10cc70044e7888e380223bc44f1c01116e43e820d100d065e2c9819686f30de4063440d80aa3972204ca1903a90df60fa80da848f091c18b837c848f27841238a3c877b23b413d86aa8453168c4d44221844214b438a80ef04ea1aaa110c2210452023430082750e32116c19d8113169d08a6204859d0f9508861108027004a006c2434221807e09d41108023011a180433e833b049a06842764221811a180424a84770cfa088423486cf081a09b4769838d13e20ef40ea422184520884300855f0e06160c194802904da1be223bc0c711da116c112847721ae02340d184e7065207540fa80f10d9e036c33585b513c114ce29989128baf1a044678f0884f308341ed82790f21173e0c3822e89b30f5c1ea8205064e1c5426c89e08b7b1a1c042890d0fe10e2e15b838a8a2f413419389088a23144428b84e3027916ee27c864c8b671ccc4d544f58f46205221cc9931072084c4dc427189ea106a005c00b04e1102e21c8e6687df135c293862909fa102c54c896685bb1e8c38d82dc84ff0e4c1f742618bf20982136c27f04da15422d7c1d703a603bc3da45a3911e082c2d145ad8c1639da2d1c9371501168600982cc8b2b3204643853d18b1161e19986448a83156434945338cbe22da278c6090b2a13cc31d843109e2194c2e7450181fe2d6a1b8c0f30e7228941b8809484df089413786f70c5913fe42383bf10d110de0eb843703a913b62f5822689d7005c43c446f95e211ba270cd3318d2053c6ae432d80da1ed40bd832c89bb075c0ea81ef0f39136e7b18f5105e9126616388ca892312cc2b5445b8e32154413f86aa886f07bc06d438f871e1b3a215c6150d251046265883a881f0f9413d419795ca065c2f8400b801623ac16d8d3e87ef048c16584fe87eb0d7c1bf840f024614021f7c5330cf50fae3a887da87970d247648900803f0b1c00f43b991d21f6a1dbc08b0dbd0e3e0468715071e074a1d9cf03097d0e3e077864c871b193424c437d8f86031a04dc09b057d0dee255814906c2089a1bbcb150a310dd612e85ae86d721dc1fe887e84af168c12b4019803216ea030c39300c10d7e26d89ec848700fc1214321862e0c82125c03f0495095e1af825686b706cc1e542b185620c4c764435382ce154433484250a31014e029855081fb09341bf84dd0aa213e407e42eb8cce161a16bc5e90f310a3e2ff8667077210442de4279864e2d9a13bcafd15f109c64758d38835f184431e412592960b5a090cc65029e356a01fc38f007d047614882ae8233237c35c8c4e80c314cc1be403f80be01841ac803f0e1a004a056c1f30f39025e05b8b40812b13843354061807e048477f8027023200fc0308095012e23b405683f9024a0f941f4827104f206bc08e85e90bca2b744b58a5313ce286a138c82704e225420d7c1af12d102b608c8061007e09dc04a83c711da009c04b80ad12d206bc71f40ad93a6009c04b87e3078e09e405684011cc638442f285e915262b7213cc3c71c7d09de01f89d300c223b404a8951024e209c200827190e6294208ec0ad0b661e6412c851b023906be3058a8312062852056c7790f0d025e1388a2c812b04640c9406184ee025c1f883e5012a00fc4e983c7035e00441f780270232018413c8271071a02b213cc3c7059e09e414789690bce259456b428f8bd21794551895b15a6131473042799cc639dc2f68a9d08021e1a13bc425012f))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7441f4113901e2c743ff40d9807e02460958839012220f406c8113050220dc343868312861bcc52e80f100f504ae048883d01b2170408983ef106d03660958837106203644178403012220f420a84c70bd23a22095c82d012220f441483bf09ea20b44148091107a1c3c59e883881b316cc048883d01b220dc2f48137025620d209bc091107a1e2c30587da81b317fc3ed80d90442205409b882b0576024441e860b10622a3c1fc85f3150e173209bc681163e004a06cc091107a1ff43998835098620b2048c8e701b204dc0488836826f1ccc0a140d991ce04dc048c0dd106220d434d80d9012220bc09b82850bf21c0c41940d981b220dc09d813681b31f6c0a388330d3603620a3c83510621564142882f028620dc5a48297107102464188b9107f2024434d814301b220da0a1c8e7027720d4416813b107a20a41df8021011e20ca09dc9ab05ae20c209bc13711ce20c209bcefd105e14ac41b8835026e0a144194137898a100c77e851b0902114432e854e82630e0c402411389ae149c27d83f90bd2044a095c7210a3614c43cc883080ef01dc2e4411395ca1f6a087c5bf0b6e167413d40fd864a16e207ac6150fb5037634f85f90c9e1b2c15182a50276256206cc67f12b103360b685a28193182c0cb40c386ba289414740bf807e260205dc4eb0291028e082810312e902860368339039d027603685ae808f011c07781cb025102465958832811f19fc3704079811a10244f840658a8e2a1a02eca6713f200fc4d3834d077e1e6c1eb88b110f9015e5c78740807b17f43a6403985720ee2003cdfb1c02001c2268c6e800f37ec17e8dfb000e36dc0c884a31be900d61d48f94800f017469e8007017600e40f08dfb017e03342b98cf5013a37d401e8479211606cc10c86f11efe00d403c80dc806b00e40f08dfb0ae6001c06680bf19ea02746fa80bb007a11e484581b304321bc47bf804b0126155c10280351bf2017469e8bb507ca036420c8661162e074408981f701ea093407e826d093100f605f8cf51bf600f402c80571aca31bc036817705f900f601c8dfb0ae6033401a8df9094e078403a805d1a7a001c01e905f07923efc0d981b51b1e019403c808e80cb02746fa8dfb019a00d46fc8039094e078403a805d1a7a001c1f28065011f2bfc6b24065817602fc67a809d1bea012c04782d301ea1fcc29f8551034e0e541d4823520a237ba01ec0bf19ea02746fa804b007237ec2b980cd006a37e425381e100ba001c05d8bb505f602446b280790146380c18183091be237bc050803d0c6206cc2678065043101e605f8cf51bf637dc525843100f201b2051c3e5076212e42e880b908ca142c28687e90cd6051c4df824d04920d8a048c0bf19ea02746fa80391bf615cc06681e1000e02446f880a31efe1bc410c821d036600f418383d4814701740be8d3c81430bec05f8cf501760c246f782e70691024602e8d3d007237ec2b980cd006a37e425380a1099e024439640a180ba34f406f80391bf615cc06681e1000e0cac10e86f11efe028a04ec4a31bf501e60bb8dfc807301e46fe8dff040a11dc6378dfb017e33d46fe805d086201b401c8df680f337fc283855e806b00d46db8079017e33d203ccdfb014237d403c844118de14bc03640359bf602846fa8079088231bc0c2803500da33d201ac0a11bea00d42c18df6806b027403c850b1aca141c6ff84b1014237d402e8d3d006a06e46c78dfb08fe030a03ccdfb1bfa10f403c8df48187128406440bf80ba34f40dd803480ff0b6c18186350e3d01e621880791bed00d601a807e8073143c0c440359bf6030c02e8d3d006a02ec09580391bee10a46fa8191061e02846db81771bf2359423e817d0aaa020201cc0c300ba34f401a80070a0e142c6ff8d65017e037c36c8fcf1e6e00e4040810f1bea11e4274804507a504ae6fd8c6f088237d40618a4b00f2141c6fc8dff0e761afc7bf80bf80ba34f4003850b01b9028603c8dfb07ce37dc02e8d3d017610c45258dfd008a0f040c8830f0a52105c67a8db702ee11e405f8d650d7e02467bf817c80f301e4283807e80f31c141f3805d1a7a001c05d8dff0142363c098809108f2122424580451bf633d425f80350372030c0f4808108361afc52e8f7f028601e2050cb570e0a12c41f3805d08f212242458dfb19ea030c25080c91aca142c05080f50d8a011452e841a819301bc02e8d3d000e02ec06f81eb0e4e032417d86d90d623f3c05f8db6812331bc095805d1a7a00bc0038d8f026211e42458dfb014233d40618d650372024404041318c8e3b1a095c50708ee37f2089c17d1ac903762778d6481b311e423e8417009633d2026c12d0256013476a405d9bf60bf405d805c814337ec637844b074e292a04ec0c31bf502462aa839c80bb1f24637805d09ce37d202ec0bb012201740bf830e80bb31bc6fd805d097902466fe805d1bee10c46fd405d809e01745da839907ca105c23c80911b1e0274050802301ba03c40768d6501b2166c3a140d983c60f9400387050406114c1d88df9016e126c6ff839d0a7a1b647ae83e303360af41ca82d11465028601f8130813b02ec04e8113067231bc700844d1bf5027602e804f07320f942a8840f03cd024602e804f073203bc1ab83e5082e17fc04881cb14ba247a048c04f07320f9420b85ff007e) (ReplayFast.packedGroup 6 0x67c26d807500de091c12681a31a2208fc69141a38cfe244c0148011046a153423581a2849b01c403987ab074a1f6a0d1c67f122608d40d188bd0e2108d6038806f00e60c2c66f899d0d3233ac67186910d1a08d411fc60b043b08743df42358f560e443de40298cfe244c008807100de01cc13e823f0052337c34c823519c500a613e8029047d08d611585ef043b0eec3d640298cfe244c1284011802201ac00885fd0e9a0984124401184a60044046824d043a1efc3e384c5005202161df879e80530214044807100ea01cc6d78d9b1b4a0c6c11a80290966134210ec08d043909f6038827780e6095e3d083a5007e1e1210ec07500e617bc10e42498f6e08fe03880730da604da008c07500e6004434d825704920694046823e84e31efc3d6826d80e201cc369426180e201cc35487b30da61e9212dc0710f821fb416c87d484af004434d825380ea01cc124808d04561aa42f787e084a3069411f414583ee3b1c5ac851908de02d40a2424d80ea01cc124c7ed0d861fba11fc22b046b01c403985ef0f7e1b4c3d6422b80ea01cc260421d8d861f12008c01102621a220c4c8cf165a06c2008c07500de01cc340867f052a004458881891635004614a845d0cfe1a04046821d006a0b4400880b708e5087614a8f2700ea01cc5a58bd1061a26c45eb42198cde0e420c4cb2d031106b60d6829482ff0414048414380de01cc16f4131807e0002091c5cb0eb1042e0858056823f0f9440240d182f612fc06881d2822f045c3418280822f18a408f807b09ae149c4b383e5022e3bcc09183f70aa207944cc825313e204c40bf83ee8247047c26b84ab00f6048c08b81cb038e149c3148515047e0f940f4855113321a1c0a14215832212fc06881d683d709dc27041e99d722c5c12841e58aa2093447d41bb85460bd20dcc36700ad06be00f8012827319a44a740438086226459884fc8097105420d804b0dad028e48880a31182041c45341138cce1bea07bc0f70e85042e15f8136809b03bc11e81c70099040626b89668187116c432408f8d361b02035c681122500f6047885b007a00fc04880c3103201ac42f40c3811e216c01f80910186218441f83430e82181c42f86e30e5209641c540c38272146c29382d710a9023e0478733026e00f42cd80c310a6040443088b710a2042c40c41018186214c3998113026d030e047803d0bfe2d1406188610d363bfc1538b468187030c11088190e66040409b40c3811e0f1442a81390e66146c09b803d1002030c77f885109862182061c5ff168a166c48c83f911da0a9c2bf813f012229840618742811f21740dd866d0e6604dc047854110ad023e0dc885310ba06bc0478860837706ec42e41b990ba06e40ddc61510bd06e642e866d0d9211e442e81af10c206e41e7826110b506e609c852710aa1ccc09b82850a9e215a0d7c733082204da09cc85102722c1441f41398e6604dc2ab855910ae26cc255864682170cbc4b04101807a2294428403d807a040442e85e711ce2182080c10110b600f41e2882510a604dc0858861022706bc42f410b8b8200fc04887490371040608085e910c10406473803d81b220fc399803d10b6217c42a8749069a06ec430869b0bf23bf428d853310320da449a810b02022004371825904b6150c2cb803b0b3a0fe442e81130b0e2cac33884d510ae04e41f985c50d9106ee42f86c710a100f63a4803d10c2178c01f8091037306e4428403d90be215401f80911dfa146c20087bb1656097442b803d103106e60b5883e835f17e40d7874d10ad06be34d84570e4a0a0442a41a787aa3f94193825907ba0bca0cdc5230a4201720cbc14f1af905ae1df86d107ae0cc40b541898cfe175a0c2c3e904e105fe2cd88b282fb078c231402384ce095a00cc023003105b64af844282d70d3457b8b050dc63bac25781e10a91015e4c78979077e19bc02b89bd02931c2c3ed4057931e25e402b8149137a1f6c4bc86c7131d05263ed8149026e245c4bc8355127e263a0a4c8e70026263c02e869b1dfa2e9c28d8091025a08bc24786ad02ca051e27984471a6d04ee12e832f05c60db40dd8304826f04dc5bf814700ba216401f89850aba273a09bca4902da04dc0a3805d027600fc4c2816b126609d42ed870f1bc20fe45228a470726052432184f082d7288c0b6816b035e29120b5c03f130a04ec0a3816b00b905b60a3805d0276179c522803f130a05ae0b68a8707f2107c083816a82db00fc4c2814702da017209bc13b02fa292409b85e7148a1c3c5118933024a1e8a0bec13b04b200fc4c2859707f2051c02e869b0cea2e9c28d8b0f10b104de01f898504b2292409b8a45028e017409d8b4502db1a1c5d389cf0aba216209bc13704b20526523860914462ae431e863b056e24cc26389f1146104de09b814700ba0524290816b8f3621620a4c14700ba234c0848259028e017409d814907f20ff444e8a308293051c279805c828f00fc4c2813b04fe149c42c89cf05021a1c49888ab0de6104c1bf88d2827700fc4c28a430f3604ec42c85a7139e135c2938b8d126224cc469862909fa19ec0b58407022e0a041fa8603011a22f4341814384a60bda09dc79b10b20174290813b1dfa292409285e9078e39d209dc05d0802146c3cd8859007e2c3c4c24137807e2612095c7311151044e089801310ba)) (q (ReplayFast.packedGroup 6 0x40e34d836d174e1cc206ec98b143e037449c874113b6049c30388c681bb3f9412c825d007629a206ac73300b9034e02e88d70336252205bc10711aa2d8c279400f8b6e003c2dc409f93b20172000c00102d502660008264801b0004006409580020e12049c0010a9102160008288803b000400e408380020e5a03cc001051501d6319813680e7132c17040718cee1a1c5a2406f84ba0bb202ac1af0c7d01160bc84aa806b015c1a281b88067145c01e402991ca00f200fc81d0e361c2a008c0ff00f1001607785ba800300fc0008011008a007a000c001000a00a401f87728053007c00080050052172c3bd4029800a007c000807100de14d43a282090051001603780730c2e00141c9873300663bfc3f740338b96007a002c733003e00142e58754800b1ccc01f80050066048c02b4033803e0824038806f0053040c0de401f800a1d6c002803f0eb21d840008757003e1b8c197877100ea01cc12c825d0ed6150c312876e803f001400081430ead0046002807100de1d8400887848003007c0198001005200d402e804580e201bc0cc81c2806b1a8c3ea40338d3a0004038807500e600d4361803301ba19d43f085310b121f4201ac07100ea1f742c485450c5e1f3a019c07100ea183c3eb8589104a1f32014c01f000a1da434e8001000a1d9c0d6807100ea16240f48764803f0004002807100ea007c3528766803f172c000807100ea1a943d940118c261ec2000c001002200a4038807304e2007c2e58256803f01c4039801f0da6020c3db401f810604da008c001002200a42e580750f421ef40df83c3003d004603a80730d860042014c00500e201cc3ae86d30ec100462b187ec800300140d6801100520004019849d0fda04c458f40338bde172c3b14001805200140d6800112261fea000c001006600140d68913035a01d4039858d162e1fd2019c69b0d3a1fba000c00500021a6c4ab400189be00140d6807500e617dc2c7866b06b200043814029802200140d687af0052244c3df40298bde158c3db4011800a06b403a80730dc200443de86c30f7d004600281ad0dc2180c58f8011000a28ba008c005035a180c58f849d0ede172c3f640058e660012004c10700b9001600280130012001403a806f00e600cc1e3827d00521dd43ca83bf1c26344400887ad065e38b418880d4802301d4039869b12b21e9c2c687aa801301c413b803f0012155c008878304321e02008c0090aae189c5828794801301cc0088009006a1e841e38795077e385a01ac0730012004413683c70f2e0f0c70b4029805201c403983a2801300a40048035039600440e4807100e60f1c6dc8d41008a12ac6b4814d0e9e1b4c01e404580e614bc70a8571049100d6008806f00e600a41e38cfa8053007c1df907e803f1e5c1dd87948023002400290250312153451b4009800a00242d082cf016e009c3fc400980e201cc6ce800900e601c46d08691078e364a004c07100e6367425a80090d36366c3f2862b1b260c5c10e8d910c72220a004c005096a1f4c14a807100e6366c12485731b0e034c344848d08e2024a002c045002200d4185806f00ea01cc680801f000a34447868994800b01d401a806f002200246918005031d00260228029003e004401a830b03ee001403a806f1a3e07e468880090a32138c32d8cf11a3a15cc124400980ea01bc18581f719b601cc6808b1b0012244c21740098132027c03a806f0b8217540048cf6808b00a400f8011006a0c2c03a806f00e6340405b80b50c1900d6002801f0052004401a804500de01cc58880550dc2091a02ac07300de1f4c5888144808b007c1e38011000a08d201ac01f00520c7401a8f6303120014008807100de2d4201ac01f0052233a002c011000a07ec0fa81d2800b00a400f8011092201d40378b1b06161cac002866b0ad601bc03a80731a0202dc25d84b712a6348c68b85a90b86348200fc029002200d402a80450922007a022c055016a2b9a00fc011005200d402a801f0a5a07547718651021a2d6200fc035003e0ea40e28a3c803f007c0d08011005200d402a81830d9e121c1db804f008a278421b8ee3072614bc31b40558306125201ac01100de01d40d180731a020b1c18580351a22015401480950aae2dfc12d822b1a3a132404287be812b068c03a806f0022347c0398d01058e0c2c01a8d110756067402a86810052244c10f852f012a17d408d81d70d22348c25c85111a19025604a84230fed0156014811500a908d603780731a0e34143488cfa80ab004402a8235044a075a11ac01100de01d418580731a020ea4688819d0d0200a4489821f80de01d40398d01083a15ac691818f8d22347a02ac1a30d020044185891300ea01bc0398d010752068416383ab00aa18fc020804f188a34542238d2080ab01bc03a80731a02006c04a80b107e216a402a8553031e33da0d1c029022b11cc05a84b30b1500a6008807100de01cc01481a50d9a0c2c0e98cdf058e0b1408a8405043e089408b81a5061601c4039806f19be0b1c1628115007e1b340d2830b03a601c4039806f19be0b1c1628405043e000459486e70345087e10f811b08da3b4a08ac1a503a61b340c1822108d211ac10f8115022e068c0fa80b914263c0a0d1c1a503a61b3419482230e7219a417c8319044d00a601f80290022180c33f8913046a) (ReplayFast.packedGroup 6 0x46c0b18205045204d404e8241020227ac2838c7e835f148c08381a9888e13ca0d2c52315762a24109811b089a1a820abc1c7045d04a6436806b1095047e2ab819e823b08040ce411788b22d1420a4101820210ec2198c828203069464440b582f20182059c3ff14a102166d98ea90a7a3a8203dcc4d1aa2113c6aa40439ad639440ab8155190605ec6df400f80f6003c293827f020218a408f84d70a4e22641af84fb04fe040401f8efd001e010c289846120020eb409480b3014e02d408b837f069212fc7618455010a0472021c52706be135c44c827f02023bf400784b708a619d43418043022e0dfc4bd808505221764190862a8087149c1af882504fe0404229855709ae226401f8efd01fe003c0d780430ba207e410081a883f324b408581f90062093c2918f0483f308bc0fc8dc71b9611246e241f9845206b42d6889083ef329429e8caa801f003c3cd83ee801f1e6c29386750b36098c3438683001e01ea0f4cef50075079619782dc814b062c38b81788093180c16382c502f2089c296804906c202941bc816b826201840b581e483c3059403081858306061405c41b18362393a0efc51f0841072e28280608387289c1b541bf99622a6c63041bd9a1e38a416d8dde837335ac0a68dbe8363394c29e8da2835f01ec14086830fbd06b62e385e90451069e01f8992834b10d472a41a382ca034a0cfc16500c1067629b856a833314dc0d84061844601820c7c21700c106260cf8060830b159c03041838ad201820bcc1a500c105ae272806082cb137c030407f8cfe018201bc03700fd05260b88792816302c41a940b7841a02da0a2c51d05ad04c6194806081ef24bc42440e78436018206cc1a10719034e1088060816f1c4c3c8409b96020182028c051055e0614125409598b614f4649401184b20042042c7770495019606983d304d101860428095013e29e40308a750e6629c42f384cb139229da030c733012a018403286750cf61a1c3418b45150e267c1f2859b01fa22ac14c827b02ce17641cd80f708ce1cda032c0850f36219c3998a710a460254293803b00ca17fc01f80b680cb025403080850f36219c399809f14f229c4265809b0cee149c0328b45054e06345aa409b8a4e166c34386830ce603f45a28a8706e208543dc833c812b0214539809514f22dfc0428867007e02144c6869b050200ec35e808f127502560428a73012a021453985e9007610045728a76812b02140308ef3022e01ec4c685011275021601f8095010a25da04ac03f010a02544da83bf0cde052204ac08516fe036404d8085077e19bc01f878907ae1a5c3688695041e081c181809481372dfc1df80851dea0362042c79b0262026c04282130ada039c12e86e31fca05141828a0a828b018434d88ff139904c604d808504be026c042821301ce0c140984085810a05144128a02828b02140a28825157e027c56186c7158102163998085140505160a2809b01ce09744128b8d06da041c4fb414584aa039e030873301ce045c0428a030e66039c0308117010a27dc3f5809a81cf1ccc4aa809b04be248a04dc09b103e0184073825d1fca04560e0803c81cf222c4448845013e1b1c446409b80c2045c04d820507ae0efc422409b81ce018404d803d022a021442240e78bfa22340008844810b0d341df814504be21ec1c48eeb07aa0f5c58282ff0ab615c40738084828b01742ae8886812b12bc04a414384ba12b2098ca05013e282a030c733007e051403088af00ae08340b5406180c2051409888f702f2230a098c061028604c450188451dfa149c3f589f6826301840a1803f125e239c1ad4061828a050c04f806111f22afc5c08a0480c305140308015118501860a28143026204240308a03002b005403540619de201845a94131828a24bc501849f03163bc415f8369076a04c20a2c143028a0594030886682cb277446c803f126226320a2c14516fe050a0a2c03f131a167c01d4143828600fc0a28a2111b226341a78165057d05ae51d8976828b05140a1816b11861e6c0bcc25f101105ae10685e1170227320a2c03f00ae050c09b8a710c8223da0a1c16b028a00fc02b814312621e6c443416b8286051401f816b170226320b5c34d170224bc0b2c93501fe01ec01d4145828600fc4bb89dd1406282c1068a090bbe3bc41ed8923076a0c9c03b82b71572281c387864b140901de0ef81ed0696062c03b83668287230c01f88af11b2000447e41318696089c4e640c981920702091c201132a06a208dc10702c9038e1dd81a6802b19b42c8801515ee24bc1df838907ae1b44071861f0c3a053404241158d022c7a081c07300ad026e1dd809a80032cf400040dd876e0a0a069c59b0dd20f4c2db404b88f6012a05bc0b7131a0a144c4409f8bf2027c34d867705ca197c19a409f8d361bba049c57d00ad01ae57b8b05095e0efc1a683d507ae1b8c77580cb03c2024a01dc03b14de01ac53586110bce1ccc04f406b8e6601740358a6914da276c337803b14de164c5b9860b117617c42ab8a6508a2153a035c03f0e1e24e4536806b007629bc3cd873310ca004c069406b93b6262c1a68a1f024e0e7a01dc06b007629ac336842b14d901ae34d803b0e6601742ab855914ca2e9c35a403b8e6600fc06e811514d200ec12c806b0026040c4c5411580d624e4009898b04ba))) (q (q (ReplayFast.packedGroup 6 0x64415382a1045e1e747308de31c0a06cc0fa81ef046e00747378da50dca15640be402b8016011c01f80430ada000c016817102de07c4048837b006e352c646815d1cda142c0158e66805b018c0058047007e010c0168069005e00dc04d84d300f2052c28f84ab06f6020451f80a703fe11446eb8ea302b2142c050818080d3000c6a58dc51cde1424736815b012205d464685091cda143c205402d8006155c2ac809b006e00b42ba4063808615b400186790726008601f8005008e010c05580908017011c0218003001600841c984aa8043000c1228149078e0e540318323063e0bec04b81fd0e5e0714010819f0a12143c3288393027100862b68559033a36c46eb8d531c6a382c7138eab03b6032c0da80eb01c2016c11d80691ed21864041400b808600fc023807d015a002c1da83c712ea00840bc400b80060e4c2b68091001608942a5809d02f1002e0488565000607ac05e821300da0a9c15482f1121e002c0a682d4817b147c2be40ad808e00fc021856d000a02f4056407d80fa02f61c9800280fb00fc03e8005008e010c2b680ad812208bc055c0ab1152082c0828d32815700fc02180050122147c2b6848f0af902762b68559023a354c6bf814d029e375c0568caa80fb011c02183c709ee074432882050cd206342bd4047800600fc026804701fe00fc021856d0006052c594812d0a4602041e38245012e05e429c88b902220dbc0918130808f010c03e8523007e01f40a5812d01fe010c0018081013a00dc736802d1ae202ac11e80471b8a16bc0a98c8c815700fc04e8037000601f40a5812d008603fc0408e6d005a35c40d98da503c603940be86e51efe0504337811f0d2d027601f807d029604b402180ff01021c24594863f02f222e4102857c81031ea44ba802f004101f601f8079800601361c98090808b05e40f64043807e01063998056806f25bc18a402f80760efc4ba402d808a14240e5402b9ce210b421d8e6103223232002c0771159000e2428003007e003c0028c8300da017c19684dc800b0014728844f1ca9000e0158dbf000a394401f80030122017c007812d0186351c28e8642800b00dc002802b80be08ba002c0051c8600dc00780031caa111c641806d0466005c01581c3058619da015c10f0d0e19da002c037001e00146a38191190600bc0c88c830366000c0d7850707ca00b468786ed039200aa016c0bd08be00b435982d31f9e020423c841508b2027c15882b4806f017c6df8037007e000c04880051a8e003c72a86770d0e1a6c47081ad0bce22045a282590dc6028a01bc005006e36fc64180c5000a351c0178003035e142c5998d6a806f01b40eb4005801e395401b8bf5000600fc09680050cee1a1c28180411c862a1c22381c319060b0c04583b2808316ec48e80f11199001672a8037007e141c382804101561f2464184470346390c00281b08083080c0078b28806f391c01f8e55020210b40208e4309f216ec09680ef01a100ae0d880e68007000c03c833d007e00dc6df805f001e00ac0e6814b044a2ca40268043190639540d78677088e141c28182030d0e390c03081170ac2125203cc00f00be01e40cd8e5080f3000c641850b035d00de01f80031906057c0ac86651ca2351c066807c805700fc0018c83029608bc0968dbf02b2351a001c03f000600ac0dc8d470296003c04e812c805700ac01f80031b7e052c0038d47001e14ac004806d0416084c0eb812a805700fc0018dbf029639440aa815b1ad6351c003c0ed001e1ed2001c05f029601b40a580d7000600ac25f40039a1e05bc6b5805902961e740f98e3b03ea394c11280d70d1e1ac46d181d9045e06cc0fb800705360a7c72a8ddf1c5203040de80e9006e0c04001871f0d76395c707863100f209bc2ea899d090507de0b78d6b02961e740f98e3b044a035c34786b11b4603940ec81f7075e377a0fbc38106820a1a0f3c05d00121484279407783ce01dc4fd803f03ce00ec04f879b0e6601740518a010bbe248413a860104f1079e06a8b81007502de05b809f16fe21fa05bc79b110901de06a803f016e00ec1068a3b00ed069647081a48277132c2f4899b0af501de01d820d140225d409d864107ae24841ed89cb076a0c9c03b82b70c9627fa05bc03f011e00ec1068a3b12ea24843cd80a3016d071e0b2818c837f10043c7418d8aae156405a4181837e060421981f683030604650401983ce00620c0cc9b0a7a31720b4c55902c9034e2ab85590a321c1406940098012015a09fc181089a10fc2198c90812b04fc0b4843f0319021604281c7012a07e422381f783ee317a0fcce810a7a369a04ac44d087e02520e3c1c7089a10fc64b41c79956111c7434085837e1b542208084835f040459b41a9902e0974424416d82f2089a0b1c16d00ba041c29081630352046a0b1c03f02da017408381a5035e2ca42908205013a071c0b18135020231fc199877d12e5071e0b68a8102a60e2450841af8a42041c01f8d49035e081404e85991892142c21d8d44835f1484083811b02c2019c22682ee834b00fc1178229038d05b601f8523034a17940d7803b156e084c0b6822f0a76071e0968d2e82db19dc34388ab007607e42ee85b90b7e071c2ce8707009e1784110816d147107e612c873c838f00ec2ee85e10dba28e40bc896c835f041c01f8523035e) (ReplayFast.packedGroup 6 0xfc0b989c0804b00fc02182250ff2012a00dc003004e009400d8387032604f4058829d1859012e0d1808500da0752021c00f044a055c59487f90346055c0bd8084802f006429580030032061c2e7868f044a01a4001800f0e1e166c04f8013155218ac28184250bb2115414c8243124e005c4dd402d812a3d1c44f401980060e4c0078003003200fc33a869d045e01a4112868f0d061a1c77e802d039a055c3848b290c56010c33384ed099a06ec19d4043800603cc2ec88bd053a0be2016c6750d3a08bc021868f044a0064034804b009a16f435881d501120bac77e802d052218ac2ec402d8cea1a743478225045e00640348043009601342de86b1046207d40ea808905d600b402a8efd000618ac16885d9053a0f82016c6750d3a08bc00c8089007e089477e802d07ca2aa2016c6750d3a08bc00c8683026612a41f6802d010a05aa026c0030e1e00fc33a869d1dfa0964153829904e6099c0268905004a18ac53f404d882a0164026404b8e1e1a74347822f011a1b3c06383e7009e10dc025404f807e1a74341804f00e627c4594869d0d0601c4097407380060a8c13988bd147a01c602a895301e50066007801880bf1a7408540438d3a01e41174019800619d41c98019005b1a74117806d02f6137200cc0030cea1a7477e839300d208bc01f8683040a0064016805f03363a94654844708763a1474a83e500861ee40cb807a80bf000c1c9807110e100b60018efd0cea1a741c9868f1d92017c0cd802d0a3a13fc41087a310d1017e33a869d044a1a3c77e862b019d006633a869d1dfa017c265805d00ae01cc0cd801880e7132c03e84ff07b2208202fc6750d3a3bf402f807d00e328ec427405f9dfa19d434e805f00e6323c0388a01077e00ea039c0030cea1a74341844d088210d47458e9b07ca010c3dc847480e3046c647806593020efc4cb405f833601d4449401980121082001ceff0005001e0f8800f0175000e00c867b0a160f3400c867b02ee12ac01f8007001e14ac0b7806d039e029c00184cb036e00fc02b805d10161574462401980e6017c038801880bf000c043807300ca19ec297809f00be020403e808b00e60964032800f0076027c01f88a3132d021e03980650cee1a1c007803b00be19ec297809f0a3600fc54383f9000601f40f384cb161e265a03ec869099621c2032c00f00fa019403986770d0e166c2db83f900e2096402f867b007e14bc04384cb0005021e02b81e711a10196039807d00e209ac33b86870b3616dc07e86830e1e027c02f867b0a5e029c0328167077a19a41b080f101f20e6c1e3821506a207543478ec9026214642458003056616542ea844d0a4901f633d8087001e14bc00c8259007e01cc02f809f00fa212c4fe88a312f901f633d851b007e1b8c02b843900fa15f200cc0730cee1a1c00780190cf614bc2df8a29015e08b40548734810f19b4043808b80e6027c30885e70819021e039867b0a5e003c04f805f010e213c5008a11013a08e2043c3bf010e00fc0508056810f027c33d852f001e2c1404e805d0aba224a039c67b0a5e021c77f807300be022c436886910d621c426589248117021c33d851b001e017c77f808b00e602ac449809d160902ae33d8eff010e00fc048851b001e0004045c84910860b5c427408780be3bfc007867b0a36022c04380a300b9021e043821300e619ec28d809d0af1022e04380730cde0efc04580a1813a1a5a045c03f00be003c04540879dfe017c00780730076021c53e8a7b037e2a02043c00f0076017c77f80730142027405580ad02c62a2454289f30b2225044e3808714c502b633d851b1e0d02ae33d851b1e0e029a050c03f132626444cb83eb09960b02045c057001224ba043c00f00e6017c33d803f0c060e3c046868f135a12544a284eb123a0644391822d086e0aaa039c0a11dfe17040438073000613142658a6300d627d2043c00f015619dc3438eff00be19ec01f8003015a14bc04580a9010e3c0c48e84dd079602da045c67b0a5e3bfc01f808b128a1dfc39a8a29123a02dc14983ca811719ec29786770d063bfc161806d011602dc09f83490626140c12582ac816f19dc343803f05660ad414880dc815b19ec04686cf018e0f9c02588f50a5e10da055c0a11dfe017c00184cb014f19ec01f800f0a5e0692039c03f00e6000a050c67b0a5e0282051ca1105ae2832050c00f00be00fc02b8eff0146002405040a380ba00fc02b8b750cf5028643488470002224a04ec16901a5025e05183bf0e6204ac0bf803a8107179449540819512132c53e407d80ae132c4e14079821a1ee203ac4cb0a3a2212034c2450a71018e07d80f90cd501660818fe500e900661358018809b0f1c0268e851cc2049c28e8124809b0f1c0268e6d088a3232026c12708022542021ca13009e26ec2cd80f306e500b606a8043005a002c0018393007615f41098843002a02da021c02d0016000c1c9803b0afa00044a6402d8076000c016891b0085011e03b88ee80870e4c421402d8076084c0f48127077e0086010802b80ee2302010cecd038e15ea00ec077100d002e021803f008e00ac005802f003a00dc2be8577040a155c2ac81650136144c2978020803b000c28f804c801700ac0058047007e010c0018d4b1ae2013402c80df0ada000c0a58151029e05347368c8d1b8a)) (q (ReplayFast.packedGroup 6 0xec5c88018803b1a6c0004007803e001c0078020800f020c007801d000e1ccc0cd401d803e002c3cd801d10d5001e007801f000e008600e803a800f003c0058005003e00743998a7b000e041c338879b1e161a4c4a8855902ca063409688dd045e171c27980251699007e007800b0f36007c4fd88490a42003c005801f000a27ec3cd87e71091007e0008083001e1794003866d00561a6c34a80b3024e25fc4f4401d800e2bda00cc7e7000b001400c879b01221ccc02b8213003e059400e818d006e0f5a00ec733003a00643cd80910472015a00fc00f00321e6c048873300ae084c4d586dc803b003c00c879b01221ccc0178026800b003c00c879b01221ccc02b821313560014117812d003a34dc5d684f2803b003c00c879b01221ccc02b8213012e0f5a00cc0410016264400d8001001e00ec3cd80910a3e002c4c88657001e1a6c00c803b0f36024428f800b132213142f28989034e17ec19f864f0c8a13cc59583470c4204140f080b9031222a200cc00f00761e6c048851f0032243c4b88b4d115207043ed89e713050066000800f00761e6c048873300ae147c00589910036004659580088017027c000400980fe244a000c79b0e6600240008011007e024442783bf113622fc03540018022002401f80910016000440b88470f46177c01880130ffd002e0058011001200fc00c80910002213200cc6010122038c01e80910e1e22dc08981288023003c0058009007e024401d8871002200641a6870f10da24d44018733044221a443185e7003d006600488408023002401f80911082003c40d803b0d6e200c43789e70229002e004803f01220064435800b1036097437188408017002400c8021001600fc0488841003a00f449780111fc90076007801d0012006443580210c06002c046803f10de03242f1886d00061c5406c852c8033008c010800b001200fc0488033001e008c0058021007e180c0468733003a0024340803903a60754001822500d21c245948019006a158424b4039801e180c046809101b21c5426c820513a204ec27f4023803a002401f8091007200f402180010352008a021c823002a205a01cc0911fca00040d440218e66003c01f80090122002c00e80210002210c4248145108d00860d9886b10c61ccc43485e9004100b60a1881a8043003c01d874b0a3a026200fca5910dd0076004803f0122213c44b801510e1002e004803f0016003c00e8091021204b407b801d02122d94399822f0c0a24bc2d58841108e083469b400b8012204c401803f012200043ff4009807e003c010800b003e041c01d87331dea0022010c00f0016007c083803b077e0eec5008733001e041c01d80210011002e0058065005a1ccc02b800b0086147c252402d801e1ccc02b800b0086147c0a5801f012e00dc07f82050426026c02b85591e0e265a005c7330296015c0168205000601a4005899713861cfc2f0809d130e07c41bd400b801e002a016c00f00ae00b4109800b132d00b60078057029600b400f80ff0092011403681cf031600e44d78997014a0e844c34039801e066c01c4049801e066c02b814b094a2382022c057005a007c07f814b0cde1a5c2ab855902ca026c03083c709560482016c7331302003c0164043801e00ba01cc0570996024a01ac00f02da01140bc866906c20b1405a818f0222060c0c2835109662bbc001879d1652080c19b40279dea015a00fc03f001e007c0138733005b015c005c4cb0015009e01f8733003e015c4cb8213147602fa00fc733001e007c01d81df003e24bc4ef401f801e009c10985e1003e1ccc49783650296066c50089d704721b7408d816500ce06340b0857d025a08bc09a844d0231009e00f8733125e284200fc733125e009c016851b0cea0d941b4805f0cb20d2c32a801f141d00b60078733004e108402e4027925e084c2f08021801e084c1b2814b004e147c4e5802b004213242b789e9060a2c4c49089fd00060e3a013c00f042606ac0ca8ef5060a0c9c1da87eb1396248401589e913c228f436e8048803b003c00e4025887e34da011c6db03c9003603b88f2800f001c308800d0c2a2872006c03f0c2a1f6c3038741013e001c30a8a150ebe24a42f28374800f00fc07a800d000d006e00784010075001e011801b0c2a1844303800f00761004545836516fe3bf43a0851b000e13ca011cb8d0037006c006879b10d6003c2ae803a803700343088615013e2a2a006c3bf07aa18745cb805b07120d3449783bf07ae077437e878d001900662d2864c802f01dc4504007921e041c40d4003800600640c380070a5608ba003c0190a56000c0078017003613ac01f80190ce610544d0894506c6061c0c882250d1e00b475c83fb000e07bc1654007800600640c8800f002e1054275803f128a0d8c0118187000e19cc06d8231149a014414685d311e20dda011c003002e003c00c81870ce6146c102855706fa29342bc805d024a3bdc051401b800600640c3801b03ea141c3ce83368037000c01f80170032061c112868f0a360814021801b004a07bc0e486b101b61e744e28337004e068c24980350026068401188bd00a500d601f819900c61a9c2e882af0c92096402c857d0069009e19b8503138a00fc28d85610dfe296c05a8243055e0a3412c85d9006a163c2be84cb004e16c421f8038804f) (q (ReplayFast.packedGroup 4 0xf7c01e400f811e0002003c001011e00240008efd0a36003420080050f3601bc5878005000e01ac40b400d800600040028009000e003c04781c1002201ac12e8fe500190046002800700d60042007c009000a001c035800e80071e6c001400f801e27ea008c00f1241003600789ca8007003c0088005000601dc2008b64800700040088003001200140068017002a1ffa00bc40113ca0012006c00f11c6003401583ff15ee1eec303825d0e82005a008c001001e1e6c575804716ee0012001c79b001e006400887330002001c4838003000a011c5c88aeb101a04b42e38147023500660078011008e00140848b7700010046000800f000a00240088015005500462008efd0a362cac03f86e0801300640048005003a003c3cd87310cea146c00d4009803a004400186750a360074004801912fe00143cd8021003e0014014881a8043003c3cd838e803f003c01d81070037003c01d801b09e50046007803b000e00143cd886d0aba278a004c7330002003c00c803b0802002477e851b0022003c0038a7d000600ec002893d09e615fc59580ff11ca236c04d81368013003c00c803b08020024007801d007600145d389e510c5002600f8009001e0a1401d401f801e006401d84010f36003c01d800513ca00b200cc0190f3621aa00cc001001e) (ReplayFast.packedGroup 1 0x7e002c0028009000600340008efd0a36001c007873300261e6c3f388951046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32909 : (runProg 6 (evenMask 217) (s32909,get4 s32909 0) p32909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h96 h100 h104 h107 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s32909 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4737,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R Z5470 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1726 36),Z6580,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 Z2816 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,Z4863,Z269,Z269⟩,⟨Z910,(R Z5635 u96 96),Z910,Z910⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6842 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7803 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z450,Z5037,Z450,Z450⟩,⟨(R u7 Z1137 7),(R Z6024 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6976,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3503⟩,⟨⟨Z588,(R Z5324 u91 91),Z588,Z588⟩,⟨Z1358,Z6296,Z1358,Z1358⟩,⟨Z2487,(R (R Z7285 u104 104) u116 116),Z2487,Z2487⟩,(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4777,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,(R Z5513 u96 96),Z788,Z788⟩,⟨(R Z1791 u43 43),Z6652,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2857,(R Z7671 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z316 7),Z4927,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1004 84),(R Z5739 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1986 7),Z6866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3318,(R (R Z7835 u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z483,(R Z5212 u91 91),Z483,Z483⟩,⟨(R u71 Z1174 71),Z6092,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2257 36),(R Z7025 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3644⟩,⟨⟨Z631,(R Z5369 u117 117),Z631,Z631⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6364 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),Z7342,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4800 u91 91) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z828 1),Z5563,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1831 36),Z6719,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7741 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4956 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1047,(R Z5819 u117 117),Z1047,Z1047⟩,⟨(R u36 Z2035 36),(R Z6891 u28 28),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3376⟩,⟨⟨(R Z519 u43 43),(R Z5244 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1220 84),Z6168,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7109,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3895⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5405,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1564,Z6436,Z1564,Z1564⟩,⟨Z2613,(R Z7449 u28 28),Z2613,Z2613⟩,Z4527⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),(R (R Z5604 u96 96) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1894,(R Z6777 u116 116),Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R Z7771 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4988 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5960,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6922 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3430⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5294 u117 117),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u121 Z1280 121),Z6232,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2423 u43 43),Z7203,(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R Z4071 u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R Z5437 u91 91) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1677 1),Z6508,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2665 u123 123),(R (R Z7529 u28 28) u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4743,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z770,(R (R Z5484 u91 91) u117 117),Z770,Z770⟩,⟨Z1744,(R Z6596 u116 116),Z1744,Z1744⟩,⟨Z2826,(R Z7616 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z290,Z4877,Z290,Z290⟩,⟨(R Z940 u20 20),(R Z5644 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,(R (R Z6846 u28 28) u116 116),Z1956,Z1956⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R (R Z7810 u104 104) u116 116),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨Z459,(R Z5043 u117 117),Z459,Z459⟩,⟨(R u7 Z1145 7),Z6040,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2222 107),(R Z6982 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3521⟩,⟨⟨Z595,(R Z5341 u96 96),Z595,Z595⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6312 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2503 u110 110),(R Z7297 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z4281⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4784 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z799,(R (R Z5517 u96 96) u117 117),Z799,Z799⟩,⟨(R u36 Z1819 36),(R Z6668 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2874 u117 117),(R (R Z7692 u28 28) u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4939 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1013 84),Z5765,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1993 7),(R Z6874 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,(R (R Z7846 u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z487,(R (R Z5218 u91 91) u117 117),Z487,Z487⟩,⟨Z1184,Z6108,Z1184,Z1184⟩,⟨(R u107 Z2272 107),(R Z7051 u116 116),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3670⟩,⟨⟨(R Z646 u69 69),Z5376,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1487,Z6380,Z1487,Z1487⟩,⟨Z2564,(R Z7375 u116 116),Z2564,Z2564⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4807 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),Z5569,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1835 36),(R Z6738 u28 28),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7750 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4961 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1070 u69 69),(R Z5828 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2044,Z6895,Z2044,Z2044⟩,Z3385⟩,⟨⟨(R Z540 u91 91),Z5265,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1232 u96 96),Z6184,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2334,(R Z7133 u28 28),Z2334,Z2334⟩,Z3995⟩,⟨⟨Z680,(R Z5420 u91 91),Z680,Z680⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z6452,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2626,Z7458,Z2626,Z2626⟩,Z4562⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4831 u96 96),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z892 84),(R Z5611 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1899,(R Z6788 u104 104),Z1899,Z1899⟩,⟨(R u121 Z2963 121),(R Z7780 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z404 1),Z5007,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1106,Z5976,Z1106,Z1106⟩,⟨Z2136,Z6929,Z2136,Z2136⟩,Z3447⟩,⟨⟨Z574,Z5300,Z574,Z574⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6248,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2440 107),Z7229,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4095⟩,⟨⟨(R u7 Z722 7),(R Z5454 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6524,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u36 Z2678 36),(R Z7547 u104 104),(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4747 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z776,(R Z5491 u91 91),Z776,Z776⟩,⟨Z1757,Z6616,Z1757,Z1757⟩,⟨(R u63 Z2830 63),Z7652,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4885 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z947 84),Z5714,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6856,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u63 Z3231 63),Z7820,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z465,Z5197,Z465,Z465⟩,⟨(R u71 Z1158 71),Z6056,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u107 Z2236 107) u123 123),Z7003,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3546⟩,⟨⟨Z615,(R Z5346 u96 96),Z615,Z615⟩,⟨(R u124 Z1436 124),Z6328,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u57 Z2509 57),Z7332,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4303⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z809 u96 96),Z5535,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1823 36),(R (R Z6684 u104 104) u116 116),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2878,(R Z7716 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z329 71),Z4945,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5771,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2016 71),(R Z6881 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3351⟩,⟨⟨Z491,Z5227,Z491,Z491⟩,⟨Z1202,Z6124,Z1202,Z1202⟩,⟨(R u124 Z2280 124),Z7073,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3752⟩,⟨⟨(R Z651 u69 69),Z5390,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1497 u94 94),Z6404,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7389 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4813 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R Z5577 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z6754 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R (R Z7759 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4971,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5840,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2083,(R Z6899 u116 116),Z2083,Z2083⟩,Z3412⟩,⟨⟨Z550,(R Z5273 u117 117),Z550,Z550⟩,⟨(R u57 Z1244 57),Z6200,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2344 u110 110),(R Z7163 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z4010⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5425 u91 91),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1614,Z6472,Z1614,Z1614⟩,⟨Z2651,(R Z7469 u104 104),Z2651,Z2651⟩,Z4579⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4835 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z901 84),(R Z5625 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6811,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z3033 57),(R (R Z7789 u104 104) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),Z5016,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1123 u94 94),(R Z5992 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6940,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨Z578,(R (R Z5314 u91 91) u96 96),Z578,Z578⟩,⟨Z1322,Z6264,Z1322,Z1322⟩,⟨Z2461,(R Z7260 u104 104),Z2461,Z2461⟩,Z4111⟩,⟨⟨(R u71 Z736 71),(R Z5459 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R Z6544 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7578 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4770,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R (R Z5499 u91 91) u117 117),Z780,Z780⟩,⟨(R Z1761 u100 100),(R Z6636 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2839 63),(R Z7658 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4894 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z998 84),Z5729,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6861 u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z7825 u104 104) u116 116),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z476,Z5202,Z476,Z476⟩,⟨(R u71 Z1167 71),Z6076,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7017 u104 104),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3609⟩,⟨⟨Z623,Z5363,Z623,Z623⟩,⟨Z1459,Z6348,Z1459,Z1459⟩,⟨(R u57 Z2525 57),Z7337,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z5548,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1827 36),(R Z6704 u116 116),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2897,Z7729,Z2897,Z2897⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4949,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1025,(R Z5779 u117 117),Z1025,Z1025⟩,⟨(R u71 Z2022 71),Z6887,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3357⟩,⟨⟨(R Z515 u43 43),(R Z5237 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1207 u20 20),Z6144,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2306,Z7083,Z2306,Z2306⟩,Z3823⟩,⟨⟨Z657,Z5398,Z657,Z657⟩,⟨Z1555,Z6420,Z1555,Z1555⟩,⟨(R (R Z2608 u116 116) u122 122),Z7425,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4819,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,(R Z5600 u96 96),Z864,Z864⟩,⟨Z1883,(R Z6769 u28 28),Z1883,Z1883⟩,⟨(R u57 Z2946 57),(R (R Z7764 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4983 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1082,Z5854,Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z6906,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3424⟩,⟨⟨Z557,Z5287,Z557,Z557⟩,⟨(R u121 Z1268 121),(R Z6216 u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2404 63),(R Z7192 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4059⟩,⟨⟨Z705,(R (R Z5432 u91 91) u96 96),Z705,Z705⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6488 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z7481 u104 104) u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4630⟩⟩,⟨⟨⟨Z259,Z4856,Z259,Z259⟩,⟨(R u84 Z905 84),(R Z5629 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1924,Z6832,Z1924,Z1924⟩,⟨(R u124 (R (R Z3120 u122 122) u123 123) 124),(R Z7798 u104 104),(R u124 (R (R Z3120 u122 122) u123 123) 124),(R u124 (R (R Z3120 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z430 65),Z5030,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1128 u94 94),Z6008,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,(R Z6972 u28 28),Z2177,Z2177⟩,Z3491⟩,⟨⟨Z582,(R Z5320 u91 91),Z582,Z582⟩,⟨(R (R Z1339 u94 94) u122 122),Z6280,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7275,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4215⟩,⟨⟨(R u71 Z745 71),(R Z5466 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z6560 u28 28),Z1712,Z1712⟩,⟨(R u126 Z2809 126),(R Z7591 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4738 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z754,(R Z5481 u91 91),Z754,Z754⟩,⟨Z1729,(R Z6584 u104 104),Z1729,Z1729⟩,⟨(R u126 Z2818 126),(R Z7596 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,(R Z4864 u117 117),Z270,Z270⟩,⟨Z915,(R (R Z5639 u96 96) u117 117),Z915,Z915⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z6843 u28 28) u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3195 126),(R Z7806 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z452,(R Z5038 u117 117),Z452,Z452⟩,⟨(R u7 Z1139 7),Z6028,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2217 107),(R Z6977 u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3505⟩,⟨⟨Z589,(R Z5327 u96 96),Z589,Z589⟩,⟨Z1359,Z6300,Z1359,Z1359⟩,⟨Z2490,(R Z7288 u116 116),Z2490,Z2490⟩,Z4259⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z791,(R Z5514 u96 96),Z791,Z791⟩,⟨(R u107 Z1802 107),(R Z6656 u104 104),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2858,(R Z7673 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z317 7),Z4931,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1007 84),Z5744,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1987 7),(R Z6867 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3319,(R Z7843 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z484,(R Z5214 u91 91),Z484,Z484⟩,⟨(R u71 Z1175 71),(R Z6096 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2260 36),Z7026,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3645⟩,⟨⟨Z632,Z5370,Z632,Z632⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6368,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4390⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4803 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z830 1),Z5566,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1832 36),Z6724,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2908,(R (R Z7743 u28 28) u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z338 7),(R Z4958 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1049,Z5820,Z1049,Z1049⟩,⟨(R u36 Z2036 36),Z6892,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3378⟩,⟨⟨(R u107 Z523 107),Z5260,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1221 84),Z6172,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7112,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3947⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5409,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1566 63),Z6440,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2619,(R Z7452 u28 28),Z2619,Z2619⟩,Z4531⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4827 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),(R Z5605 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1895,(R Z6783 u28 28),Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R Z7774 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z396 1),Z5002,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5964,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6923,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3443⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z5295,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R Z1282 u91 91),Z6236,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 Z2428 107),Z7204,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4079⟩,⟨⟨(R u7 Z716 7),(R (R Z5438 u91 91) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1678 1),Z6512,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2667,(R Z7534 u104 104),Z2667,Z2667⟩,Z4649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4744,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,(R Z5485 u91 91),Z771,Z771⟩,⟨Z1746,Z6600,Z1746,Z1746⟩,⟨(R u63 Z2827 63),(R Z7624 u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z291,(R Z4879 u117 117),Z291,Z291⟩,⟨(R Z941 u20 20),(R (R Z5647 u96 96) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,(R Z6847 u28 28),Z1957,Z1957⟩,⟨(R u63 Z3228 63),(R Z7813 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z460,(R Z5047 u117 117),Z460,Z460⟩,⟨(R u7 Z1146 7),Z6044,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2224 107),Z6986,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3522⟩,⟨⟨Z599,(R Z5342 u96 96),Z599,Z599⟩,⟨(R (R Z1365 u28 28) u155 155),Z6316,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2504 u104 104) u110 110),Z7298,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z4286⟩⟩,⟨⟨⟨Z35,Z4785,Z35,Z35⟩,⟨(R Z805 u96 96),(R Z5518 u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1820 36),Z6672,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7698,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4941,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1017 84),Z5768,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1995 7),(R Z6875 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,(R Z7847 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z488,(R Z5219 u91 91),Z488,Z488⟩,⟨Z1191,Z6112,Z1191,Z1191⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7058 u28 28),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3689⟩,⟨⟨(R Z647 u69 69),Z5377,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1490,(R Z6384 u104 104),Z1490,Z1490⟩,⟨Z2576,(R Z7378 u104 104),Z2576,Z2576⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4808 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),Z5572,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1836 36),Z6741,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2928 u104 104),(R Z7751 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4962 u91 91) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5829,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u36 Z2047 36),(R Z6896 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3386⟩,⟨⟨Z546,Z5270,Z546,Z546⟩,⟨Z1235,Z6188,Z1235,Z1235⟩,⟨Z2336,(R Z7140 u104 104),Z2336,Z2336⟩,(R Z3997 u96 96)⟩,⟨⟨Z683,(R Z5421 u91 91),Z683,Z683⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6456 u28 28),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2631,(R Z7459 u116 116),Z2631,Z2631⟩,Z4563⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4832 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z894 84),(R Z5612 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1902,(R Z6791 u116 116),Z1902,Z1902⟩,⟨(R (R (R u121 Z2964 121) u122 122) u123 123),(R Z7785 u116 116),(R (R (R u121 Z2964 121) u122 122) u123 123),(R (R (R u121 Z2964 121) u122 122) u123 123)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5008 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1108,Z5980,Z1108,Z1108⟩,⟨Z2145,Z6931,Z2145,Z2145⟩,Z3449⟩,⟨⟨Z575,Z5304,Z575,Z575⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6252,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2451 u127 127),(R (R Z7252 u28 28) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4099⟩,⟨⟨(R u7 Z723 7),(R Z5456 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z6528 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2731,Z7549,Z2731,Z2731⟩,(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4748,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,(R Z5494 u91 91),Z777,Z777⟩,⟨Z1758,Z6620,Z1758,Z1758⟩,⟨(R u63 Z2833 63),Z7654,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z296 u69 69),Z4886,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z950 84),Z5725,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6857,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7821 u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z467,Z5198,Z467,Z467⟩,⟨(R u71 Z1161 71),Z6060,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u107 Z2238 107) u123 123),(R Z7004 u104 104),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3547⟩,⟨⟨Z618,(R Z5347 u96 96),Z618,Z618⟩,⟨(R u124 (R u84 Z1440 84) 124),(R Z6332 u104 104),(R u124 (R u84 Z1440 84) 124),(R u124 (R u84 Z1440 84) 124)⟩,⟨(R u57 Z2512 57),Z7334,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4791,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z810 u96 96),Z5537,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1824 36),(R Z6688 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2884,(R Z7723 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z330 71),Z4946,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5774,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2018 71),Z6884,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3352⟩,⟨⟨Z492,Z5228,Z492,Z492⟩,⟨(R Z1203 u20 20),Z6128,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u124 Z2284 124),(R Z7077 u104 104),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3754⟩,⟨⟨Z652,(R Z5393 u117 117),Z652,Z652⟩,⟨(R Z1498 u94 94),Z6408,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7390 u104 104) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4439 u96 96)⟩⟩,⟨⟨⟨Z87,Z4815,Z87,Z87⟩,⟨(R u65 Z854 65),Z5578,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1874,Z6757,Z1874,Z1874⟩,⟨(R u57 Z2940 57),(R (R Z7760 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4972,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,Z5844,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6900,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3413⟩,⟨⟨Z551,Z5274,Z551,Z551⟩,⟨(R u57 Z1245 57),Z6204,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u110 110),(R Z7164 u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z4022⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5426 u91 91),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z6476 u104 104),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2655,Z7471,Z2655,Z2655⟩,Z4621⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4849,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z902 84),(R Z5626 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6816 u116 116),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u124 Z3116 124),Z7791,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5017 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1124 u94 94),Z5996,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6953,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3472⟩,⟨⟨Z579,(R Z5316 u91 91),Z579,Z579⟩,⟨Z1328,Z6268,Z1328,Z1328⟩,⟨Z2463,Z7265,Z2463,Z2463⟩,Z4191⟩,⟨⟨(R u71 Z739 71),(R (R Z5460 u91 91) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),(R Z6548 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7588 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4771 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,(R Z5500 u91 91),Z782,Z782⟩,⟨(R Z1762 u100 100),Z6640,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2840 63),Z7661,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4898 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z999 84),Z5732,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,Z6863,Z1977,Z1977⟩,⟨(R u126 (R u124 Z3301 124) 126),(R Z7828 u116 116),(R u126 (R u124 Z3301 124) 126),(R u126 (R u124 Z3301 124) 126)⟩⟩,⟨⟨Z477,(R Z5204 u117 117),Z477,Z477⟩,⟨(R u71 Z1169 71),Z6080,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R Z7020 u116 116),Z2242,Z2242⟩,Z3610⟩,⟨⟨Z625,Z5365,Z625,Z625⟩,⟨Z1461,Z6352,Z1461,Z1461⟩,⟨(R u121 Z2535 121),(R Z7338 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4795 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z5559,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1828 36),Z6708,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7736 u28 28) u104 104),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z334,(R Z4952 u91 91),Z334,Z334⟩,⟨Z1032,Z5780,Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z6888,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372⟩,⟨⟨(R Z516 u43 43),(R Z5239 u96 96),(R Z516 u43 43),(R Z516 u43 43)⟩,⟨(R u84 Z1209 84),Z6148,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2308,Z7084,Z2308,Z2308⟩,Z3854⟩,⟨⟨Z663,(R Z5399 u117 117),Z663,Z663⟩,⟨(R u63 Z1557 63),Z6424,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7428,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R (R Z4453 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4820,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,(R Z5601 u96 96),Z869,Z869⟩,⟨Z1885,Z6771,Z1885,Z1885⟩,⟨(R u57 Z2947 57),(R (R Z7766 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4984 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,(R Z5857 u117 117),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6911,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3425⟩,⟨⟨Z559,(R Z5288 u117 117),Z559,Z559⟩,⟨(R u121 Z1270 121),Z6220,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2409 63),Z7193,(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R Z4063 u91 91)⟩,⟨⟨(R u7 Z707 7),(R (R Z5433 u91 91) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6492,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2662 u116 116),(R Z7507 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4631⟩⟩,⟨⟨⟨Z265,Z4860,Z265,Z265⟩,⟨(R u84 Z906 84),(R Z5632 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1925,(R Z6837 u116 116),Z1925,Z1925⟩,⟨(R u124 (R (R (R Z3121 u116 116) u122 122) u123 123) 124),Z7799,(R u124 (R (R (R Z3121 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3121 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5032 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,(R Z6012 u104 104),Z1129,Z1129⟩,⟨(R (R Z2183 u110 110) u122 122),Z6973,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3498⟩,⟨⟨Z583,(R Z5321 u91 91),Z583,Z583⟩,⟨(R (R Z1340 u94 94) u122 122),Z6284,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7276 u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4227⟩,⟨⟨(R u71 Z746 71),(R Z5467 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,(R (R Z6564 u28 28) u116 116),Z1720,Z1720⟩,⟨(R u126 Z2812 126),(R (R Z7592 u28 28) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4711 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4740,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R Z5482 u91 91),Z758,Z758⟩,⟨Z1732,Z6588,Z1732,Z1732⟩,⟨(R Z2821 u117 117),(R Z7600 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z287,Z4865,Z287,Z287⟩,⟨Z917,(R Z5640 u96 96),Z917,Z917⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6844 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3197 126),(R Z7808 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z453,Z5039,Z453,Z453⟩,⟨(R u7 Z1141 7),Z6032,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2219 107),Z6979,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3517⟩,⟨⟨Z590,Z5333,Z590,Z590⟩,⟨Z1360,Z6304,Z1360,Z1360⟩,⟨Z2499,(R Z7290 u116 116),Z2499,Z2499⟩,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4780 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z795,(R Z5515 u96 96),Z795,Z795⟩,⟨(R u107 Z1805 107),Z6660,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7675,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4933 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1008 84),Z5761,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),(R Z6869 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,(R (R Z7844 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z485,(R Z5215 u91 91),Z485,Z485⟩,⟨Z1177,Z6100,Z1177,Z1177⟩,⟨(R u107 Z2269 107),(R Z7043 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3649⟩,⟨⟨Z635,Z5374,Z635,Z635⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6372,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2556 u117 117),(R Z7365 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4391⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4805 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),Z5567,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1833 36),Z6725,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7746 u28 28) u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4959 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1051,(R Z5824 u117 117),Z1051,Z1051⟩,⟨(R u36 Z2041 36),Z6893,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3382⟩,⟨⟨(R u107 Z526 107),Z5261,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1224,Z6176,Z1224,Z1224⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7130 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3983⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5412 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1574,(R Z6444 u116 116),Z1574,Z1574⟩,⟨Z2620,(R Z7456 u104 104),Z2620,Z2620⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4828 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z888 u20 20),(R Z5609 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1897,Z6784,Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z7776,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5005,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1103,Z5968,Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6925,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5298,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1288,Z6240,Z1288,Z1288⟩,⟨(R u107 Z2432 107),(R Z7217 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4083⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5439 u91 91) u96 96) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R Z6516 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u36 Z2669 36),Z7539,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4745,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,(R Z5488 u91 91),Z774,Z774⟩,⟨Z1755,Z6604,Z1755,Z1755⟩,⟨Z2828,Z7636,Z2828,Z2828⟩⟩,⟨⟨Z293,Z4880,Z293,Z293⟩,⟨(R Z942 u20 20),Z5710,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1960,(R Z6851 u104 104),Z1960,Z1960⟩,⟨(R u63 Z3229 63),(R Z7815 u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z461,(R Z5051 u117 117),Z461,Z461⟩,⟨(R u7 Z1148 7),Z6048,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2230 107),(R Z6995 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3524⟩,⟨⟨Z606,(R Z5344 u96 96),Z606,Z606⟩,⟨(R u84 Z1434 84),Z6320,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7308,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z4291⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4786 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z806,Z5532,Z806,Z806⟩,⟨(R u36 Z1821 36),(R Z6676 u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2876 u127 127),Z7699,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4942,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5769,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1996 7),(R (R Z6876 u104 104) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,(R (R Z7848 u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z489,(R Z5222 u96 96),Z489,Z489⟩,⟨Z1196,Z6116,Z1196,Z1196⟩,⟨(R u107 Z2275 107),Z7059,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3691⟩,⟨⟨(R Z649 u69 69),(R Z5378 u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1495 u94 94),Z6392,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7381 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4411⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4809 u91 91) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R Z5573 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1837 36),(R Z6743 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z7752 u28 28) u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4966 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5832 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u36 Z2048 36),Z6897,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3388⟩,⟨⟨Z547,Z5271,Z547,Z547⟩,⟨(R u57 Z1239 57),Z6192,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,(R Z7153 u104 104),Z2339,Z2339⟩,(R Z3998 u96 96)⟩,⟨⟨Z689,(R Z5423 u91 91),Z689,Z689⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z6460,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2632,Z7461,Z2632,Z2632⟩,Z4567⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4833 u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z897,(R (R Z5613 u96 96) u117 117),Z897,Z897⟩,⟨Z1908,(R Z6804 u116 116),Z1908,Z1908⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7787 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z5013,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1114,Z5984,Z1114,Z1114⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6936 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨Z576,(R Z5307 u117 117),Z576,Z576⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6256 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2454,(R Z7253 u28 28),Z2454,Z2454⟩,(R Z4106 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z5457 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z6532,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,(R Z7550 u116 116),Z2735,Z2735⟩,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4768,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,(R (R Z5495 u91 91) u117 117),Z778,Z778⟩,⟨(R Z1759 u100 100),Z6628,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u63 Z2836 63),Z7656,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4890 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z969 u91 91),Z5726,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6858 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7823 u104 104),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z472,Z5200,Z472,Z472⟩,⟨(R u71 Z1163 71),(R Z6064 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u107 Z2239 107) u123 123),Z7010,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3548⟩,⟨⟨Z620,(R (R Z5348 u96 96) u117 117),Z620,Z620⟩,⟨Z1447,Z6340,Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z7335,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4792,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,(R Z5538 u117 117),Z811,Z811⟩,⟨(R u36 Z1825 36),Z6692,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2885,(R Z7724 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z331 71),Z4947,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5775 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2019 71),Z6885,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353⟩,⟨⟨Z493,(R Z5231 u117 117),Z493,Z493⟩,⟨(R Z1205 u20 20),(R Z6132 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u124 Z2287 124),Z7079,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3756⟩,⟨⟨Z653,Z5394,Z653,Z653⟩,⟨Z1553,(R Z6412 u28 28),Z1553,Z1553⟩,⟨Z2596,Z7399,Z2596,Z2596⟩,(R Z4442 u96 96)⟩⟩,⟨⟨⟨Z88,Z4816,Z88,Z88⟩,⟨(R u65 Z856 65),(R Z5581 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R Z6759 u104 104),Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4975 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,(R Z5847 u117 117),Z1077,Z1077⟩,⟨(R u57 Z2091 57),Z6903,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3415⟩,⟨⟨Z553,Z5285,Z553,Z553⟩,⟨(R u57 Z1248 57),Z6208,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2346 u110 110),(R (R Z7165 u104 104) u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z4023⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5427 u91 91) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6480,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,(R Z7472 u116 116),Z2658,Z2658⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4852,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z903 84),(R Z5627 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6822,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u124 (R (R (R Z3118 u116 116) u122 122) u123 123) 124),(R Z7792 u116 116),(R u124 (R (R (R Z3118 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3118 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z5018,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u94 94),Z6000,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,(R Z6961 u28 28),Z2164,Z2164⟩,Z3475⟩,⟨⟨Z580,(R Z5317 u91 91),Z580,Z580⟩,⟨(R (R Z1336 u94 94) u122 122),Z6272,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2472,(R Z7267 u104 104),Z2472,Z2472⟩,Z4199⟩,⟨⟨(R u71 Z740 71),(R Z5461 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),(R (R Z6552 u28 28) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7589 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,(R (R Z5503 u91 91) u117 117),Z783,Z783⟩,⟨(R Z1764 u100 100),Z6644,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u63 Z2842 63),Z7667,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4921,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1001 84),(R Z5734 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1981 7),(R Z6864 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7830 u116 116),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨Z478,(R (R Z5209 u91 91) u96 96),Z478,Z478⟩,⟨(R u71 Z1171 71),(R Z6084 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2253 36),(R Z7022 u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3613⟩,⟨⟨Z628,Z5366,Z628,Z628⟩,⟨Z1464,Z6356,Z1464,Z1464⟩,⟨(R u121 Z2541 121),Z7340,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4357 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4796,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z825 1),Z5561,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1829 36),(R Z6712 u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7739 u28 28) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4953 u91 91) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1044,(R Z5783 u117 117),Z1044,Z1044⟩,⟨(R Z2024 u104 104),Z6889,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3373⟩,⟨⟨(R Z517 u43 43),(R Z5240 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1212,(R Z6152 u104 104),Z1212,Z1212⟩,⟨Z2310,(R Z7097 u28 28),Z2310,Z2310⟩,Z3866⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5400,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1558,Z6428,Z1558,Z1558⟩,⟨(R Z2611 u122 122),Z7435,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R (R Z4455 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4821,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R Z5602 u96 96),Z882,Z882⟩,⟨Z1888,Z6772,Z1888,Z1888⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7768 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z387,(R Z4985 u96 96),Z387,Z387⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5863 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),Z6919,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3427⟩,⟨⟨Z561,Z5289,Z561,Z561⟩,⟨(R u121 Z1271 121),Z6224,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2411 63),(R Z7197 u104 104),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z4067⟩,⟨⟨(R u7 Z710 7),(R (R Z5435 u91 91) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z6496 u28 28),Z1659,Z1659⟩,⟨(R (R Z2663 u116 116) u123 123),Z7509,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z267,Z4861,Z267,Z267⟩,⟨Z908,(R Z5633 u96 96),Z908,Z908⟩,⟨Z1928,(R Z6840 u28 28),Z1928,Z1928⟩,⟨(R u124 (R (R Z3123 u116 116) u122 122) 124),Z7800,(R u124 (R (R Z3123 u116 116) u122 122) 124),(R u124 (R (R Z3123 u116 116) u122 122) 124)⟩⟩,⟨⟨Z436,Z5033,Z436,Z436⟩,⟨(R u7 Z1132 7),Z6016,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6974,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3500⟩,⟨⟨Z586,(R Z5322 u91 91),Z586,Z586⟩,⟨Z1352,(R Z6288 u116 116),Z1352,Z1352⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7283 u104 104),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z5468 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1723 36),(R Z6568 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2813 126),(R Z7593 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4741,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z764,(R Z5483 u91 91),Z764,Z764⟩,⟨Z1743,Z6592,Z1743,Z1743⟩,⟨Z2825,(R Z7613 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z288,Z4876,Z288,Z288⟩,⟨(R Z938 u20 20),(R (R Z5643 u96 96) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6845 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3201 126),(R Z7809 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z456,Z5042,Z456,Z456⟩,⟨(R u7 Z1143 7),Z6036,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2220 107),Z6981,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3519⟩,⟨⟨Z591,Z5337,Z591,Z591⟩,⟨(R (R Z1363 u28 28) u155 155),Z6308,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7295,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z4271⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4781,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,(R Z5516 u96 96),Z797,Z797⟩,⟨(R Z1814 u100 100),Z6664,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7679 u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4937 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1010 84),(R Z5764 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1992 7),(R Z6872 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3322,(R Z7845 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z486,(R Z5216 u91 91),Z486,Z486⟩,⟨Z1182,Z6104,Z1182,Z1182⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7048 u104 104),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3663⟩,⟨⟨Z644,Z5375,Z644,Z644⟩,⟨Z1484,Z6376,Z1484,Z1484⟩,⟨Z2560,(R Z7372 u104 104),Z2560,Z2560⟩,Z4399⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4806 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R Z5568 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1834 36),(R Z6729 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2926 u116 116),(R (R Z7749 u28 28) u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4960 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1054,Z5825,Z1054,Z1054⟩,⟨(R u36 Z2042 36),Z6894,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3384⟩,⟨⟨(R u107 Z532 107),(R Z5264 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1227 84),Z6180,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7132 u28 28) u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z3990 u91 91)⟩,⟨⟨Z679,(R (R Z5418 u91 91) u96 96),Z679,Z679⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z6448,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2623,Z7457,Z2623,Z2623⟩,Z4543⟩⟩,⟨⟨⟨Z141,(R Z4830 u96 96),Z141,Z141⟩,⟨(R u84 Z891 84),(R Z5610 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1898,Z6786,Z1898,Z1898⟩,⟨(R u121 Z2962 121),(R Z7777 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),Z5006,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1105,Z5972,Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6926,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩,⟨⟨Z573,(R Z5299 u117 117),Z573,Z573⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6244,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2438 107),Z7227,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4091⟩,⟨⟨(R u7 Z720 7),(R (R Z5440 u91 91) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z6520,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u36 Z2672 36),(R Z7541 u104 104),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4746,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z775,(R (R Z5490 u91 91) u117 117),Z775,Z775⟩,⟨Z1756,(R Z6612 u104 104),Z1756,Z1756⟩,⟨Z2829,(R (R Z7647 u28 28) u104 104),Z2829,Z2829⟩⟩,⟨⟨(R Z294 u69 69),Z4883,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z943,(R Z5713 u117 117),Z943,Z943⟩,⟨Z1969,Z6852,Z1969,Z1969⟩,⟨(R u63 Z3230 63),(R Z7818 u104 104),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z462,(R Z5195 u96 96),Z462,Z462⟩,⟨(R u7 Z1149 7),Z6052,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2233 107),(R (R Z6996 u28 28) u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3545⟩,⟨⟨Z609,(R Z5345 u96 96),Z609,Z609⟩,⟨(R u124 (R u84 Z1435 84) 124),Z6324,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨Z2507,(R Z7322 u28 28),Z2507,Z2507⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4788,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z807 u96 96),Z5534,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1822 36),(R Z6680 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7713 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4944,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5770 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1997 7),(R Z6879 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3328,(R Z7851 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z490,Z5224,Z490,Z490⟩,⟨Z1197,Z6120,Z1197,Z1197⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7072 u28 28),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3696⟩,⟨⟨(R Z650 u69 69),Z5379,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1496 u94 94),Z6400,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7383 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4810 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),Z5574,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1838 36),(R Z6746 u116 116),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7754 u28 28) u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4968,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5839 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2054,Z6898,Z2054,Z2054⟩,Z3390⟩,⟨⟨Z548,Z5272,Z548,Z548⟩,⟨(R u57 Z1242 57),(R Z6196 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2342 u110 110),(R Z7156 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3999 u96 96)⟩,⟨⟨(R Z699 u94 94),(R Z5424 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6468,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2634 u179 179),(R Z7463 u104 104),(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4834 u96 96) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z899,(R Z5614 u96 96),Z899,Z899⟩,⟨(R Z1919 u69 69),(R Z6808 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7788 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z5015,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1118,Z5988,Z1118,Z1118⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6937,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3470⟩,⟨⟨Z577,(R Z5313 u91 91),Z577,Z577⟩,⟨Z1317,Z6260,Z1317,Z1317⟩,⟨Z2459,(R Z7256 u28 28),Z2459,Z2459⟩,(R Z4107 u117 117)⟩,⟨⟨(R u71 Z733 71),(R Z5458 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),(R Z6536 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,(R Z7568 u28 28),Z2738,Z2738⟩,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4769 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,(R Z5496 u91 91),Z779,Z779⟩,⟨(R Z1760 u100 100),Z6632,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2837,Z7657,Z2837,Z2837⟩⟩,⟨⟨(R Z298 u69 69),Z4891,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z997 84),(R Z5728 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1975 u110 110),Z6860,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7824 u104 104),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z473,Z5201,Z473,Z473⟩,⟨(R u71 Z1165 71),Z6068,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u107 Z2240 107) u123 123),Z7016,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3550⟩,⟨⟨Z621,(R Z5349 u96 96),Z621,Z621⟩,⟨Z1458,(R Z6344 u116 116),Z1458,Z1458⟩,⟨(R u57 Z2524 57),Z7336,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4319 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z5539,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1826 36),Z6700,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2888,(R Z7728 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),(R Z4948 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,Z5776,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z6886,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3355⟩,⟨⟨Z514,(R Z5236 u96 96),Z514,Z514⟩,⟨Z1206,Z6136,Z1206,Z1206⟩,⟨Z2295,(R Z7080 u116 116),Z2295,Z2295⟩,Z3757⟩,⟨⟨Z654,Z5397,Z654,Z654⟩,⟨Z1554,Z6416,Z1554,Z1554⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7413 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R Z5598 u96 96),Z859,Z859⟩,⟨Z1879,(R Z6762 u116 116),Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R (R Z7762 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4981 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,(R Z5853 u117 117),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6905,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3422⟩,⟨⟨Z555,Z5286,Z555,Z555⟩,⟨(R u57 Z1254 57),Z6212,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2401,(R Z7168 u116 116),Z2401,Z2401⟩,Z4055⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5428 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6484,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7480 u104 104),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z4627⟩⟩,⟨⟨⟨Z247,Z4853,Z247,Z247⟩,⟨(R u84 Z904 84),(R (R Z5628 u96 96) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6823,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u124 (R (R (R Z3119 u116 116) u122 122) u123 123) 124),(R Z7796 u116 116),(R u124 (R (R (R Z3119 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3119 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z427 65),Z5029,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u94 94),Z6004,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,Z6965,Z2171,Z2171⟩,Z3488⟩,⟨⟨Z581,(R Z5319 u91 91),Z581,Z581⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6276 u104 104),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7273 u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4203 u96 96)⟩,⟨⟨(R u71 Z742 71),(R Z5465 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z6556 u28 28),Z1706,Z1706⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7590 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,(R Z5511 u96 96),Z785,Z785⟩,⟨Z1765,(R Z6648 u116 116),Z1765,Z1765⟩,⟨(R u63 Z2843 63),(R Z7668 u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z310 7),Z4926,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1002 84),Z5735,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1984 7),Z6865,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3304 126),(R Z7834 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z479,(R Z5211 u91 91),Z479,Z479⟩,⟨(R u71 Z1172 71),Z6088,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2255,Z7024,Z2255,Z2255⟩,Z3642⟩,⟨⟨Z629,Z5367,Z629,Z629⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6360,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R Z7341 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4799 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z827 1),(R Z5562 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1830 36),Z6713,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7740 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4955 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1046,Z5817,Z1046,Z1046⟩,⟨(R u36 Z2031 36),Z6890,(R u36 Z2031 36),(R u36 Z2031 36)⟩,Z3375⟩,⟨⟨(R Z518 u43 43),(R (R Z5243 u96 96) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1215 84),Z6160,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2313,Z7107,Z2313,Z2313⟩,Z3868⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5404 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1560 63),(R Z6432 u104 104),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z7448 u28 28) u104 104),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R Z4459 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4822 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,(R Z5603 u96 96),Z884,Z884⟩,⟨Z1893,(R Z6774 u104 104),Z1893,Z1893⟩,⟨(R u121 Z2958 121),Z7769,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4987 u96 96) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5956,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6920,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3428⟩,⟨⟨Z564,Z5292,Z564,Z564⟩,⟨(R u121 Z1279 121),(R Z6228 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2415 63),(R Z7200 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,(R Z4069 u96 96)⟩,⟨⟨(R u7 Z713 7),(R (R Z5436 u91 91) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6500,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z7526 u28 28) u104 104),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z4638⟩⟩,⟨⟨⟨Z268,Z4862,Z268,Z268⟩,⟨Z909,(R (R Z5634 u96 96) u117 117),Z909,Z909⟩,⟨Z1937,(R Z6841 u28 28),Z1937,Z1937⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7801 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z440,Z5036,Z440,Z440⟩,⟨(R u7 Z1135 7),Z6020,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6975,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3501⟩,⟨⟨Z587,(R (R Z5323 u91 91) u117 117),Z587,Z587⟩,⟨Z1353,Z6292,Z1353,Z1353⟩,⟨Z2486,(R Z7284 u104 104),Z2486,Z2486⟩,Z4243⟩,⟨⟨(R u71 Z749 71),(R (R Z5469 u91 91) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1724 36),Z6576,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u126 Z2815 126),(R Z7594 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4736 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32909 ok32909)
