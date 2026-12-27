import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s18262 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1130534362313244752) (lf 286725) (lf 286725)) (lf 16644571321) (lf 61029808136231) (lf 109963377180726)) (node (node (lf 11879456905) (lf 972881985465417790) (lf 11879456905) (lf 11879456905)) (lf 1026937276495052932) (lf 1859763) (lf 9371981917422762115126)) (node (lf 8117414155484147122316) (lf 14027448519) (lf 3227913) (lf 1130493675819008012)) (node (lf 59926672416805) (lf 16711885001) (lf 3457383) (lf 1130511269750145062))) (node (node (node (lf 2483134469) (lf 8191237149027105013768) (lf 2483134469) (lf 2483134469)) (lf 140200686117047) (lf 66527500755045) (lf 1736788)) (node (node (lf 14161240211) (lf 936856481612562500) (lf 14161240211) (lf 14161240211)) (lf 40136939708425) (lf 16712130743) (lf 139651399532616)) (node (lf 14966579351) (lf 1712329) (lf 3440925) (lf 134702523645972)) (node (lf 8707709974640019669132) (lf 14832853205) (lf 3187075) (lf 1130522265135022122))) (node (node (node (lf 109960827576452) (lf 936849886958714892) (lf 109960827576452) (lf 109960827576452)) (lf 12953575609) (lf 8523735143) (lf 136354743648356)) (node (lf 188435) (lf 57730333745161) (lf 25502253148) (lf 139653278580836)) (node (lf 15235063971) (lf 51133264076869) (lf 3391803) (lf 1130517865746268182)) (node (lf 12953460909) (lf 1827033) (lf 125354795368476) (lf 138002266783818))) (node (node (node (lf 1302673) (lf 936833391868379162) (lf 1302673) (lf 1302673)) (lf 14161600707) (lf 15839396016) (lf 9371981911925203976236)) (node (lf 6107160603) (lf 13826089154) (lf 1720444884563509310) (lf 138001058430984)) (node (lf 1324114369164197927) (lf 12618104422856315781190) (lf 3244369) (lf 1130525562596212762)) (node (lf 105015777091751) (lf 1876069) (lf 125354795368476) (lf 1103496271069052996)))) (node (node (node (node (lf 1204357) (lf 828743704423596040) (lf 1204357) (lf 1204357)) (lf 21072527386) (lf 131407143526567) (lf 139650191573046)) (node (node (lf 14027202705) (lf 936856486981271620) (lf 14027202705) (lf 14027202705)) (lf 6912860231) (lf 2007269) (lf 116561118134336)) (node (lf 6375596059) (lf 14966972619) (lf 3293453) (lf 134702523580428)) (node (lf 103915728511147) (lf 52232909840411) (lf 3309935) (lf 1130522264866586662))) (node (node (node (lf 11074084997) (lf 891787499989942280) (lf 11074084997) (lf 11074084997)) (lf 139650863194294) (lf 7449976907) (lf 2031736)) (node (node (lf 5704491029) (lf 936857581124190278) (lf 5704491029) (lf 5704491029)) (lf 57730333745223) (lf 2039929) (lf 9371927884122838220872)) (node (lf 1581215) (lf 696403) (lf 3309863) (lf 1130514567077117972)) (node (lf 4228259887) (lf 14832803997) (lf 3416479) (lf 138001058758704))) (node (node (node (lf 9887652997286160605188) (lf 936849887495585812) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12953559217) (lf 17114718439) (lf 105564659515436)) (node (lf 100066162565266) (lf 119311039013063) (lf 2007277) (lf 9150566961834990714964)) (node (lf 8338730055520019054755) (lf 12544200349672429731860) (lf 3350935) (lf 1130493676758532122)) (node (lf 12282388643) (lf 1810641) (lf 94568469331996) (lf 134705074077790))) (node (node (node (lf 1187857) (lf 855785095276511268) (lf 1187857) (lf 1187857)) (lf 55531042054213) (lf 203417570787410) (lf 9371810780636921724982)) (node (lf 86871888846994) (lf 1695823) (lf 1148555360443547838) (lf 1130512367248523272)) (node (lf 15436406946) (lf 8120901717) (lf 3490133) (lf 1130496975964553252)) (node (lf 100617327796375) (lf 13134568224772871192612) (lf 8412670146501176623132) (lf 1130514570432561222)))) (node (node (node (node (lf 1597587) (lf 693629116385280008) (lf 1597587) (lf 1597587)) (lf 105565801250972) (lf 131407143297191) (lf 125357211287616)) (node (node (lf 10134659219) (lf 972881980096708670) (lf 10134659219) (lf 10134659219)) (lf 113263121064130) (lf 991351) (lf 9150539929242110165056)) (node (lf 1302683) (lf 16040845519) (lf 3244303) (lf 1130514566540247052)) (node (lf 97318390243469) (lf 9224371956933029675162) (lf 3252619) (lf 1130500274902138922))) (node (node (node (lf 13221601413) (lf 8191291192222633558024) (lf 13221601413) (lf 13221601413)) (lf 1581121) (lf 1630362445313294378) (lf 126458065109076)) (node (node (lf 117108525670533) (lf 999913473465630800) (lf 117108525670533) (lf 117108525670533)) (lf 57729796874309) (lf 206716307046488) (lf 126458065109076)) (node (lf 1581201) (lf 14698586323) (lf 3375413) (lf 1130494776001740822)) (node (lf 7449468971) (lf 12913288357382577569822) (lf 3383707) (lf 1130517867491098672))) (node (node (node (lf 774704907479523460) (lf 7969876226739257507860) (lf 774704907479523460) (lf 774704907479523460)) (lf 5033746499) (lf 16040960209) (lf 119858310889516)) (node (lf 1543675913) (lf 119311039013001) (lf 1941693) (lf 1130484879457419272)) (node (lf 125905692565667) (lf 119311307415701) (lf 3522881) (lf 134702523695130)) (node (lf 20669825044) (lf 6913040483) (lf 8486322014807327686684) (lf 1130511271360757822))) (node (node (node (lf 3288473609) (lf 855785095679164458) (lf 3288473609) (lf 3288473609)) (lf 125908377215173) (lf 2056439) (lf 125356540198966)) (node (lf 119857371898002) (lf 7449747535) (lf 3219847) (lf 1103500665089097736)) (node (lf 1409195) (lf 991321) (lf 3359067) (lf 1130507971080994852)) (node (lf 9076653869361651925142) (lf 9003074083391570215076) (lf 105564659515436) (lf 1130534361642156102)))) (node (node (node (node (lf 872488965) (lf 7305793433487435923464) (lf 872488965) (lf 872488965)) (lf 69823350956087) (lf 1071983720075411622) (lf 1638472)) (node (node (lf 10403111059) (lf 7674755369545411149892) (lf 10403111059) (lf 10403111059)) (lf 126457663250626) (lf 7986798647) (lf 9371927879724791709760)) (node (lf 10671579287) (lf 1513254010252492816) (lf 3408153) (lf 1103472078591655956)) (node (lf 6936768500368374268044) (lf 6241869909) (lf 3449251) (lf 1130511270018580522))) (node (node (node (lf 7231862348606289805445) (lf 7969732107153134878732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 21475369008) (lf 1941733) (lf 126458467762266)) (node (lf 116558232961156) (lf 57729259970569) (lf 136905573990584) (lf 126458467762266)) (node (lf 2886000675) (lf 14698569875) (lf 3506485) (lf 138001058545686)) (node (lf 1450033) (lf 17114587343) (lf 100066027552796) (lf 134702926594110))) (node (node (node (lf 94568470126724) (lf 972878684648833046) (lf 94568470126724) (lf 94568470126724)) (lf 13624713411) (lf 15973843152) (lf 139649520484396)) (node (lf 153937533648916) (lf 972891882211803272) (lf 69826975227967) (lf 1130494775062216712)) (node (lf 125355399856260) (lf 9003002018649834291348) (lf 3342663) (lf 1130512368456482842)) (node (lf 65424633159703) (lf 15369789635) (lf 109961632350236) (lf 1130525565012131902))) (node (node (node (lf 1187981) (lf 101166881767472) (lf 1187981) (lf 1187981)) (lf 1026937276696404162) (lf 2056419) (lf 9150539923744552026166)) (node (lf 10537361557) (lf 6375989319) (lf 3350935) (lf 137997836943368)) (node (lf 26941055131685) (lf 8120901705) (lf 3514795) (lf 1130496976098770982)) (node (lf 136902151184567) (lf 61029942616103) (lf 126455380754476) (lf 1130534361910591562))))) (node (node (node (node (node (lf 548869) (lf 134704670769240) (lf 548869) (lf 548869)) (lf 4228210715) (lf 108203214782563847118798918) (lf 1490998)) (node (node (lf 14026940553) (lf 999903583229689918) (lf 14026940553) (lf 14026940553)) (lf 1026937276696404100) (lf 1728691) (lf 9372062982216054931510)) (node (lf 1302559) (lf 14966989007) (lf 3178765) (lf 1130494775330652172)) (node (lf 11068532859376786292772) (lf 136354006204616) (lf 3359083) (lf 1130512369261789222))) (node (node (node (lf 4630683653) (lf 882780300735184904) (lf 4630683653) (lf 4630683653)) (lf 140200686117023) (lf 57731273498697) (lf 1785946)) (node (node (lf 7748434236364146507923) (lf 972885278631592004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 48933703852103) (lf 17114783975) (lf 9150539933640156676168)) (node (lf 14966841503) (lf 14027399313) (lf 3162407) (lf 138001058529300)) (node (lf 8707709976289488437388) (lf 14832853149) (lf 3219847) (lf 1130525563669954602))) (node (node (node (lf 109960827576452) (lf 101164465848332) (lf 109960827576452) (lf 109960827576452)) (lf 12953575601) (lf 7449927759) (lf 139653278580836)) (node (lf 253975) (lf 114912455614661) (lf 2056429) (lf 136354877866086)) (node (lf 11476983971) (lf 51133264076821) (lf 3440955) (lf 1130525562327777302)) (node (lf 11879686289) (lf 1827025) (lf 126454307012636) (lf 134704134553680))) (node (node (node (lf 1695889) (lf 972862188887408666) (lf 1695889) (lf 1695889)) (lf 15235342531) (lf 974947) (lf 7379562420672666271798)) (node (lf 6107127827) (lf 14631420107) (lf 140203773386943) (lf 1130507969201946632)) (node (lf 10847144912193109418018) (lf 12618104422856315781142) (lf 3342673) (lf 137999044902938)) (node (lf 105015777091735) (lf 57731139018789) (lf 126454307012636) (lf 1103500669115629636)))) (node (node (node (node (lf 1335429) (lf 828744803935240200) (lf 1335429) (lf 1335429)) (lf 12953559213) (lf 127008828350631) (lf 109964048269376)) (node (node (lf 1204243) (lf 972885284000301124) (lf 1204243) (lf 1204243)) (lf 12027736546106405347394) (lf 2007253) (lf 119859653066816)) (node (lf 4228112407) (lf 16040714443) (lf 3326221) (lf 138001058463756)) (node (lf 97318390292621) (lf 50033349713947) (lf 3482023) (lf 1130525563401519142))) (node (node (node (lf 13221568645) (lf 7674755336560062316552) (lf 13221568645) (lf 13221568645)) (lf 139650863194270) (lf 7449894987) (lf 2080894)) (node (node (lf 696341) (lf 972886378143219782) (lf 696341) (lf 696341)) (lf 48933166964745) (lf 1693419988264484952) (lf 9371981927318366765128)) (node (lf 12953297041) (lf 6107603027) (lf 3457325) (lf 1130517865612050452)) (node (lf 7449485359) (lf 1826911) (lf 3441021) (lf 1130507971886301232))) (node (node (node (lf 1206980094371930116) (lf 972878684514615316) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 12953526449) (lf 16040911055) (lf 9371810775139363586092)) (node (lf 10604437650) (lf 114912455614601) (lf 2007261) (lf 8486529214475047567450)) (node (lf 1351717) (lf 12544182333624451366932) (lf 3375425) (lf 1130494776270176282)) (node (lf 12282388627) (lf 1777873) (lf 7822194192156302082076) (lf 138003608961118))) (node (node (node (lf 1140957193) (lf 101166076461092) (lf 1140957193) (lf 1140957193)) (lf 117111478853827) (lf 2023669) (lf 9371846809433940754486)) (node (lf 981871590655615122) (lf 5436465227) (lf 1148555359906676926) (lf 1130514566271811592)) (node (lf 15436529831) (lf 729173) (lf 3539285) (lf 1130500274499485732)) (node (lf 105015642742935) (lf 1099008066820260036) (lf 8486457122796149047324) (lf 1103496271203270726)))) (node (node (node (node (lf 1597603) (lf 855785093397463048) (lf 1597603) (lf 1597603)) (lf 1564735) (lf 135805189808295) (lf 126456722931776)) (node (node (lf 10403094675) (lf 7674737355146901635140) (lf 10403094675) (lf 10403094675)) (lf 1035941177416278210) (lf 8121147447) (lf 9371900858127027437632)) (node (lf 1302679) (lf 8781650092566125297862) (lf 3260687) (lf 1130517865075179532)) (node (lf 103915728511117) (lf 9224371956933029609626) (lf 3375481) (lf 134702523826218))) (node (node (node (lf 11074183301) (lf 936823496263729160) (lf 11074183301) (lf 11074183301)) (lf 175926223028272) (lf 893029) (lf 136353669906516)) (node (lf 85771907383428) (lf 44535120437257) (lf 136905708437720) (lf 136353669906516)) (node (lf 105563720745104) (lf 14295916739) (lf 3391797) (lf 1130496975025029142)) (node (lf 4228243495) (lf 14967070927) (lf 3408255) (lf 1130525564072607792))) (node (node (node (lf 85771571798148) (lf 7674737328758622568468) (lf 85771571798148) (lf 85771571798148)) (lf 5570650179) (lf 16040960177) (lf 125355869110316)) (node (lf 5972877333) (lf 972891882211819716) (lf 1810621) (lf 1130485978969063432)) (node (lf 125905692565637) (lf 9003002018649834406084) (lf 3547567) (lf 138001058578458)) (node (lf 20669825044) (lf 827491) (lf 105563585773596) (lf 1130512370872401982))) (node (node (node (lf 5435957257) (lf 972878685991010346) (lf 5435957257) (lf 5435957257)) (lf 117111478853765) (lf 2023651) (lf 126456051843126)) (node (lf 1286173) (lf 5302214727) (lf 3252619) (lf 1130522262853320712)) (node (lf 11544125602) (lf 66526426865737) (lf 3277151) (lf 1130514568150859812)) (node (lf 9076626847213796245654) (lf 1099008066820014244) (lf 109962706092076) (lf 1130517869235929162)))) (node (node (node (node (lf 2483101701) (lf 7453367386077380771848) (lf 2483101701) (lf 2483101701)) (lf 8523341879) (lf 1108012517094375590) (lf 116561655005256)) (node (node (lf 12013723795) (lf 909834883848290372) (lf 12013723795) (lf 12013723795)) (lf 1646665) (lf 974903) (lf 9372062987713613070400)) (node (lf 12819095707) (lf 1513254010252492816) (lf 3293467) (lf 1130494775867523092)) (node (lf 8707709976289488486564) (lf 6241869853) (lf 3473785) (lf 1130512369530224682))) (node (node (node (lf 1122313) (lf 7969759128750899150860) (lf 1122313) (lf 1122313)) (lf 106115691421881) (lf 1941677) (lf 136354072559706)) (node (lf 954848892909928580) (lf 57730333810761) (lf 2089211) (lf 136354072559706)) (node (lf 11208532131) (lf 981901281160872082) (lf 3522869) (lf 1130507970141470742)) (node (lf 11215908654132681342992) (lf 17114587295) (lf 1277980) (lf 138001461477438))) (node (node (node (lf 253969) (lf 972878684917268506) (lf 253969) (lf 253969)) (lf 14161584323) (lf 15973843120) (lf 9371900847131911159852)) (node (lf 153937533632520) (lf 1663051) (lf 69826438225983) (lf 1130496974085505032)) (node (lf 125355869642884) (lf 6376071191) (lf 3195211) (lf 1130514567479771162)) (node (lf 1396180759832092710) (lf 15369789603) (lf 7822320292945868685340) (lf 138001460822078))) (node (node (node (lf 11879456909) (lf 891817192172601406) (lf 11879456909) (lf 11879456909)) (lf 954873085387358340) (lf 2056403) (lf 8412697182392592056374)) (node (lf 10537361549) (lf 7449731143) (lf 3514795) (lf 1130534357481406472)) (node (lf 26941055131661) (lf 14564368585) (lf 3391845) (lf 1130500274633703462)) (node (lf 12886417590) (lf 57731273252903) (lf 136350985551916) (lf 1130525566220091472))))) (node (node (node (node (node (lf 548899) (lf 138003608305758) (lf 548899) (lf 548899)) (lf 21072691242) (lf 108203214755541699262988326) (lf 116560447045686)) (node (node (lf 1450129) (lf 104465953521726) (lf 1450129) (lf 1450129)) (lf 1630279) (lf 9224480056518695862450) (lf 8486403099391829803072)) (node (lf 2080595991) (lf 16040730831) (lf 3195149) (lf 1130496974353940492)) (node (lf 11068532857727317475340) (lf 1794139) (lf 3457387) (lf 1130514568285077542))) (node (node (node (lf 9463472261) (lf 7674737322161552801800) (lf 9463472261) (lf 9463472261)) (lf 140200551833759) (lf 66527500755017) (lf 1867876)) (node (node (lf 1220629) (lf 999906876395864132) (lf 1220629) (lf 1220629)) (lf 57729796874311) (lf 17114783927) (lf 9371900862525073948744)) (node (lf 12953313437) (lf 1712273) (lf 3211559) (lf 1130507970007253012)) (node (lf 3288719403) (lf 1810645) (lf 3375485) (lf 138000118644778))) (node (node (node (lf 13422952585) (lf 828744804740546580) (lf 13422952585) (lf 13422952585)) (lf 106115557171377) (lf 7449927727) (lf 139653412798566)) (node (lf 450583) (lf 119310502125765) (lf 2056413) (lf 139653412798566)) (node (lf 12013854883) (lf 51132995510293) (lf 3244351) (lf 137998776467478)) (node (lf 12953460881) (lf 14832836817) (lf 136349911810076) (lf 138002669437008))) (node (node (node (lf 1695903) (lf 7969759141945038684196) (lf 1695903) (lf 1695903)) (lf 15235375299) (lf 974931) (lf 8043645207327418089526)) (node (lf 10404368998033204142098) (lf 14631395522) (lf 1148555360443678942) (lf 1103489669972656136)) (node (lf 127005875298467) (lf 12618104422856315682838) (lf 3391829) (lf 1130534358689366042)) (node (lf 101717107859607) (lf 13134568226422340206660) (lf 136349911810076) (lf 1130525565414785092)))) (node (node (node (node (lf 1597573) (lf 7231817306008113594376) (lf 1597573) (lf 1597573)) (lf 12953559197) (lf 135805726941383) (lf 1572928)) (node (node (lf 1812111379) (lf 972891881070067792) (lf 1812111379) (lf 1812111379)) (lf 127007083520195) (lf 8523817079) (lf 125357211287616)) (node (lf 6375596055) (lf 14966972615) (lf 3162383) (lf 1130507969470382092)) (node (lf 95119232770189) (lf 12765570287955625000986) (lf 3359091) (lf 137999850209318))) (node (node (node (lf 10000375941) (lf 909801898499457032) (lf 10000375941) (lf 10000375941)) (lf 1144019871287656606) (lf 7449698347) (lf 119860995244116)) (node (node (lf 5704491029) (lf 936859780147445834) (lf 5704491029) (lf 5704491029)) (lf 57729259986953) (lf 206716307161192) (lf 119860995244116)) (node (lf 1286289) (lf 745555) (lf 3178801) (lf 1130534358286712852)) (node (lf 3154468903) (lf 8523604059) (lf 3539325) (lf 1130512369932877872))) (node (node (node (lf 1206988890464952324) (lf 7305793440084505690132) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 869299194305118384) (lf 17114718415) (lf 8486403088396713525292)) (node (lf 12215050386) (lf 119310502125705) (lf 2007229) (lf 9371981937213971415130)) (node (lf 3020201989) (lf 12544200349672429617172) (lf 3408193) (lf 1130496975293464602)) (node (lf 2523172) (lf 122060556402896) (lf 7084369465202851627036) (lf 16443179112))) (node (node (node (lf 3288473613) (lf 855785095410728998) (lf 3288473613) (lf 3288473613)) (lf 125907571876035) (lf 2056437) (lf 116560447045686)) (node (lf 119857371906203) (lf 5436465223) (lf 3187075) (lf 1103496267042521096)) (node (lf 1400875) (lf 8120901705) (lf 3359063) (lf 134702523777060)) (node (lf 7010591510958326464662) (lf 1099008066820260004) (lf 9150539909450900865052) (lf 1130517868967493702)))) (node (node (node (node (lf 106663500726404) (lf 936849886690279432) (lf 106663500726404) (lf 106663500726404)) (lf 4362592311) (lf 1108016365720846534) (lf 136352327729216)) (node (node (lf 12013707411) (lf 7969885260326791331908) (lf 12013707411) (lf 12013707411)) (lf 126457260597442) (lf 8523800631) (lf 8412697187890150195264)) (node (lf 1564831) (lf 1712209) (lf 3293455) (lf 1130525561656688652)) (node (lf 103915460010125) (lf 9224362949183415074970) (lf 3408249) (lf 138001058709546))) (node (node (node (lf 13221666949) (lf 972852293282758664) (lf 13221666949) (lf 13221666949)) (lf 175926223028272) (lf 892973) (lf 139652204838996)) (node (lf 954848892909928580) (lf 57730333745221) (lf 136905708437688) (lf 139652204838996)) (node (lf 1335331) (lf 14295916691) (lf 3424565) (lf 1130500273559961622)) (node (lf 7449468967) (lf 17114587355) (lf 3539327) (lf 138000521297968))) (node (node (node (lf 94567664820356) (lf 972858890352525332) (lf 94567664820356) (lf 94567664820356)) (lf 6644392003) (lf 16040730801) (lf 126455380754476)) (node (lf 5972877321) (lf 936859236700815496) (lf 1126034063100707004) (lf 1130488177992351752)) (node (lf 94569074278532) (lf 9003002018649834406036) (lf 3211591) (lf 1130507970409906202)) (node (lf 1499191) (lf 843875) (lf 8412580074508629049372) (lf 1130514569895690302))) (node (node (node (lf 5436219409) (lf 972870984980430890) (lf 5436219409) (lf 5436219409)) (lf 125907571875973) (lf 2023635) (lf 136351656640566)) (node (lf 15944730714125) (lf 6375989323) (lf 3293443) (lf 1130525561388253192)) (node (lf 1400994) (lf 5973385289) (lf 3318163) (lf 1130525563267301412)) (node (lf 9076653869361651826838) (lf 1892455) (lf 1409068) (lf 1130525565817438282)))) (node (node (node (node (lf 4630585349) (lf 7674728314962298044424) (lf 4630585349) (lf 4630585349)) (lf 96114251527134608588390430) (lf 1108016365720617126) (lf 119860189937736)) (node (node (lf 14161207443) (lf 7969930296323065118788) (lf 14161207443) (lf 14161207443)) (lf 44535120453701) (lf 17114800375) (lf 116561655005256)) (node (lf 14966579355) (lf 14027448521) (lf 3326235) (lf 1130496974890811412)) (node (lf 8707655931444491223180) (lf 6241820701) (lf 3506553) (lf 1130514568553513002))) (node (node (node (lf 1188989885118226436) (lf 7969786150348663422988) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12953575613) (lf 15906676909) (lf 139652607492186)) (node (lf 116558702747780) (lf 48933703852041) (lf 2056411) (lf 139652607492186)) (node (lf 11476967587) (lf 51132995625029) (lf 3424567) (lf 1130512368188047382)) (node (lf 1369121227842879504) (lf 1144036915530023070) (lf 116558702215196) (lf 134703329247300))) (node (node (node (lf 385055) (lf 7674728324857902694426) (lf 385055) (lf 385055)) (lf 15235326147) (lf 130857723101360) (lf 8412697176895033917484)) (node (lf 1269787) (lf 1486237360290619458) (lf 1720444884563640414) (lf 1130500272620437512)) (node (lf 1324087980348203042) (lf 5973270551) (lf 3178833) (lf 1130517866014703642)) (node (lf 105015777091763) (lf 15504007363) (lf 116558702215196) (lf 1130534361105285182))) (node (node (node (lf 14026940557) (lf 909831590682116158) (lf 14026940557) (lf 14026940557)) (lf 1026930679425286276) (lf 2056371) (lf 8486484158687564480566)) (node (lf 10537312397) (lf 7449862223) (lf 3178761) (lf 1130485979237498892)) (node (lf 24741897609229) (lf 16711885013) (lf 3457381) (lf 134702523793446)) (node (lf 136352328261814) (lf 61029808365607) (lf 139649520484396) (lf 134704133898320))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1130534363252768862) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 21072691226) (lf 131407143526599) (lf 136351656640566)) (node (node (lf 1712273) (lf 1071961177267748926) (lf 1712273) (lf 1712273)) (lf 6912811079) (lf 2040053) (lf 9371846814931498893376)) (node (lf 4228112411) (lf 13893198023) (lf 3244301) (lf 1130500272888872972)) (node (lf 97318390292645) (lf 51133398212635) (lf 3285391) (lf 1130517866820010022))) (node (node (node (lf 10000343173) (lf 7969885227341442498568) (lf 10000343173) (lf 10000343173)) (lf 105565935550622) (lf 66527500738633) (lf 1884262)) (node (node (lf 237589) (lf 7969930297422576746566) (lf 237589) (lf 237589)) (lf 44535120453641) (lf 16577781943) (lf 8486484168583169130568)) (node (lf 1302685) (lf 1728595) (lf 3227943) (lf 1130512368053829652)) (node (lf 3288719399) (lf 1810589) (lf 3391869) (lf 1130534359763107882))) (node (node (node (lf 109960827576452) (lf 828752501322055700) (lf 109960827576452) (lf 109960827576452)) (lf 12953559225) (lf 13503584176538181550126) (lf 8043600165833586163756)) (node (lf 100615985488019) (lf 110514274869385) (lf 2056381) (lf 8412697198885266473044)) (node (lf 15235080355) (lf 12544200349672429731908) (lf 3277119) (lf 1130534358420930582)) (node (lf 105564995944592) (lf 1810649) (lf 139648446742556) (lf 134704671424600))) (node (node (node (lf 13825720464) (lf 7969786163542802956324) (lf 13825720464) (lf 13825720464)) (lf 1613893) (lf 811091) (lf 9150449851752004452406)) (node (lf 120407060603027) (lf 119860593516738) (lf 1148555360443678910) (lf 1130511267736879112)) (node (lf 12215181474) (lf 1777753) (lf 3424597) (lf 1130494776941264932)) (node (lf 105015642841255) (lf 13134568226422340206628) (lf 139648446742556) (lf 134703328591940)))) (node (node (node (node (lf 1335443) (lf 7674539163777948139528) (lf 1335443) (lf 1335443)) (lf 12684992669) (lf 135805726941351) (lf 119859653066816)) (node (node (lf 1812127763) (lf 118759604682840) (lf 1812127763) (lf 1812127763)) (lf 127007486189767) (lf 8121147495) (lf 126456722931776)) (node (lf 6375858207) (lf 16040714439) (lf 3211535) (lf 1130512367516958732)) (node (lf 103915728511141) (lf 9224371956933029675210) (lf 3391859) (lf 1130534359494672422))) (node (node (node (lf 11074117765) (lf 7969930263337716285448) (lf 11074117765) (lf 11074117765)) (lf 139650796011678) (lf 1630363545496207402) (lf 125358553464916)) (node (node (lf 117108525670547) (lf 972891875701358672) (lf 117108525670547) (lf 117108525670547)) (lf 48933703852101) (lf 206716307161176) (lf 125358553464916)) (node (lf 1581213) (lf 680003) (lf 3211569) (lf 1130488178931875862)) (node (lf 4228243499) (lf 8523604047) (lf 3359103) (lf 1130514568956166192))) (node (node (node (lf 95118293049477) (lf 7674728321559367811092) (lf 95118293049477) (lf 95118293049477)) (lf 1597507) (lf 139654017630414) (lf 116559775957036)) (node (lf 12215107735) (lf 119310502109321) (lf 1941725) (lf 1130480481410842632)) (node (lf 6778363941) (lf 117112149942421) (lf 3440961) (lf 1130500273828397082)) (node (lf 2523156) (lf 1859683) (lf 100066027552796) (lf 138004682702958))) (node (node (node (lf 5435957261) (lf 7969786166841337839658) (lf 5435957261) (lf 5435957261)) (lf 125908377182403) (lf 2007219) (lf 119858981978166)) (node (lf 119857237680274) (lf 6376005711) (lf 3195139) (lf 1130517864806744072)) (node (lf 368683) (lf 729161) (lf 3408215) (lf 138001058660388)) (node (lf 9076653869361651925158) (lf 1099004218327990436) (lf 8412697168098940895260) (lf 1130525565549002822)))) (node (node (node (node (lf 1089541) (lf 972878683709308936) (lf 1089541) (lf 1089541)) (lf 8523358271) (lf 1108016365720846502) (lf 139650862661696)) (node (node (lf 14161191059) (lf 891820485338775620) (lf 14161191059) (lf 14161191059)) (lf 126457663258823) (lf 974951) (lf 8486484164185122619456)) (node (lf 1826975) (lf 1513254010252492816) (lf 3326223) (lf 1130534357749841932)) (node (lf 130303739076749) (lf 1810525) (lf 3424633) (lf 1130507971483648042))) (node (node (node (lf 13221798021) (lf 999873891047030792) (lf 13221798021) (lf 13221798021)) (lf 21475369022) (lf 7315693613) (lf 125358956118106)) (node (lf 116558702747794) (lf 48933166948361) (lf 1121531563521802424) (lf 125358956118106)) (node (lf 2617548835) (lf 14698569923) (lf 3473717) (lf 134702523662358)) (node (lf 7449600047) (lf 14967070879) (lf 94568469331996) (lf 1130534360165761072))) (node (node (node (lf 94568470151309) (lf 936849887629803542) (lf 94568470151309) (lf 94568470151309)) (lf 13356277955) (lf 15906513073) (lf 136350985551916)) (node (lf 5972860937) (lf 972891882211819656) (lf 2089087) (lf 1130493675550572552)) (node (lf 125355869642914) (lf 9003002017000365523092) (lf 3227975) (lf 1130511268944838682)) (node (lf 34638307581975) (lf 15504023779) (lf 9371810766343270563868) (lf 1130517868430622782))) (node (node (node (lf 9731940489) (lf 855785096081817648) (lf 9731940489) (lf 9731940489)) (lf 125908377182341) (lf 2023603) (lf 139650191573046)) (node (lf 1279072873654468628) (lf 7449731147) (lf 3318163) (lf 134699302060040)) (node (lf 1417261) (lf 8120901717) (lf 3342687) (lf 1130534359360454692)) (node (lf 9076653868811560468630) (lf 61029942616135) (lf 119858310889516) (lf 138002266128458)))) (node (node (node (node (lf 1409392645) (lf 7969876220142187741192) (lf 1409392645) (lf 1409392645)) (lf 106115691372703) (lf 9076870067985174806694) (lf 139651399532616)) (node (node (lf 12013756563) (lf 8191291225207982391364) (lf 12013756563) (lf 12013756563)) (lf 57729259987013) (lf 16712130791) (lf 119860189937736)) (node (lf 12819095703) (lf 1712335) (lf 3375389) (lf 1130500273425743892)) (node (lf 8707709976289488486540) (lf 1810651) (lf 3539321) (lf 1130517867088445482))) (node (node (node (lf 9664798852) (lf 855785093665898508) (lf 9664798852) (lf 9664798852)) (lf 106115691389105) (lf 1957999) (lf 126459138850916)) (node (lf 1237015) (lf 57729796874249) (lf 893021) (lf 136354743648356)) (node (lf 12013838499) (lf 51132995624981) (lf 3359035) (lf 1130514567211335702)) (node (lf 1369129474381430800) (lf 14967054545) (lf 119857237147676) (lf 134703463465030))) (node (node (node (lf 1216014783430770704) (lf 882790196339834906) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 13624729795) (lf 15973613744) (lf 8486484153190006341676)) (node (lf 6107144219) (lf 119860593516738) (lf 1720444884563640382) (lf 134702523547656)) (node (lf 1324114368627269666) (lf 6375923735) (lf 3211601) (lf 1130522264061280282)) (node (lf 101717107957927) (lf 15504007331) (lf 119857237147676) (lf 1103490773510832196))) (node (node (node (lf 1187977) (lf 936853188446388286) (lf 1187977) (lf 1187977)) (lf 8412670170696942895236) (lf 1859795) (lf 9371927874227233570870)) (node (lf 12684861589) (lf 14027448523) (lf 3211529) (lf 1130488178260787212)) (node (lf 26941055082509) (lf 136903762026697) (lf 3506533) (lf 1130507971215212582)) (node (lf 16644513974) (lf 65428391780391) (lf 105565330604086) (lf 138002668781648))))))
set_option maxRecDepth 524288 in
private def p18262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c0b489dd889611e423884c3082a0c0422c49db898e130c4ecc175034115062d4854093af24244dc49d5849607c24e9c24b03dd27462b185490a15273e18089cd84ae0a42284c5750a11272e03d8191038d272603d819100a1271e49a874e938b165c2a749c3895a270626085950b52169a4dfc5870a2526f601388d2819b024406649bb897608fc11449b9891a12b2495c115126a24ac4a0800f001224f40aa45978b32165a4dbc755124a1cea39cc739136b24943a945658b5215924d9c1750f2d26c6493815d12da1d324d7c23f0ea526b608d822e93570ae400e803c924b046449249a98e9a10b43ad48c991921b524d3c13100cd269649781b9134a130c1e18460934b12f42fb84bb0bfa0eb43e549a3860a019a4d0c7a306be1e6a4cfc251000d263e17c82f5131d2676049892a932b0b9c4c8c2ff08b9239620f88ed11c91c064ca87010e0913ce25e879d11da1e6a276c1ab00be144427985270a1a13b42968990928705c40ba8177026a250a4c8c4bb1322249a4cdc5910a4d2666399871d01a21b6a4cbc07100da1b3a4cac17f02f61da2280c5910a01264e25e86eb11da1ba24c8c1d5045208c40df498f8f0a23b43c1498d80ea017a29fc5b10a7d262e032822e9313073448384ac930f0ef43d149858986116a380c1790e01260e25d847d08e2045449781f3045d26062d18504924324840de497783aa249a461c4690982230c2c64051805e01424bac977023e25f43d184bb021225d402f89230a2208c427982290a4e07540b0497780d201d4038806d0f3e1b6c4c0870492eb047c4be87a307120424492817709e2017c034807500e201b43cf86db0e0a25dc165897489e3143c28884f109e6156c293815f000a0b724c0c02512ff0b2c020495f92be149a4bec30d12c923963c286eb12d201c4472497b80be012c4bcc50d0b42140a4bbc02500a125d60208973898e13140128027020125c617f89668ab30bdc17d87e889f3156402f84f90a2d256602f850d0a2213b427984fd0aae256401e496f80be0a2c28885910aad25b609a817492d7078c3e549698272057a4b3c4bd05c5259625e84bb0779258e007817492c312f417b82fb12af1ebc47687ac929f05ec0368956929b23b43f74105929a24f40b8892f020a1e52385c2f105fa1e7c1e187a28a5f1d64476875a820b253c3e7894d125e24f425d8115045608bc0f5870b0e7205ec0d8852f020a01b40bd82310362258403382e9124525862618951810e1172297c2310ea6243c4998009001e03cc0aa876f00da008402481bb0a0a168c297494f925e1ea24a6c94f0276253408a895092bf1644288495180f2253c09d802f0f9e12ec115822f00ce08c40f5894112a205dc0b4895f0f520ba423c8471082a0c04147804303562554491495f8e7204143a9495d878611724adc10502121d0a4acc0030515255e0d5892292ab01d403886ee92a304ec0178154929f25243e784c7098612ec0cd8115045608bc11881e103d601e4033894112a21e5439c87a90ea606c408282e9124601c44a786e092a71d34082873292a31ea43b781790f29253e0128054929b07840b3494b888217e24a4c14302e9251e25d823f03c208a24a2c1d5046224fa4a1c1a70976017c4918511046213cc114852703aa057248fc91f1246200448e815a928303ec499493f8376238c0ae493d898e130c0cf893b834624e609e8174926f168c2874935822a12ec121822a8f9f24bc3e74933897a03b2498c061038d24be25d8115048208aa496c077007d24ae08d890e9253009401f44f78a52017c27b8514924b12f4492415b8786201a0abc1570016056a0f1c4bb03c60904114492782720572492c09901e1248e0dd892180be14b42d0850c923f12f403a81bb0a5a13b4286805f05d60bb448d491d897a0be417a891b8fe223b43fc49198976245e030822e922b04ec0b3435186a202e2236c4c308f211b4014802b07e1244e24684df117612aa488c01302a916962d284c0921f12f4078490d861a0ef245fc48d117d167625d844f00ca08aa2b3c44909cd051e2b3853e828b05140a384848967121c1bf84b289f715a425784fb0b3903de06f80f6921712342704901920214fa484c1cf120f1654299c5a90a650d8624b828706c107e6250848703f212da09fc13f0029241624a84e08b5f16bc2b3c5b10a6114d60e781418982050429a45218a4216642b34903890e127c25a823f08bd15c62d88570920316c42c948ff810a071a47ec487096515b62d8856c91f7166429a48f9838a019a47bc20d09a923d624483eb099e0d4a479c329068d23c6004801104f523be040803e91db0c1c12f82e691d7024405948e991d220bc152882691d30a8c41982a91049239e0d3815f11cb06f4471c5230b4214b2470c20b09a90a8e15d82a31051237e03f8040828316642d5413f827e050424248dd860e0a4246dc4b3093e0a6246cc08705a2010246bc07f022604ca46ac31100cd234e03f803e859f01fc167804089730e0425c48d1890e12e2467c081008523362d0855c91970f2426a48c98dd60e2437a42df84b20b7a149c3010586095c14948c786020b2c14942df85fe0b7a462c30105960a42461c5b10b4923062ca857b8b5215ea45fc4ad117b137c45dc593117316c42d748b7892612ba45ac333066a0052459c2150409) (ReplayFast.packedGroup 6 0x12f43b585170f4a1ffc0d782a700be14442c8855705c60a2c12887f68a2f1dac03284bb089e0fd40288949097a0ab428b88e305160d7c127825105ce044c39f48e38206155c2c8851100be06bc089856186be1cca28bc065020601444a484bb089e0fd43b582ad0a2e151422a811706361fea28bc4bd0ac2158c2c885490aae145c145805f049e09440d782e70f391ed60d789e88ed71d1408a81130e770d7c39d4745822e04543ec4669928e1f2a2a2c5450cd204543d5466980a2151403284bd0cd225843db86fd0f5a0bcc17187ae8cd301444a485450f22019425e86690f5a23b43d786fd085a1eda37ec4bb141919a602889490a8a1e440d7810300be14442c8855700ca12f43da82ad0cd20a2c127825113e919a603284bb07ea0fdc509454580a2040c03284bb0a8a113c1fa84110cd206a408981170dfa1dac3b7880506be1d123b7c2ad12b11dae088805112921d64101879a8e17259c3f446fd80ca12f437e87ef05ea282a37ec065097a0be417989fe8cd3045c2a2805100ca12ec2278411022604542e6c73b0fa60d7c3ec454580a2252408281110a8a27dc0888051020a252427b8545097a1734216820314321d6c08988ed0e5e0d7c3ac45cd82061d343858113022e017c39987a30a26161c2b980bf06be13ca2acc8ed0fe915164a481170fba1e5c3ec81130e7610b4503452f8ab21fc417987f88a1325c43ea44f7834a06a43cb40518226014227ac0650976113c25e847908e2115420d87fb11da0bac3fa43af8e9a0bf609c825284ab12f417a82f90a5d08ce11981b5036e1dfa119c78f03661f72092c94d0fe902fe26d83890761023e25e84bb0f2e1e7426d83890d99014608b805102061cc43a1808f13f604943998175002602fc3a381b50466094c038806b0dfa1cd2119c06507ea100414c873c817f014408b874300ca1cc44fd808f020612ec22783f50466094c0d980be84a713dc0af412580a2045c3a189fb0e62023c0818065097606b40928747089e0fd40af85290aea145402f823380e201cc39a84550e8104960288a11085a1cfa05fc9830e75023e09a813902ea1cca028c47d08e202fc4c7808f00a2084c0eb81f704a60954119806b022e075c17e81d70366019425d8203043a05840ae83f5026a04dc22781750ed61da43d3870509b627240928668843b040c29385910a8a08741d681290cc908ce0eb82530366040c08b82fd046604dc0ae85290a4e15d42c885150a8a017c1d7821c85fb1f2c3d9824b0a12199212ac98f011e01440eb8253036601c412a82fd022e201c0d984f50a8f080c3d144f58206019425e817502e2004c0bb82e712460bdc3fa42fd8366075c03882550222040c27a84db05fa151a27ac91f13ee05dc0b8425580ca12ec22783f503b20582129c1b30222040c50c89b10a52148c29385750b42164428a852d0a8a087426d876504a61d3c03881be84a7044408184550eba01cc177805e8467080c3b582330496199406f81270b9908ce3ca89e30edd01460888a1f0eaa263c05f847d08e207dc08b8a1d011e180c3dd805104661f7403284bb089e12f423c847104a6106a119c1110eaa26cc05f8103036a0bf411989ad09ea057c29485750a2a017c12a806b0faa1c344f7860f885a1e5a27ac4bd08021f4c129c8ed0faa0e243074233836a01c44fe40519366040c0308125049626b403881a704661f7417e892302ee05c43cb894f02f21c3402887708467069c03284bb089e0fd40af81d991c606fa047c0bf0222286c08b808f13061d52047c0bf143628744c78065097a11f42388a1f03ee023c0d6879702ea004c17387d50712188a047c60303b226cc047825302be14a42ba82550faa0bd41c4823284ab12f4502425380ca12ec1fa844f0fba0fe43ed42338206145427a851b00be039403880f3142e08cc003854d04a609542c7c5a90b1e11a250fc0bf130528764c187d89437263c05f847d08e2084c0eb81f70ced14260d9820301be1e8c0ba817113de04d40bb871502ba01ac00c80490a1214a250cc1170ec119de10b84bb0ced263e05f8111097a11f4238874b1306045c0fb877f0f16263c50083890f0a23b41af878294030854500498f822e1e2c4c780bf13061dfc23e847103ee04443a5810300ca12f450c877902ea05c4009817705ce1e141c4866503821dec03881a91245199625e84bb0cca086c34c4a19817e260c3bf811104061d2a50bc061002e0064029870c936704d409c89b2942b1e9c4f187769427113c3db4a1180ca259a0d2c1af034a1eaa507c06509760bcc17b87ef100e2836208844e931f12f44c74a0b85c61fa2504c1b70f4d281e25e87d5140b23b41af87d294070fd40b4491d85fa24724afc95f02c1280625e84bb042e19fa4ffc2e30fe9151e02f821d0a26161c2a349fd80be14342d0852d037d1bf64f786fc93f712f417a82f90e7e23b439e49ad8f56075c39a4939897626b249bc00700be24dc277476b8ed624e43c849f793ee1d924f1c13d13c527e609080ca93ef080c3d349f585ce1eba4f9c13d033d27c608980ca93df062c0b849ed920e07324bcc97900bd27ae125820093d3017c466c31b119a14324f3c2030f5508e64e2823893cb01ec0e349e3830e05ca391c0d10e45277e04289de93c312ec08d822a93bf0444487800f124a11f4238893503ee)) (q (ReplayFast.packedGroup 6 0x4dc0ba815d001e07540eb80c90e8d0ff61fe87e90f360bac4ff87ec87fb0a1417982ed0f3a27fc3f942f9835206cc3bd42df89861f042304181897a12ec18883bc81c312f407082f9030223b43f782df07fa080c3ec895b100e0ffc0d882fb0272111e200825287fb01cc4fa42df81c20be440384bd030223b43f782fb0f4625243c581b508020ff40dd87d9020e0b7a1fec9b303010b7e16f84bd11da25643f742df897a23b43f782a1054e1f9416f87fa8303038417c88070fea0604038806b0f661c544f783fc8303038417c88070fea06043ec81bb07f90ffe3c58669020906ee02884bb129205c43c58175045e08ac0bb81b5026a0754118815d0a46168429681bb1411060607082f9100e06044a483fc8303038417c880703020ff621687a283030be43c580e1100e0bdc08381b700be0e1c1c584470f6606dc490817702e604d409e82530eea0ffc1fe81811185111e28685a10a060be44f781710e2a05dc51142f981c2111c17c82030f8a01cc50985088f8b111c07087f905f2080c2c481b1123a042425e805f0a1a16842ae87c5020a26c40718a250fad1f16070891d0212111c3fc82f9040616240d8805f0a1a16842ae8051123e1f1425e88ed14411f163eb89470f89145602f84ed8a1a16842ae80e287ef0fdc3c642f98ff2286c17c807100e6142449a851485f3111c0708a1b0b1206c425e87f911da2474084805f0a2216442938a1f09da0be450e8a2585fe0b8a17cc91d021216240d8805f0a1a16842ae82f889db16243e9878309da1eb250fc0e1123a04242238a1b0b1206c402f85110b22149c28685a10aba12f43fc88ed00a2247c50f8a2181c624d43e94a1f8fda28760d8805109761e1c3eb8139080208bc0ea81629437080c223491f85fe1f760448066888f111c3fc84bd143916263e787dc888f111c25e87f911da1e5c0f1c9a10e66078c3ca451592e21ec2223c7f901c226cc50f8949123a042448f805f0a2a15d42c487a709b6111c1fa84bd143605a24d9c05100d201c403580731366019c17f87b113de1c4a50fc0e1097a1fe450f8a1d1441288e00c804c9443136c070891d0212084c119805f0a2a15d42c489610ef210042234a1f897a1e9c50ec1751437004c17247cb80e21f2a50bc2030f39283e04380668ff303841c487f9141e1e740d8891d0212285c02f80710f5e24d410187d4942f03841c487f9141e1e740d88051097614442c8852704061f5411781d5124e1e14509c9350209283e1c48a0f00e201ac3d789ef0e2125de4bb822e9423130c22c4a0f81c20e243fc891d0212014425d894902ea1e140078135036a017c28885910a4e05740ea80c9045e27dc0eb87d4941b0c2c4b3499f80e20bcc3b742fd835a0bf24b5c2eb04a20a9c145495b92d6256a0ecc1d9124d253e17589e88e0f01c403587068a03140402f492f898611823e5c9350f5d1f0626384c302e205d4033813d14190be6177807301c70a9c18d408b8116032a070c0e101c60be44cf87d9125e1f2a17cc4bd129e0be41c487d5125e1f02504c9350f65267e02884c70986080c3d1894902e2282c0ba878b0fea04d409e81b30eea006c4cf87fb060a283a4cfc4bb00e60bac129805f07ea143c22785a3061e13bc4cf87ee85f30e240708051098e130c10182f912c225240b88175026a04f450587e914120c04507c06708aa283603e81a2941705d400984bd06160b9a504c4bb0fd21fcc3c2830f00e60bbc0d98a03889e145e1fa825285f3080c1c480e1097a0a1450182f9071212f44a7879d0fe62524039851694070c144ff82e30f3927fe182847908e212ec4a489ad8836113a4a7c30b05c5145e0ba82a70f0a04f40d9877300be006c280c5110593140401e40518222145c038807300a21d3c3ae897108aa26b2028c2c900ca014428b807100e6253c5028967022a280a354c8e30fb90b2603280510a2e01c4039894f140a27fc08b81150226252425e84bb0f2e1e6c39987a30f4e1e7c26d835b0f420b24354829104ae1e6415c87a4940b1bf43d684550fd9253e08b8115022601444a4894f04062812503c80706be1d1a502c73b0fb127fe08b81150a2e01cc02889491366080c28449f592e21fea284c7d90fae0e2428449b38f461e7c1c489710f3915163c884550f3d145e028811100ca12f428b85450eb223b437e89ac8a8b145c2a280511292040c0328115022e27d44d9805f0a26161c2b989fd0dfa12f44fe88ed13fe280e501820311c5280e10187dc93ff1e5c27987a3017e1e9a4fec79b04061f4a4fdc4db076127de3a183890e7d27d64fa81af03621f4c37e87dc93eb25243cb879b0dfa247a3b5c91f0ed526ce03284bd136624743f78a0f0ab126ce37e84550fde0bbc3f6491b897a246a4d8c4bd0fa61f6447683890fa9258627983890f45145e28b8961022a1d1639d87448ed71e5c0d887dc8a2f258428b80511292047c3cb87dd0ed6238e21687d48ed701444a4876b0206258428b87dd0f2e06c402f8065097a0b9c47182590fa12586028894912c2145c5088203135b01444a48111131f26a43b249618226045c4a7c733129b0d7c3d1491f835e2822471c5110b22155c12780130542280c145476b8a2e0bec17c8117100d145e2a28065097a115428b82f305da0b8c3f945178a8a019425d8455089e0fd402889490206) (ReplayFast.packedGroup 6 0x14418284bb089e08bc23c8471050a106c0f087a88abb000c4c2816b00061ec418287ab00a20b7c10187908ab312f44ab455580be14442c8852701c2248c0ae81d51401151e02882de8a8b136c20086cc8003017c28885910a4e14342d0852d09fa1de43cb803d0002057410a81be835708cc0d587ce849f05d40b8813502ee24fa0b5c315024b24bc001c0510372000c4a4816b05d2093c2aa8a05024a162417b87dd0a89049648e80510a8e25f40924555849e0ba414282f30a8a247c22a852e8a8b259c3f9424f85d20bb417882eb12361bf4385416b82d6093c0838935136206ea127c935049e05ac001894900a2140c2aa82030a8915563ee87d68a8b1f743cf450387fe080c3eb83010fa513be1fb880106021fc21ffc79f06021e6a1fbc305061e1fb2127c93502d6000c4a48051049e13bc28183f7000625240b5824f09de1dac1ff44ef837212ec22784550a8a0fd43eb89f50ffe06bc156896e849f05ac001894909de14243b5805f049e1f5c18187d8849f05ac0018949049e151c18183090e3610b43f9450986220c143fd44ef82d6000c4a480e100a213bc3b583ff0a071e5c3eb8589123e238a1ffc05f0406144c2c3857301c227ec1ff44ef86160c143f987d70f3e09440d7805f09db280c28743f78006252402884bd09760ef42a3416b941224d40b58a1e86a31e8c186879a849f25243d1850d0b4215741a8416b80062524188830f037605ac4fe41bb820e04243ec416b89da017c0b581bb035e1eea0ddc00312921e540b5c31100062524276805f089605ac0f281bb0ac206bc39d41bb8fb206bc3d14003926a000a071c1bb0f4500164af805e8007014400180050fae022407182e900cd038e00180050fae014425e84bb01c614243ec40e3800600143eb808900a204240338003000a1f5c3bf82ff06020c143ea87d304661624128840100be14442c8855705160ab43ed40058006014425e84bb000a0ba41de80e2824b12f417482e30a5d038e17484bd01c6247440382fb05ee15643c640e385d212f43e288ed08aa1fec17a87f2800b001400184ef01c212f423c847109760c0c186831106121c6c4b287870fe6107c20086cd085a085c3348697038205c2002c10700060014092823300be144c2c3857301c6014412787dd0ff5093e08380e113f50496028845514361e1c3cf81b302721e02002c10700060014119805f0a1a168428181250fde0c04101879f0ff205d40b880190016003c0bb8049014e03cc059872a824b038425e847908e212ec142841f024a1e2c3c784db07ee1b32092c10700be14442c8852701c212f425d80e308021b34101821b09b61e8c4b6816281c7041c02f820307fd0016083800306160c1418787f30f0e1fb412881b300be14442c88557000a0a2c15687fe800b0fec3ff4003800a000c17484ee8007000c3bf800500a212f425d83bd01c20c3418883090fa616243ea840104a215544b54003800a014400182e905da0bc417587891235000e0028051097a12ec1de8107000a0c34188823300be14342d0855d0006038c3c14003820e017c28785a30ab614342d0850306120c340708125054e1d9c3f482dd085a000c3874125820e017c28785a30ab614342d084fd06220c3418480e1024a1fa450982dc824b080c083805f07fe10044ac40058abe183c09280050fb21dfc084805114361f6c3cb82bf035a27a2092c4bd05de0bac09240058c1e157c028800504661e3425e88ed020e017c466824f04061ed2127c29b049e0a423dac5130b0e15cc28785a30ab6041c0708a2107fd1e361018a1b0f3500160838051097a12ec3e2844f11da0fd450d80050f1a041c07081b300be143c2d1855b13d20afc16e87f6800b041c002878d8f1a0afc3da8778943705c450ac1c300cd001600281070366094a307c55f01c212f41748a1b0fb21f4c08488ed061e1f54119858900be143428785a10b46140c2ad82dd0006183c4f78171142a1c32510c9fb05ba1fd250dc55f01c2286c50fc31514211fbe07084bd09761fbc3f88a1d89b618f250dc10705d20c2c18787e90f0606cc02f850d0a1e16842d185030ab60b7400182030e1f1e6c4f781710e1e28560bb804c9427000c01e455f8abe2826028808500cd1c0e3bc89ef0e05157e15382ed0abe1f643bf8109141208cc4f44a0985da038418587d504a215544b583fb0fb515562aa8a038b46156c16e49ff8e1a27bc3cb473180220b922afc10705da01442af805f035e06cc3c5877906be05d4398800f0195157e15382ed1199038607084bd097601442af83bc93eb093c12889ad0fe526ce1e187d693630f0c49a87d6935b12f4173455f81c20c441818a10835706ac0da877a8097006402585050b46157c071496586060c343f6495b87861ec24a3c3c30ff31c4c4f7879e8fcb1e9c4f787168f8b11e423884bb13591e2623c84710976113c4be841a8f0312ec5014767861a0c443f8471b86060c44400435192920d44277c05112c90d4618180e30f3d001e28785a309de14342d084fd02ea002c0078135027a1d9c00d8007007a023415582a10e361e241a887808eeb10040ba813504a519a60db810700be14442c8855700a212f425d879d0ef219a4486879a8cd3014425e84bb080225ac3cf850986060ef21ffc5110b22149c3d389490f1e084c1198051142a))) (q (q (ReplayFast.packedGroup 6 0x14425e84bb04660694492815b02160384486873c82b70424001804b0466069425e805101e2024c4928509000608cc084804b034a06f40df82f505ee0bac0ad8800837f05c425e805101e2024c0878925037e1cd4068871e837b13bc1ff41a5800201443b281250e9e1d6c3ac874b05ee06944be80e0834b01c4000805f0a1a14442d085910a5a149c0d2872f03ae0a4c0ae41a580e20694007817302ee06f20d2c0510195012e0018109034a2524092810f024a12f402880f101262494142852f03c6142425e805109760ef449284bd00a203c4049893301e6111c2af804b085a13e20f1c125097a01440788093124a14240d5894d085a281a0d5c5590e8d069600181090466069449284bd00a2183a0d2c2850a5e00042618765024a1d2c0d2895d01c10696000874f00e21dd20b5c5f1042e17f2001c00302120144507892e821f01444a087068007042402884bd061e078c49280f10126000c0d5873c8007042425e805103c603c4007817502d6024c492800106220384182810f02d20fd4001416b834a13dc3c8400380061ffc3f9899f0f61043e25e80510212078c0788093124a0c14087874101a21caa087c10905f20c140b5810e83c7000418880e1060a05ac18782e90e9e1d743ac81a90a2904260008051097a04243aa81e3136d13be25e805101e2024c492842d0abd0ffe25e805101e2024c49285548213042450441258002263a084c051097a15740928949021213bc1ff842d0cd21fa418087f2821304244a48561097a0144078800f02d211e423882850829158600080510eba1d9448f89a8824b00042ae84470212014425e81250cca2494078800f012605d42b0866991da247c3f646658eba0c043ac44478002014425e83030e360c243ae87f301e210b400781750f3d04962ae800100a2111c48f875d024a1fea223c00101c204241198051097a111c492860f81e2003c04981750ac1111e17480010eca1d2c4d489ef02ea1bfc09a806b088d15862af8555085a14222afc03b133115760848a1e8ab310b439945558e8e151e068872c800701cc17480030a131cfc068872889f3250438b44f38f4e10043bc44f183660eba1fbc1b30ef10b7e1fd876282130424000824f936e1d5425e805103c703c404980d10e49042622a816b021228220b5c00100a201ac039871312821d72084c0010622038418782e9021206bc22a816b0002014425e8759124a03c439e809303570344393410f80020c4407082e90a29042622a8109129200043a689250e6612f402880f10126034438e410983c6000402881090f8a0a1450d84f30f3e1de43d282eb03660afc4be80e113d104260f1800106220c3c087810901c206cc0d541e380d601cc3fc41ab85d200040b5c5150eba1424092c92506be1d02084c00100a212f43ac81090f35043e0008051097a1d2c3bc810992c603c2070c10b021e1d0c4928760800713e44b5400180a20384000806900e201cc00181090f6225c43e589a30f9e158430787ac821324d4001c00100e204944f3812500a20004038806b00e6000c084891f0d52080c092c0e1000201c40398003097a12ec092895b0f561edc50e87b2824b0384000806b00e6000c25e84bb0fca251c4ff8125129228743d14125800201ac3818073128e000c3f2805100d2019c070800100e201ac0398003021212f423c847109760c0420f87ef08021b3409284db055a2012092c4bd063a1a9a001c125060a1154000807100a201cc4f38002824b0004039806b00e204263d887d704061fe2000c00105d20144507812481c72804332400785d20b7a001c7b10f821e42000c00301c2156400085470f9e04140d58007007612f423c8471097618f4220816f085a239431c4007800600042a3810503561f3c2ac816b01c2037402884bd08f211c425d83f7000e1f043bc863d088218e420f828509e625d44a984f100bd001e0b5855900020fdc0018547020a06ac3e78303000e017c08480e2800f014425d8001045e0754115823102d615641fb83010606000c2a381050356078c12780070f05151e0018051125e145e1828a0e83b308bc0ea822b046207621fbc051097608bc0ea822b04621e7c4a4817102ea1e1c0bb8135034e24fa000c3f702d6157c2ac80030002252427b84bb0a2e080c3eb8305089e1bf41fa87d30ede1f6a28bc94909761e7c182844f0dfa0fd43cd876f0f49000600083f780062612149c13502e606fe0bb8920800f0bfc00382510f0900060b5855f0006157400081a500be14342d084fd037e080c3e9877f0272145c14987d113561f6a0dfc16b0abe000c00081a500be14442c885270a1a1684296855901c21e1c3eb892703aa28040df400182d6157c2ae83f70006014400082df0f2d00062aa816b0abe15741fb8559000606a42a380010f4a0b041e587a08abf041c4d981ba8abb157400181a50ab2038402f855f04061dfa2afc5110b22149c28685a10a5a249c4b481d507f606fc50087da8abb0a142aa83050f8915562ac816b0f0e1e7c3eb81b302ea05c4083813502ee15522acc16b0006038402887b10aba157c3db85610f5a1564307c3010f8210b43c84561820a1dec3db84bd08f211c41428401083e18e22afc55d02d6000c3d8805109760c143e0822f089e1e440ea83f50abe28143bd83c3035a1ecc08480048abf) (ReplayFast.packedGroup 6 0x11f423c84710986044c08b81f7017e033c0868050819f045c08983f505f21de43d187330712075c500821d02c102fe00180bf019e014205fc4c70986067c23e847103ee000425e86db0f221de43d187330712075c05f8646821b0094230897f0835001650b8003000a0604082410985d62632082c03b019f080c26384c3033e12f43c887a30712194405fc701009700a446940058002080c36d40038002000c08180050eaa1d6c36a874b0366012c4c7876513c627bc0b8817505ee1d2437f817700160084038806f0eba286408988d90e5e0d6c3af404b8e9606cc3ad810300ca12ec22a844f0eba0fd4175804b13de05d437f8135011d012e3ad84550eba0bac03284bb089e0fd43a580010daa040c278806f00961bfa047c06f04a50016002800308fa11c408981f70f76022612581fa80bb00a4477404b804a23ba002c003022e11f4238805d03ee0014025828508f202240ba80131422023c20b88c6811f000425e84bb0db21b4c37d88c90dea075c047408984061e9c3bc873303ae02fa002c00308fa11c40028785022607dc39f81d704061e740b881c1003b19dc2ff4005800611f4238805d03ee02244f781710382038c08b838900ca12ec22783f508aa040c38a801d09ea1e2c3fd81b300de0012044c003022e11f4238805d03ee012c1428109040612f43bc896103ae19ba02ec1130005012e001804b0fa6044c3a2404b8006045c00180650f8a0184101810d009604140ba404b80ba1e8a001c04b0002000c36a404b8096000400186e28097012c26180cf08b2022418080668007000c0878174819f000c0ba89e313de05c40bb804b020e043c29780cf021a04ae04481258606019a087c081020904362388479083e000425e84bb0db21bec37488c90a8a1bd2025c00314360c3c03181750002012c08286e28097012c22a800302e205dc0ba89ef13c605b43e283fd00c604140674109897a12ec4fb86bd043619ba082c00b007d033e00086d90dde1b5c36781b3004201bc038c9790099000e001804b131e041c3ea80cf0f2d012e038875500960382038c1bb009725f4025401d871227dc0eb878a8007000c00e80710d51033e216858880e300740018203131d000e00e898f08fa11c400181f7097a12ec3cb879d0ef21ccc3d381d700e20a1448680bf897a12ec3d18961011f136c33f40718f4e12f423c847109761e6c20f84f30cfa1a041c5838709b210ac21488c2803b000c000801d0daa0204038872f00961d641af8760803b000c00e808f061e01440408066811f012c10185cc803b000436d8081003a01c61878066803b1ccc02589a080070074001898f00e2014202dc08f11ad014600082030dc5000e04280670002000c03886d48083016c064400386220004020800300e21bd2020c00100e21baa001c01d000601042d1852500e20142047c97311a501c6065805b8012234a028c30f00021b643748139019e07540b183fb0df101061c4830f05d2156c10187d304a20b7200ec00300021b6c3ce874d003a1e9c17b804100b6017c02880010db602043a684c50f46017402282cb00e1016e25e84bb0a26161c2b989870f3a1e9c17b874d017e1e5a020c0010db61e743d382f70006016c02f804100a30f0c028879e8083000436d8081098a1e8c02e82850602140c0378705004a0104038c2cd079901763d3847908e21e6c20f84f3011d016e00086db0f4e0bdc04087970a22144c2c885870aae15cc02d835104a213cc145829b00820024065405b85ee02fa023c02b008d007600086db0102019c3ce84550f3e0bac00086db00060c44187801d00be0146037870500770094496401d8f3a1e6c128874d0f460e2417584ec8007000c0d781ad0efd000e1fb87968003000c0008051129200ec0d28941127a00744d2892b0e0100760008003034a0414028803b126612ec115822f0256019c18881eb003a1cd408687b28077000c0928001821200ec00e805b00ba000c000805109761d2c3a7807102e205d40bb822b045e04d44a240718002007402d805d0006014425d81d90e99012e18887c4803b000c0258071003a0694506810480e301c4001401d8212012c01d84bd11da000c000874b0eb21d3c0d3801d0f9e0bec2008943075d01c60388935021d012e001804b02b626740018051097608bc0f087230006014425d822f03c2000439c41a5926a000a0adc0030096049602884bb045e078400087528097000c23e8471009601c4492810f13c224e411f81f280e301c40018001138d012e001804b024a24944c141258006014425d822b00021d2c0d389af0e9d012e0258109924a260c001404b807600043a7875b0e96012c17a82eb0ec20f0c3ae404b8002000c02884bb00be250c288874d0b22149c4bb403b80060004028847d08e212ec115822f047e26d40f940038002093c0848003141a12f4476800100a2130c01d875901e200444ca403b897a0144025803b0e6203c201dc00100a212f425d872f00760d7c1de87608097014401d89ad0022032a01dc4c31321007625e88ed000201441858a0b135a004412c890f0eae1d3c3ac874b0e9a00741508071007a13f42d0852305be25a2001c0030096252409284bd00a203c404989250a12000c0258949024a12f402880f1012624944a481ab0076151c21689988097012c00181090002)) (q (ReplayFast.packedGroup 6 0xf9a295c32b069114a6194836b0691149e1a48525839e0b7c2b54523827605a228fc0850496071a28ec0850a3704540334515810a144e08b8066852f0c3c14b4511918212b2287c3d307d1143601980b88a13129c242405580f60152282c3d107cd140e1d284d489fb0e940c044f9894205aa05ec09301d102de05e8009016d13de23f81ae89eb0ecc17044f386fa139a278c43908c113be21c84d489db121c141c20f0876135213cc279001a0a0a275c25904f513a647e84730465139e1d0833103c51396198816c89b709c40d244d988fe08cc0d7803704b609ea260c267030112e613888f4896f123425744b587b60f6400a447d866206ea236c44d08ad11a64e2823688af04b40938066888f0da4214442b8a7e147a214c9c1095d107e2cb84ae881b00240aa440784ae0b1414844018062014a092c08702490ffe2448158814303a407680a103750b46168804487fb114c26a43f7880e103424243ef810a0fba1f9c4d108b10fc61d484d484c7098c130848487df00b41a843ed849213521f5c44d03d50ec60428243038d0ebe08f8066848b091426a4395801200fa1c9c457119504ae091812a8723048c46a438f806e09ea180c30d052d065e1808290832b065c0ca84d48717095c13d4387802609f21afc48709a90d66268846086af095c14c435584a614c21a9c029007d0d4607e805286070094029419d864211820ccc19d09a2066212ec07d00a907d612e825b090907b60f6847703e90bee24388da8003000446442a3857a0a8a17cc48709710bd62cc853c850b16a414242f38aa6154216fc5530a750b762bc856885b7162c2c242cf8b161602166c58b0af9094e2d88252859716c42c142938a92158a145c5ad09810a162d384c084ab16ac26042538b1a11a2128c49f0965093e25d8566846712241f6422f897613aa10ec4bb09cd07ae25d84e483cb12ec27441e389160d520ecc4bd072106fe25e8392837b12f41ca41bb897a0e3a0d7c48907d506ae24483f2835312241f741a789120fc20d2c48b06b10606245835282db122c1ab416b890e12d20b1c487096d058616d800482bf00044c9415b893e23f209cc25f11b9043e01488ce821b00ac167410b80021bea084c0010de5041600086ee81cb000437540e380021ba2070c0010dcd033e00086da8193000436c40bf80021b52046c0010dc5017e00086f880b7162c29540418226010200fc1170779001649a8003800a000c00084bd022203c400488d30dd61b8c088893301f203cc4a0892500021b7436989970d9e1b440d4810b003e016c02485050b46143c084805f0dde0bd41e186f480b700040bb817b02e21b6a002c005000612f408880f1001e277c0b3401d80220a02002c4bd000604440788009010a249423e847103ee0004002803f0dc5001625e811101e200240428925000a00fc00bc0010dc10016042824b007e000436c86d303ae0072001c0031292016c3ad898f000a1d64179808d0e9e1d543a980010daa01fc4a4874d035e012c01f87490012005c012817901921bfc397806d021601c2046c05b0006000404686d480b7016c00180cf0f560004371807f12921e5c26384c3009600fc3b8819b004e00944b981790e4a02fc38640cf80021b8c046c07f0119032608981e50191016e10180031292016c00086db00fe1e4426384c3009600fc0cd8027004a25cc38e87050e0202fe07a85c880b7080c02d408d925202144a484c709860234125804b0342071a046c08508fa11c4477800b02ce05a40f889dd0117044c033405b8006252400086db00b6009c014802512e611b4015871d0ed21c143cc80f50f4a0f8c2f0405b8002252447786da80a3018403183bc800b0c3c37e4003800a000c045898f0002016c36a4003800a000c3aa82f900a21d3c00086d5098e12ec261804b00b61d243a6819b02f205aa028c75501c21d3c3b0825500021b54118804b0e92043c01d86fe800b000c26180050faa02344ae8050811b0144045c117030101463ec838900021b8c025805b0f561dc426384bd09861e5c0cd81790bed001e0148042800b001400184c312ba000400386eb00b6285a003c0bf000a000c000808b019e014400386f500b701fc025810d007d001e17b82f9020e11f4238838909b6038c0fb811300b600040038079026603cc07e86d1076202342bb80e50a921472003c997000d033e08280ce81170be4083800108fa11c437d878f100e0e24071804b03aa07dc3bb811311ae04dc079815d0a5215d428d808b01c902fe002800305f2041c0008231017e1bac3d787f5009624743b9810f00761c4205fc003000a014409c80bf0076000446486f509b612f425d863c8273041411882f9020e000437d88070096247409c803b0e2d04e63bb810f80da05fc491410580021b7403f804b020a0436005802513b605ca082c001007e1b72028c003021a0414028410d8002041436d40cf8002041436e40bf898e130c49d8170800f0ec402f89bf0ae5001600384c3000600140ba813500260be423e847908e212ec0328113089e07dc1fa80bf022e044c00086d911921bd43698a0102be075c10e40078986131c001800502e205d409e81a300f2002c17c8107000e019c18280cf125a05c40bb89551241033e000892d0db902fe23088c50835001650b84bb000a019422780610006) (ReplayFast.packedGroup 6 0x1e26018875a8d930e8c19c80e709ea0e8c0ec80e70029097619683290d91065621c83d9035e00c621c84890062169c1d3825d032a277422b414782de051a3c3c4a70f0a1212333c2170ccd097612e89e508c1185e10b89128c13182410a86168bff086c10b85fe8b0b07cc02ac09d090900c6018858500aa161412e84f08f0b07243c3459d8b3a135212ec03104b91cf6031844e8b0b16140c887850e7a1d523c3c1cb00291e162c28191041e10e4244877908b616762ce80028ae312342b844dd891a13723c1c201002d199e10d86668b0b00c41078439091208cc23c83d90b091a461b886908f030ea445a8015015e078a04ac095012e12123bfc1150455051e0e68217028d16be2d784948ef70ce40ec475984021d623bcc3a709a91a961b5836f0d491a461b586908eef0cdc17046a386d61a8a260c49309811a8e1b786a28eeb0b5c37f803e89eb13d40de4773879a0ee422b472583f605aa2d2c4a10e350e361c685a48d9b162426f46b38d760e64359446d88da07aa1f3c58d07cd15be1ee86cc8a1f053c0e944c1829e10dc1aa8327029e124c0e6853705be0b342cf83e9098212ba1a1c58d0a1d04ae224856308b604ac22c434186d21c9a0e9c72506820d0c0e94363839e15bc1b1477183f6154a2d7c5af039914b62c6852c8edf14cc28c476b884614123b4c05d05a91d9e01b81548ae322f4257438d8ae20e323b2c037122209ea391c0ab0e451d8e18482e08ec3113418e8458888f1244223475f8872169a3aec2670eb710e40d5464f886a193a318c00b002609ea284c48907ae142230dc631084a186a0edc49303b51d6606581ec8eaf0c24185871e8eab09641704753886a19623a3c3270e8d1d3e21c835e8e9b0eb42d1474b8836105c3a4c30f0521162e24a82190b151d1e385816c8e8b052c4c4456f8a6615ba3a1c25905c91c0e21c854985fe1c0a22ec4370a910f7e25383df090901ee03d845c8bf7053c2fd4741899e1162305c4270c151cfe0a785f68d8b123424786c48e570f5439541d383a6143a39ec2ff0616117a34bc4390d2d1cee21c84588e7310cc35746a988b21aa422f451188661444293473588761162399c48f08511cc60558464883b1654053841c8e5f14941a6472d8b6e0732395c287084a0db4257859b059e100a24cc49904a51be61ea84410df1074e29d81d28e53052c119472793da22da392c4af0b2a15ec299850f068a074a391c5250a511c7e24e81ea8e3b127438dc38111f91c36247870c8e2f169c20c85ad1229194e21986528d2f004c00686968e2b0c8422c4653886a194a389c47503b11a5e13282590d2d119623285448e23241c25547038e060b82387c25900291bee17f86fa8e1b10842564307894a079212fc25f060e0b8237fc2d300560b5a2a1c6ff095d107e2a1848d083d13061b384c088d30854234470b814a073a383c0ab039d08e611c84ae8e0b08043b64495892a086426f470187aa123c2c78700828f051c102470384ca09640d747018b2a12b237fc41d0b290c0e24e83ea85470c0c15146fd807e0b5237dc30b08b90826104814703991be6143840288d311a445b46f58222019a379c2850b2a26e2377c49d03c91bae24684288dd3270425845e983fa1f1a2b4c4210ad1173603f8044862b0c542e645ab855a16aa155c2ab0bd114f61d2853c8a1f10cc287411981320462373c21912091b8e0358a2285cf12f4077801101da0194173811b00051b8617182e1066209640b646dd861a101a0c2c14f03091b6e1bd83cc8a5302ac29446d9866213f236bc2210af11b56007800902b11b4e03e80568bbf0e641ce85de8da30e940f145cd854e19ba2d6c4a707ae1052181c30311d10a8e1818833054620d2181c5cd0b5906ce134861882bb04dc0d9815c80ef01dc18146cf873e0cc40ec40f7873603da366c3df002916de2db814f0b811aa621d81c68d4f021409981c705070e9c1414569891e0f442b484ac89bb137445d84ae878b0f1426a469782aa069a340c565068d19fe00b84d48cdf19bc15982b9115119f60978200848f091c100467788fe05b22d5c2a50b5519be44982bf112d19a621c855c8ccb0bcc11a40fb81f6014a323c491095d183e48484ac8be3091c26a45e98bd2225416088968bd30adc15c88aa85570a8415682ab1145173615582ad054e22ba2dac4bd077916c60b080e48a570e6429545ad8b5a0af415f88aa8b5b229c16088a88b570a7c40e45a987a610cc1f345a787ae08ca1f2c3d107c9107629981d288331074239841889df122427745a3891a13722d0c2171215166648484b08b2f10e40d74591887a13521aac3550399163629d81cc8b1708d42c4c2f30b69161e29981ce8b0b13541d4827a8b070e8c26a458187ae106a08cc119019515de01285768afb09641734579894a08722bbc077008515d6185826505c10b2e16585308ae7029c05585e88ad316542bd83e48acf127447e45638892128c0f545618a76073a0e8c56b05be0742293c3d307c9119623285268abf129411081e48abb0f5c0d744eb846606bc01b84ea8ab709b413a8014803b002400e4559843208da2abc03100b1155624c83d51185093e251824e8aa712740b54551893e05aa2a4c28b05be053c0e64547815615160e782df0b3e12ba29ec37b030114ee16685368a5f029c0e7452d87a6)))) (q (q (q (ReplayFast.packedGroup 6 0x704100802d0912122c0e0872100ba1db404c87c7021a02ec3e683e301561aba04cc09913e211ac237873703e20d741ad81150f7e1f24041c30d142900b604c802c80930c3c3cc841100260a62016c48b0171006e24381c10402006c04c848b038200b437689f101a21cda01ec00b00a500b607e802c803700f403980830316006c0e181c102ee09fc07980490592141a079c4870402122c0798133016e1bb406881130e6d00f6041818b0036121c24581c102ee080413f87c300d600f427f8981009203cc05b831b0dd9062e041818b038209fc1a881910132070c0e08177052502ee24380ba852701cc243848b0dc6142c100850d0dda0a4c06883190e6e0ba40454351838202640c884870916080428686ed0f860c6e06b82a987961f1a13fc48704021c2205dc2010f7900b601680ba83af00dc1404191838205720c5c1c10322057624387048133121c0e0820101320aa400481c302ba01ac1a8870882bb057450a80990552122436a876d003605dc008800905d2122424580b707de03cc384831f00921f0c285829306360a6c159827f0f79057615484890daa1db400d809901221cdc007846b08de122c0bb8065016e03cc28e80fd03e21ee4384816700d601243be850703ae266c0ae40998552070424382010dda1b943e384cb08d613340e180d10e6e0264089875102660f04236810103161e4c11582030f7117a624385e88ddb121c10087208dcb0aa40e084870402035c39042a98012070c0e082a8855b0c3c14c42a9807e1b7a041c1c305361bdc40087f901061ff43f087eb055a011c376408390021fe43fb87e70fbe0aa415687e301061b923fbc29b0fed1fe63fc88010dee0a6c244848b04f21f823fcc7f910020a6c3fd89cf0dc91fee40282c10dee07043fd480590020a6c244848b04f21f9a400c4870382080440082b90f9920060e087f90dbf121c10086de8fff121c0fe87cc8ff7121c10087c707961f0a3fcc29b01011bde14d87f905620acc04086f68ff30a6c244848b04f20a6c3f382bf01021b923fbc489091609e23fac0ab0bd51fce153829d1045020604080448fe30e74358453d916e240445944f784e213dc29e44db874a0dec26d46e786f61b422acc5590dcd11de23b8481082919be156866e878b0f1423047ef873e06f21afc43b06bd15862b083a28d9b12ec26a410b842e1b3408547418e820f323f6c13703991f6e21b87da8bdb02ac2f647e98a2a11623f2c32308c11f7625381f687e3122c10783f08b0b07bc0f9811f0b0a032a3edc14f07cd0e1e00583868a2b0c4428a47d9891612f41d084d48faf133c269819e8fab065412c80028fa700d40c047d18126025c0ec4589875205b201ec06b007915662c485588f9f021c1e6457d86fa23f21c2c3090af903ae1c280ea817f0b9c05f42c38586273a3e5c2ff0ea90b46004801104f9020e04182d08287050c0b340b9804e02e22c3c39f076a0762231c0ab0b0d0f9e4c4846307cd1f16056839d08c91f0601b874b02ca05523dbc3a506421b6a3dac47f03b206f413287628f670da43d384b68f630444074423d847a13522a2c4910a891d6610987588f5f02b40e747ad854222823d5c3a911ed0d361ce834c8e8f14cc1298285072e1d1a3d4c43b0382116a3d3c5950aca23ca3d2c4a7046a12040fb46778cee069a3d1c4390f4309c42ae4799882205a2293c4bb09dd0e8e219852681cf0e8c07340ff887a03fa05ac03511e202d23c1c3dd05211c0621c812b8256093a355c1310d491486053854487d71134033432b87720faa054c39b065602a41a4852101ed1a9611180668d43113c22c42ab9096205c0688858853f0aac40f829f1069028e23a847701451a6e1ec826f035d1a163cc868a84f709ec0d5467f88821a12207c40f0909169e091822a846b129c20d415185ca000a07fc3db02a208ca018c12f040203fc1078031087212241d3823502a6237c33f40f1822203c20c6c18d0d350c9e1718002846b10e44ec817d87b61e3207fc2350cd20c9c13784390b4e00dc1eb817d06ce04bc244815502761e0c3a5847501fe1b42193c765046b18a4097817d046a1a94244843906ce1e0c07f86d1064e1aac38084250d411aae1b686aa8d4b08d4352817c8f3713d43674235891210e4097817d06ce1e6c3c1860d06ce03fc08586d10a9a11fc2998234830705bc0c147838ef21e0c23d84fc8f3705f4097860d0f361e7e4dc879d8b3e0bcc085479b86d2186a3ccc3990d111e0e3c887828e53112c22b417d82fa18aa165c2cb085d05f60978629096e167c17987290c1a12dc2cf82f30b2a1504299817c8e53042c32442358e5207320bec21702f308d40e68179040905ee0bd886f107a05f4433417b82f605e40bf883a82f720e40bd88648df7085c103469788721bec34b47978052237a3cac2e107b213aa3bdc4250c89039e073877a8d2f1a5c1704765887219a43b285a68f2300ac46f478f8e7a071a3c6c43904651e2e03181c68f13046c078440d801e1032341c2e507b209640d3459d8382068a2bbc45b063e113a13dc27b07b208ca018c12f006106564d6800281cb11ec26a403181ca00c421c8789005e05541ed81ae831b0854341410b842e08da072c0310cd215dc21c8489041e06541d3877908f212f40d382e5031a167407280cf085a042a14fc29f104d) (ReplayFast.packedGroup 6 0x112c07e804900aa0f0419082d705a61bfc015801d04b200fc12d806100a20e7c1ee4055811602e407e80490896112402a8099078e027e19080bb0ee90266241832108ae12441e6809f06ce076408c81b904721a1404c86eb07321ce208cc6df0cd6191a02ac0b901160c8407e8409009212a41008449094e046426284cb073e121402a877f03e1015602a809d00c20cec006825b0df9046605c844b01160c8422b80fd009212a41008449087e129c08c81f111ae27c400e82d48233084c1908121079903f605c84490952080407e81cb0efe27c40f640fd8952080405c844b089210fc25381ef03e6046408f83af0196004404e819701fa0e7c27a4197842602ec090c3670ae218aa05cc08b0e2a10ec190845f12621b842f486a68117182c0458367017210fc224869d042e15c205cc08b07820484317808b06ce0e942b1869d096e165429980b908ee065c38585908243018c18f86a88173158c25384a9040202e408a84a7095208042b180b9022607c205cc22b00ce07c419280b908bd022e317827d04fe022c224869c811718bc13e827f089610fc254808b07560e9426b85a30b6614cc09084830e16078a1eec3bd00ce04b407741218b4e09f424584a7040207c409085b500a909fe2538415032e0ccc12b84fc84fb0e9423f83dd0baa09f427e408b874a129c05d83cd063e1b241828457011608040f8827f0396175405981e28d930e941e6831f0176129c033808b022a08040f8827f08ee0b0c27e44178832105c1868782805f066c017819e86e70dcc2a34197832e0a4403186a88c5f12a41ef83830c5d1a7630f84270c8519ae32985950c42177c142462f84f212a4100835d111517563e981e288cb194c14240bb810a0c9405d87ce86e7109c1b9862e827f04fc0b64399815611941ce83990ba9025619084b9012a007a2d0c44b051e10620e4c1c9012916261b8839887c70eb42d04399865202ac24886470b2a15941a583e30a850d261ce83990bdd02561cf84bd09160dec273803501261ed404a41c986f6072413586d883930dec24584bd06620d240e480b10f010d2624584bd066207242c4827304d6167400a41d1865202b40e883488bb31c442ec46638df61a722a3c3770d390d461bb8546842b08541a88662842b085410b866a8abf1b243b144ff8abe13fc36b472189161eaa237c3d1091e11ba2a2c0a70a8913061e984c08af310fc2bc821304091c5e3e880348e230e6c34f410187760792078c0f102010d8e24d836282b312740ac871e8e1b10ec465831a8e1310ec095470583a214a2369c3b50b0e1ddc0df407b8da601ec02b46fb873a1762236c4a508d91bde05081be8ddb229444d838910bd1b9626c81ba8dc70ed40f540a9848602a202ac055019515161b885448db70e943664363818a0d8a272c3a109c91b462be837d08ea1b4225cc3a50db50c561d283cc854b0a9441987ad11510a9618a82a510510dfe239847506fe12e22c7c533039a163c0a583cf0f191b862648458862f0e7c1d2833a85d7132c1e6404d85d60c5c4e8804c8dbf10ec0ce46ab86f60e940d244478bba17942ef84468cf3045c1e6415983ca0c141e6402f805e0562140c30b05c107de4fc81f6805700ac140451586d60dc433c421d843a14540f242ab8d560aaa343c43d0d0e03fc2ad46c985d21b82357c20f0bc91a8e031869980ca04ca349c711039d1a1e34381ae8c17182c3084687896a054c0d5407185d601c2295c0ab0a4b149429545ed814e17b2333c6890f8a174a20fc41f0df5172e3ce84b681df03bc0de40c38742030a152c2a50fe5060e21a81828b3b003c2e5447d88761672200c3a108f90c16043830480fb01f420045e989861c522ebc43b13b114b6219852c8b9700243644185886e06122cec20b0b390f7e1b886a2839307241ef459184ae09840b6407980f2100207dc07901f504fe019813e806b02cc05b80350db115be21c844b051e1c5a057c0b1015e15ba2b4c43b07e1148e0b4852307b608ca0e2c1c508721f92289c4490dad0d5e16c835705ad143610687d8871b0e6c06f838c81871b643e5847c8183030c06089368a1712242c84305860a146a283c43b11c1140e245850289ff0eec271c13107d507d610581f4869b02b41a6446f8ad2099c38685950e8e164a04fc09f0f6110ae190838288271fa42304207818a0362086c10d03e503de06f821501ee10ac103441186fa2342207c15702b210ec4f9440b8902072c0e4855b0b2d03be07480ef023a06ea1aec35d0c490fbe131829086bb06cc310435b814e1fd21a8c21504361a1a0c8c20b0321036605380d90ede073a132c26505c90c6e21d81c108c10c6621d846085d3004400680b285930c2428942ab89a20932149c2ab0526211406b880a85270354069880884ff11d424181f083eb070412641a1887a069a0c8c43b0fb10636240847303dd062e09d852302ae1d9c3344145828624540d0410d828a05a207ec4e300a103ce205841309090346204840e8177133c230407380e6140205cc0850115026e0f4848503ea027445a833a80ab026c02a40a9822a1a9a04cc6930d3202a42eb40838cce0632016c0a70156172a00dc1c100361b7c24481c1005a020c2f4810d0096057405d87ff07c61892041c1c1090e00b40fe80410e6e0d741ad87bf0f92045c041402d890e)) (q (ReplayFast.packedGroup 6 0x1da41324055838a10e438a819d081612242ae84a70ebe15bc033826d043e06540c585810fba07bc02a82448097007421c84a90062012c1d2869b016a1e1403e80ff116a043c18d84610386010c1008699002e140c28481690135043e00e804b00fa10e41d280b5095200c41928053022e122418f810f01fe05a40218201002e140c08c809b887228540c7809b0465045e18f8439074a02d407f88b50d361e14284893d08aa0a442d6410f838224f4470410988721a8205ac00904ee02d40f840ef87361ae203ec01d009601f41128618816b1a6c24481af08fe11e4239813e80fb10e434d84a70cd21d7c1eb87c0809712a400e8031021e012c08b861b051a123403e8267021101f6087801d087202d423081c302aa001c22c81b9095200c402581170c3601f407f8169089e0c3c100827f003a06bc254818d04260e0c0774155803a10e405a8459087e043c25480310096045c30d807d01fe05a40d588f10d42019413f87590ae102d608784a9003a00c40258439063e02d408cc44f08b5042613f8234816b0c7c192810f003a10e424480b5000e063c3ca85b1072503be2b884b7053e167c332867e816b0c7c0878a1509520074018804b0c3601f421c80ff02d208cc100809b831a047c08c407d803a10e4244831b041607241bb870d07960422025c01d0872136407f84890952129c334875f07ae23c405a803703e613ac12b858102ea012c0aa84f100fa1f5c0cf80ef098e026c28481df07060a4a0aac01d0cd2095c2d6844b0ebe012c0c7851d094e160400185090a16077c0f483c70525043e00e843902aa043a112c4250c4d043e00e84390eca09ec00e84a900621d941468117021e099c13f8224851b198c212827d8fe2170a112c6c508520894194864e821f007425480310eca0a5408b875b0296043c13f838304f909fe1b6854684fb0a7c33186eb04fa02ac327427b8aee13c20aac013001a055413d41f583ea1dd213ec48d0a8509ce187877484cb10e40d5817d0ab5096e1ed81690319096636284290ea61ecc3274235865213ec1a3422b8b6213c2112c4b70dd61654340864e83eb0ab422c41f38872165c1c782328233120408c41f1835608cc13b84b483931e5c3c881aa823311cc08c41498f520c6c18281f48233148c0f941178ef6187a080c4a5044a0402085c39f09a90346068848d02161842068c48d0842042c309402b8056190a00ec01d01731894057c4210c4d022e3678309018d00ae2108644803b022c015801d025e02da045c02b011600ac094802b01a203cc05c812f015d02e605c831481e702e425c40d1805604bc253802b003a144c07980af062a09f40a4801f08960c3420a40af8056144c34e848d0636194c00e836701a2045c1d980ae81e70ba41d2848b06f612e408c813111d61d8c05987850eea1f74001833501e5034632982e9022e0b84063c331074203bc04981bc815f129c19883a10fa2100436780cb04be02f4057850d082a08d422980d1018d007600e802b01170c9418f80518252019a00ec08b00a200ac09781e70636194c289801d0d3a0dcc375401d80a200ac28981c9045600740f882d284571d0405d81290896019a0e4c08b0056144c1b380510636194c0e4412188be03f609488f880a300ac0a483670116144c254838300a2097c147812107560edc07e4121873e04bc090405180560524254808b07060d9c00e851305aa01441d583b7076603f647c845f087e137404cc6350b121b02028c09902620e5200ec02b0116144c2538279003a052407e80510eea07c6147801e81fb052407e81a482930e7c1e686790766269a00ec02b0a26022c13c801d0636194c1b382c50292072609781c903cf177c31041c98dd618d4295863c834b04a44d34149878202661cf84a7025e1ec40ec87b503c60262090c099037503460f380d0818f0d643d2824d03be0342045c0c709ca00ac289808b0d3a123424584a702920c7c1d2816d034a11ec23f848306660d9c1f7874b082a059422881210e42194c08b4149818e139404583a502920f040d2414980560c6c32985130d3a123409781490629031e063802b0116144c34e848d094e0e1c0e483ab077e0484273827d058610540978653087e045c2d185b3050a0db42ec41c981160e1c063802b0a261a7424684a705861f2c20081210ca604bc08b836704fa04a428b841482430704105843b005f05d401740c78242031c015808b0a26129c1d2812f039219e413e83bd121a078e2258414839300ac18d86530a261a74246814986ce045a090c315018e022c1b3802b0636144c34e848d0ca604bc08bc4290bb2109c29085c0818f00ac04585130d3a123425384e706ce12dc2c988b9018e0eac36e84e109ba084c21f845f08ee0b444fc89d4818f00ac367812f05a21ec2045c6ab06421edc015831b02ae0dec04580b98262090c1c8845e8117139c1c28003011611fc3734095894e07c40638066811709ac1398785024205940b88148805700ac05c8449011602542258117094e07241de4095894e022c01580b9089602520cbca150631048624588b50f0d046613982d9004e069204ac56308ae0252068c0d108bd03f6225828f01fa099420a40fd88960a3c18940d1925e034404ec4c908c1026619b833905c21ec40df4055898a0a341fb809d062d00ae04580b90892) (ReplayFast.packedGroup 6 0x7c04c831b001610ec08486df03861a6403e402184e21d6a005c01f01320c6c015843b02121e8438483f50916007425481fd0016083c1d480b903be08a43dd83fd005d002e00f8099063612a400e81fd005610ec08487a10e120fd414d81df045221fc0058021089600bc0c789cb030e245450a87d9107e21c4436810305c601bc0d6894f10f900be43f843b02ee0d6443b80f3005e01d4436813511cd008643f831b0536117c0f988870386272c0c3828f05e2019c41f8871020601bc0d889e88017007400f809906361c2411481df095207f4434803d06b2064c41f802110fe01bc0c488710016112c0cb810307ea05dc026886d035a0bf403882ed10fa097c43d404d803a007c04c831b0e1208a408481df095207f4434803d06b2064c41f802110fe01bc005844b02ee0a6c0b3801305c2013443e403d803a007c04c831b0e1208a4015843b03be12a40fe87bb0a05002e00e801f01320c6c384822903be12a40fe88690016007400f809906361c2411484a903fa04240ef887f110e0bc422f81c307ea00f404f8053142a21b441f8103036a04dc047400b910e002c030816710fa097c20c4061801605d404d402b80c2007c21d8109003a026418d802b09121a1c008859d05ca02bc0328761045a000c141402b81f2007c04c831b08760424057876100561c5421f80d0815f007c04c80fd0036018405784bb050502be07c80ae81fb0c6400f40f980c21ca405c40f38286059c09d819a8173026439a801e813f007c384831b003a050c0b3801305c2077c114887d110e026e216887081330c840844061803e042404c806100c60c8c0cb40998212007c04c8065063a0c6c099403d863a10ec22585a107e6059c01e81448133007c21d8109013612ec09580990172122434380ff00120044029829906421b7c1dd803f013e0b541b3826701e613541cb801f0bae052c00e8491095e16542b288f3021d03ce0c7878d022a11cc10e40b9803e026c08480b506e2007c21d812b01f2042436f81b9092208e205ac1c10dbd026e00f843b0212007425480b50c561b7c38a81b9087e026c348858b0a29026e2b886670432026a05ac01d021a007a057c109003e10ec03e409b832a1f140e94099887628541f5845a80fb0c84350401f813201f400f8109064212e41bd80af06ae0eec03f80668133042404d8439033a23fc084807d013610e43b080988137007c04d812f003a02e41b885f50ce202d434640b9803a10841b8818a8137194c00f83710392026a04cc01d095207fc04c40af86420ee422681e9045d026619080990556114c0904099864203f4230407d803e042403e809908721c540ce812f0f1d026600f80b880fb042400f8321013210e438a86a1061e01f419084f108721c54350830f06160c4439e84890f1e027c01f822b078e0fb204cc01f005602bc00f81090642026425c83ab01f215640d54099815e007c07c81ab043208dc2a6854f0a96119417a88b9037a026408b40af8212007c329801d0952055c07981ff015e078c0e2828b0b6e0b7c29740f3864212e420984d102620e941bd867901e60074254877503fe0c3447c824c822f1fc42f540f98c2210843094099843212541fc81da803f04240a080990752007c190837b0ee5007e084814101320ea419084b906f6007c33c812d01f20dec3ba89bd051e097c16c83bd069e1fba04cc01d0132093c2b18123022e089a04cc141021207d41b88099028204bc0ef84b70b2622e424681090642050426f843f08be1e2c498812d00cd07d62b7845683e7245420c41f18bce0e7435a41ef8d120e742e941e98762117a0f1c621073a17820efc01d0c1200742ff41d3803a16e200fc4e7064212e41d286790dce007c486847508fe078a0dec493073a17d428785e0828304240de848908721e8c380875f0296050400e81d30e2a10fc0ce83410bba0e5c1cd86ad0d6a12f42d784d504921a220e9c66d073a173a0e4c621073a16ea0a0c5f5039a10d40a041bd837a17d40d5862509260e5c0a784c103a618820dec653037a17d20e2c573016e211a0dec25508ba23ec29785c0835700743014195803a18120c5c18b0ce5042608486188317195405a868e82ab0e74056872e8293149c018410982120892086c4a9021904fe06384e68213042430c41258896117a08fc66f0b5620641588824821304241b6875f0e0212a4018814b003a124439385210b7104660de83b30abd045e251832b0892093c2b1822311f2049422f410f8e4e1812086c1ff02910426213862481970c6c3d481290a2d02d60b7853c8097082c386401d80960404252832b00ce0c9400e8439010a118204dc5350e660d6a048c473090211e423f8489021a0244065811f04b5015624786608097007421c804b01360c84350801d0872012c02a84890d0e00240ce81c3007e12a4190831b0402005c14186a28137007421c804b033a01540e1832106361a1c20584a90ade080428d809480ab007421c804b033a23fc00e843900960c8438a81c500aa0424187807d007e02d416a826d013502d600e843900961c5419081c500aa0424188830f013e12240ce830b00fa00fc11583ed072e0d9c27b840d096a165c13382588137007402584390642071402a819d09ee12240d5823304ce11e40fa836707da0e5c12c407d88720674190800904ea))) (q (q (ReplayFast.packedGroup 6 0xb2c0e7406b83f6128410040199026220c438886d107e21fc0d6801905de01aa058c4390e0611642ba830b0eaa165a023c00b07c2037c10780e5008e01540e08037081e15a401d805e808f037c05884a90402083c21d848b0506034423d8017008e1b9c46f40e581be083c21d80b10752122c072816c81bf1f6c2fa40b18162099c0528560816303fc1d483e10952042c0c0847b016201542b4815681630ea40c0833308f602c4245820101be05943c0410b86ce02942cc40ff817e0182079c5ff0c1103c61e087b1021d03be250816281bf11d406f40ed803a22fa073c53f0af1037e23f84830b09013e13c809e808f013c02340dd859203ca05fc12f00b102f61f080a982ae015204ac4930e8a00aa02cc00b0056052c21983e68057005401585450bc1015e00e879e805700ac04a843300b100ae04a84a900ae02a401581f08153015c04a84a90152179c0458433088d02a62198535015a188202bc095003a02a425f8056815310cc3794059803a1244256851107a6016204ac05500c102460558704809b125c026408f926a02a203dc37f096501e60e5809480ef0e740e8407587421c5c273406f8e2607aa02ac00b00aa01bc039c1170f5101be037852d029e17d2037c0150c4901662ca859304ce1d1a02ac62b025e0154105843b08fa01dc02c8503032202fc31180df0b75016624683510c41015e0e486f280ab002c00a8057025e015202bc5fd0fb6190a02ac9b90b2a14cc022c52f0e5900860a785f8802b1d7c010801500f600e6252802d8656115a00ac021074e00b400584a9087200c408d878d0eb6042c190827104da09d410783db037211643508311002a0f3407383670d8a08e425580450d0a2702010c07b005a00e4010843909121b6c10884a5065604040338a15064a13c2010c3710042002c36284ab0b2a14cc29785e68043015423c8039087200b403d84a90042140c100805880ab10e40d380218d8a00e4137800b0956164c45c859b059e008401680550c1a015c22086f90e9a1a7a02bc3e30d7101561d2806f01ba107c3064045886a192201cc03900f601140058055065a022c3564055892212b42c785948073011403d84a9007200ae045802a80730da401c843d001612c42ca85930aca124419488f304ce069c1e78252808b0dc43ad800b005a011401686670b961ad2022c6c5008a07bc13e81f10882185a022c2670f4e12aa01cc371087200b424484a9007200ac10880d08073002c37484bf0e62193a016c02d048600b403d875f0f1a05f4240847302d2274a016c10b06e201ec01c802d0ebe05f41258044807300e42548030808f0ea400480b101e100e6023802d0492090c01c4047805a0704023875a808b08840b48044808f23c43d8802d010a092c121824902e2122421c80d1008e1d0c2d884ef078e21cc440820310b501160c6878c805b1d7c254802d023a00b4022843d0416068c244807308f201e40d0404580f613fc016869700ae1b1400584ab00aa166c167804480b306a4048807480af04fc1e0840080ab015c246805480af14842e44045886a1b1404789c2807310e428187d90d06000a016c0bd087200b40d383db0072082c0ba819a807300b425481a707b605cc01c800900b20e0c07f4039805a01ec0d3848107b600e41108169021900e605b81a707b20f6c02b80ef008a00e400a402d805a02f6106811a805b10e408f863100f6002c254802d0442129404580ed02e60e0c05e402d8aae18c40b984a90706002c0bd802d13ae17f208fc20b00f2068a08ec20d023901ee03d811b041a018208ec3a90042052208dc43909121de423c878c80f701ec310836902361d7c005875d023a1654255848f02aa174208ec565069a16e208dc00b0926183c05685ba80f700841d2806100f6082c21e850b08f208ca03dc07b010201ec030843909120e9425481ff002e0fb203dc00b095207fc08d855700f613c41e5888e82370e9425481ff0b9a005c277800b00ea06a424880a508fe06041b38692822f04a4271407b908621ac43c817f06f217ca02bc0570e7a01ea087c39f03b1043625281f7060d042e21c819c821300ec02e819e81ff05ec2fa40fd8bca0e6c35d40f9844603a2079c30b03d500be01787b081db03b408d811d03c903be39e895081c712f42c140d1897a042a063c4bd064d03161c4882c81730a8c1c580af817202bc16082b50576207205ec86310ea080c44840b9815e02e415b82af106502e641182bd114102be05780b905620acc41a40b9905e0ae44574073874a2382035c0730a0201ac42040af9146227415f881e813f047c152409b820a038414e80e281330c0414b871e81270314302408f8bb21244049808f0df20e6c2f3409381de178a047c6bd0d3e1be435c408b820212941cf83b50dc61bdc18582e10da60044074407d89221caa015c4bf005501d626984d10ced01c6196849880df0cc43cd406186e2180c234860c80a709a41a5404d87aa110c1448402804f12ec2b4402592e6002417384c7098a12f4012802701e100f606382e100ca02f4045403587a6144419e8252805f0044170402b8bbe111c1cd86ac803f024c01a400b8056007c21d800b005e12ec1f8402f8056002c245801f003a12a404c831b03fa08a40ef87bb0505002e084802b0132007c21d800b0ec2065c1dd84b88017) (ReplayFast.packedGroup 6 0x1e403980770912122c13c861900de006a039c32100e501d60398075055201ca03cc073090e122c215407780e6121c245807508561bc203ac48709160c841ef407380260272038c0870a3501be16082b70fcd006e3f182b91005004e24389eb0026002c3e64013890e1224037801b002501be00d848902ae01bc125815c80df12242438157011d01b60098718805b01b4037802c80db01b4015814b13da00ba037c071093a12940368607097611ac141849d094a01b400484a30d860f5412e806f093214c43d785c480e31274252806d0006004c24e84a500da0024359809100df127431984a500db0184035c00300e602a2032c5a503f5007e2ca802f01fd006600f801880c712441b2405182ae00aa018c4d700720a6c018805100ca1cfc0314065849e154403281e10ee1018e31c80310bee10dc26b803900c616342824051801e04c41e0805080c7108c31c403180c6135c018855300720a6c1f081fb00d6093c0f0806480d710ec14d849d01320a6c230857d0102013a018c4bb0061019624e85630892105a031c55300c607ec080849d064a0cac033406389ae018c18d83c30ddd018e00786bd090e12ec11d823f00c610ec1e240638d7a003c01c873f0b1a018c2b18449077e240a031c4330ed61ae202dc37d001d00e635e80390c321c7435d405186061a943774039807204bc01580bf0296000c2f780510d8e0da403b4051800612ec24583a50105012e00186b68073002c24884ad0b2a14cc0e6814b005600e4030404980162622022c57d00d61042017c01d005d00f605f804900c1003e025800f06de1864128807b025e014401e8045001e0dbc05a8618808b011429886270c4a0f440388622807b012c007836f0c3204bc36c84e704d600f2007c1f9001e081c301405183f2180a007c12f00960e9402885bf00ea003c198811880a3012c1d28051014a04bc0fc85b9065a0d8c1d583ad02b2171a028c6d1009707e4097804b00a2008e0e485290ad60b7c01181ce80a316f404980d880970dac310403f8a760f9201bc03b06a6068a019c00304f100c6243804a805f12442564023815600fa000c229097a00040a8401f829e0f4c21a816f039a08241a185370a62008c02d82db0a7e06140c1842f0862081403680f5036e0bdc083897a803305bc0e780df01ce14c200ac14b0055003e279837d003d002600483b508da022a004c00f022a0024113400f876a0e7c0f2822f08ea11340dd858708ae00ba004c1a500ca018c00483b5073e04bc37b82ff0eae03741e6847501e21034015862880130ed41cf84bd0416142c00a812f003206ec0188065061603a4117800f001203ec12181750daa0662018c12f073e0ed400a8019005e06ea00cc475067203e40f24015876a0e7c2c381bf00de0cdc14040078e3601ac17c400584e20e9426d837b00660222001c0150872122400283cb078e118400388ff031e1354366877f0005001e21c8005079611841e3848904860fb4001c0b10005001621c80050786104a002c439003215240028007060a10e400c83c90912152400284c7000e08f400a80bb015e116a002c4390912232c01b8305000a116a00cc01908b1001e26983cd063e02ec02884d3079a0c8421c809b010a00c400380610d5e181c30a863b014e03da003c0bb091202c40018031050604cc0898439002a063c22d815309a60f34190800701460c7c04b807901660a4a018c4d3079a0c8405d8211010a049c01883eb045d028e04282468137030c04d40858872122404283cb0792234447e84710be201aa042c439014606bc39d8461017202142098018817324d4001830b0fa9021621c83c708c2021400a84890e9e0fb4057c18f038d028e00a843908f211cc47e816b07960f1c230874f031e147a00ac0150f1a11e421c84e9078e11cc1e5846109120fb43928439002a13a41e58461010a12243c68479078e0fb439d875f012e13b40e3409b8a921b9204bc6a3026604042274015802a18a201bc4890872034418f83c9006d023e009876c811b085c0764089816e02cc04b81808107141c0ab405d8a32036a024c01d0fb500fe05385bc806f0c9c26a4019806e01241e683a7007e0c5400c80b700b9006601f84a900320c541ef405d8016215201bc3cd00320e9c01f802b0f2e0c5402e80370171017600c83cd074e00fc0158797015d012618a83cd074e006405580a70bb500fe31483cd099e118447e88d10942022200cc3cd099e06741e683a700320124169805d0056021416c803f001a0bec314405d861e0b4a024c04900c609ca024c3cd099e06741e683a7062a02dc042877504ae0b1c17d80670252044c100829280330f341d3831505d602344e48085013602dc02e82d7061e095c0eb82fb061e1bd402e829b011e278c03381030252044c49880490d0e08040f680a3003201840f280828137023402e82d8811b0f34267819c80870dbc1b040138bf61902000c00d0976010c0008013000624644c5851a802712f40068011002623b43878a25013500060068043002e00340218013018e059c06484bd08f211c425d8001137605d42d88161011a033c476815f042a106c1fd81c102de1932000c00d008612f425d84c30022116c23086010c3e187410d808d12321e241c889710001031e006805f008712ec0218063122e031a06fc43502de)) (q (ReplayFast.packedGroup 5 0x126c1aa400b80120004003800b065a0eac25d800f004a000c00284330719002e00580070ac600b425d800f001200ac0018005086600041838029065a1552005c115005e032c49a800a805f0c6418f80708027004c0004005800a1afa016c0050d8500ae00280fc8053001433a4027800a195a012c0050bc900760028628802f108c30c40058006189407f801d005e16542bd8027000a00ac1078029087612a40078201002e00ec01288ef0345004e10780128053015401785950af60074013c14b0b51001605e8004803f06ec0004005804e10cc014801f000a00f414280ff003a00bc2c9802d0a6615ec02b81cf0cb60d141d1402d8866192c3448285091a00d2014c047007a001407f86490cb2252c046400587c2194c016804701fe00742378004804f0f8402840138876004a003c5670782001c24e81e50aa6090439240078e3e12740f280270ace0e0430c80070052173404f40298ace0e041be8032800f127425d87490aa6077400340278796159a00dc80d0712206a00ac6190006013a009c01301c5003e00982828017004c35340078026098a002c7db0ca90006007804b0002053c0a38014800317dc0058005074e000c118820f0096000430c85cd06be011413c80e104d218b2000c00b0b4a00041188007001500060058005041e0e9c00a84d7046200041af401580161af4018804a8017001435d80150d7a00e40168003004e006c005848f084a00a433d865d005e16542cd85930a660b3c2b683d502020dc423683b90756019c143807d008601341978069080a018c22287ed039a053406040298016005401c86bb084a001435e802d004e1f6c328400b800a005435e86bb005a009c01c800b084e011c3ed865e8017006c00280150d7a1aec01680270006002c34a867b0cba1b2c017824f0b2a167c10985330a820bcc0bc401b8d76002c00d401580161aec03086bb003a1e7c007c68b001704bc002c0150c32003c01b80290056052c002800b0bde1074017403780b2003e00a86190d76003c0034015802a1aec2df849106f2148200ac5bf002a003c0224015800602dc0538015053618b431b837504d209e4428401586fa00a2007c00f0d7601ac35e848d002a0122014c1e70e4618b2005c0590cf6002c04a400f80a6003c014861906ce000c01b4053801e0df4316403781560ca438387230a720d2416e805280530e04007401b83aa0182009c01b0912133426480130052055c1ff813d0211004e009803700ea121c24585ed090e19f2009c01b137a132400984cd00de068c01b8489090e01b201bc075003601fc0098489099a121c264803701520802037c03b0037) (q (ReplayFast.packedGroup 4 0x3c09c85cd078e0f0400081110142115c008c03d0249003e01a801f0076173400a400580220012004c02b000b009c002400180120002002c023007217340218025005e008c01c80050036204c0078884805f001401740438796008a00dc01b01e5010600d86a2803b13b400e403d80361e2a01dc71b003900e61c0801c806f128400e4035893e0072017c01b045100b62d2801c8057006c032801c80530d9c47e801c804f13e400e4025803a00941be8381000600a2012c01d111a03bc0128849019a215c06a89bd1029009606b80d3102a010442b402391a2007200fc01b008a0072008c01b03f500364e681390522003413088df0022007a00dc12f0036008c3104019804a214c00c884c804b0094013884e805309e41ae8888802304e41488009002200ba00dc05b0039002e02f80e100160412004c029005a006c01a80090056203a01ac8990712217200dc00f0016006a016c02d001e002c410402d9062002444f402980521bb400c802c806702ac231805c8063056c00e402f822203aa016c86111620e24456402b90560e244184029906e0314408402785421862012c2a70c3100661598618801f0afc30c400b85621862004c2b90c31001e1ba8618800306fc00040058016001c001800507a60024000802700320cb40a783d30052) (ReplayFast.packedGroup 3 0x4800300020014006800f0366002c00280070156004400981cf0e5e14dc29c84bf059a0b741a5846700420fa2008c0ab000e1492007c0050c7d003600f86b08017007c0058279016e16ec31081b3003e18840568007006621441e583c707820104006801880170014000863e800b00140018624800b007c310800b000a02ac0148011097e00b400b81b307ca15fc16e800e8023002c01d80ab0366001c397400f83660d2c39784bf067e0cf401f81ce801700dc002400180620f2c0018031006a007c01d83c1078e17340078139002209e400580010222007405040118062003c00a8011080d005601880350076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18262 : (runProg 6 (evenMask 217) (s18262,get4 s18262 0) p18262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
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
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h64 h76 h80 h84 h87 h90 h93 h102 h107 h112 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4145 u20 20) u38 38) u84 84) u102 102)
  have u67 := (R (R (R (R Z4146 u20 20) u38 38) u84 84) u102 102)
  have u5 := (R (R (R (R Z4147 u20 20) u38 38) u84 84) u102 102)
  have u69 := (R (R (R (R Z4148 u20 20) u38 38) u84 84) u102 102)
  have u12 := (R (R (R (R (R Z4757 u20 20) u38 38) u76 76) u84 84) u102 102)
  have u29 := (R (R (R (R (R Z5104 u20 20) u38 38) u84 84) u93 93) u102 102)
  have u43 := (R (R (R (R (R Z5139 u20 20) u38 38) u84 84) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5144 u20 20) u38 38) u84 84) u102 102) u117 117)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s18262 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6688,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2632,(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R u71 Z366 71),(R Z7737 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1763 u102 102),(R u121 Z2962 121),Z5502⟩,⟨Z703,(R u71 Z2010 71),Z3353,Z6048⟩,⟨Z1089,(R u112 Z2285 112),Z3789,Z6420⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6860,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1586,Z2668,(R (R (R (R Z5138 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u65 Z431 65),(R Z7810 u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1822,(R u121 Z3048 121),(R (R Z5662 u38 38) u102 102)⟩,⟨(R u71 Z749 71),(R u120 (R u112 Z2073 112) 120),Z3454,(R Z6130 u28 28)⟩,⟨Z1127,(R u126 Z2380 126),Z3866,Z6480⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z6996 u28 28),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u80 Z1638 80),(R u53 Z2836 53),(R (R Z5181 u20 20) u84 84)⟩,⟨(R u43 (R u12 Z497 12) 43),Z1838,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5742 u38 38) u102 102)⟩,⟨(R u65 Z847 65),Z2147,Z3591,Z6216⟩,⟨(R u120 Z1223 120),(R u112 (R u80 Z2487 80) 112),(R (R Z4915 u20 20) u84 84),(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7390 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1700 65),(R (R u120 (R Z2930 u116 116) 120) u128 128),Z5306⟩,⟨(R u29 Z615 29),(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R Z3234 u61 61) u64 64),(R Z5992 u28 28)⟩,⟨(R (R Z942 u3 3) u20 20),(R u43 Z2210 43),Z3691,Z6284⟩,⟨Z1372,Z2560,(R (R Z5006 u38 38) u102 102),Z6610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6738 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z2652,(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R u71 Z370 71),(R Z7743 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u43 Z1782 43),(R u126 (R u121 Z2996 121) 126),(R (R Z5598 u38 38) u102 102)⟩,⟨(R u7 Z720 7),(R u71 Z2018 71),Z3378,(R Z6062 u28 28)⟩,⟨Z1104,Z2310,Z3824,Z6436⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6867 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1601 u87 87) u93 93),(R u53 Z2722 53),(R (R (R (R Z5146 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u12 Z453 12),(R Z7825 u116 116),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1826,Z3071,Z5686⟩,⟨(R u112 (R u80 Z794 80) 112),(R u57 (R u43 Z2086 43) 57),Z3505,Z6148⟩,⟨(R u7 Z1137 7),(R u126 Z2393 126),Z3875,(R Z6496 u28 28)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7132 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u80 Z1646 80),(R u120 Z2856 120),(R (R Z5236 u38 38) u102 102)⟩,⟨(R (R Z540 u67 67) u76 76),Z1849,(R u126 Z3204 126),Z5766⟩,⟨Z859,(R Z2159 u58 58),Z3613,Z6240⟩,⟨(R u121 Z1276 121),(R u112 (R u80 Z2495 80) 112),(R (R Z4926 u38 38) u102 102),(R Z6558 u28 28)⟩⟩,⟨⟨⟨Z334,(R Z7522 u28 28),Z334,Z334⟩,Z1726,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5442⟩,⟨(R (R Z646 u69 69) u93 93),Z1977,(R Z3260 u128 128),Z6004⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R u43 Z2245 43),Z3713,Z6356⟩,⟨Z1381,(R Z2585 u58 58),Z5015,Z6632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6777 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1547 u90 90) u93 93),Z2658,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u65 Z415 65),(R Z7792 u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1813 u67 67) u107 107),(R u57 (R u43 Z3021 43) 57),Z5615⟩,⟨(R u80 (R u71 Z733 71) 80),(R u71 Z2023 71),Z3385,Z6080⟩,⟨Z1114,Z2344,Z3854,Z6452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6875,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1606,(R (R u53 Z2744 53) u61 61),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨Z484,(R Z7846 u116 116),Z484,Z484⟩,Z1830,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5712 u38 38) u102 102)⟩,⟨(R u112 (R u80 Z804 80) 112),(R u121 Z2115 121),Z3563,Z6184⟩,⟨(R u7 Z1145 7),(R Z2425 u48 48),Z3881,Z6516⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7148,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u1 Z1672 1),(R u120 Z2907 120),(R (R Z5260 u38 38) u102 102)⟩,⟨(R u12 Z548 12),Z1862,(R u126 Z3208 126),Z5960⟩,⟨Z897,Z2177,Z3619,(R Z6254 u28 28)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u57 Z2509 57),Z4961,Z6572⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7643 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1752,(R u121 Z2954 121),(R (R Z5458 u38 38) u102 102)⟩,⟨(R (R Z651 u69 69) u93 93),(R u7 Z1987 7),Z3320,Z6014⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R u43 (R u12 Z2252 12) 43),Z3733,Z6368⟩,⟨Z1390,Z2611,(R (R Z5060 u20 20) u84 84),Z6652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6856,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1560,(R Z2662 u116 116),(R (R (R (R Z5127 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u65 Z424 65),Z7803,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1817 u67 67) u107 107),(R u57 Z3033 57),Z5631⟩,⟨(R u71 Z742 71),(R (R Z2053 u38 38) u56 56),Z3433,Z6114⟩,⟨Z1123,(R u62 Z2354 62),Z3861,Z6464⟩⟩,⟨⟨⟨Z87,Z6955,Z87,Z87⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u126 (R u120 Z2809 120) 126),(R (R Z5167 u20 20) u84 84)⟩,⟨(R (R Z490 u76 76) u90 90),Z1834,(R (R Z3123 u116 116) u128 128),(R (R Z5727 u38 38) u102 102)⟩,⟨(R u1 Z823 1),(R u121 Z2128 121),Z3569,(R Z6196 u28 28)⟩,⟨Z1182,(R u112 Z2435 112),(R (R Z4906 u20 20) u84 84),(R Z6534 u28 28)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z7253 u28 28),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u65 Z1692 65),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R Z5267 u38 38) u102 102)⟩,⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z1870 u116 116),Z3229,Z5980⟩,⟨(R (R Z914 u84 84) u90 90),Z2188,Z3651,Z6268⟩,⟨Z1361,(R u121 Z2541 121),(R (R Z4991 u38 38) u102 102),Z6592⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z7695 u28 28) u116 116),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R Z1759 u102 102),(R u121 Z2958 121),Z5471⟩,⟨(R u80 Z679 80),(R u7 Z1995 7),Z3328,(R Z6024 u116 116)⟩,⟨Z1077,(R u12 Z2262 12),Z3763,Z6404⟩,⟨Z1427,Z2620,(R (R Z5068 u20 20) u84 84),Z6672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6694 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u29 Z1461 29),Z2634,(R (R (R (R Z5091 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u71 Z367 71),(R Z7738 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1764 u102 102),(R u121 Z2963 121),Z5508⟩,⟨Z705,(R u71 Z2012 71),Z3372,Z6052⟩,⟨(R Z1098 u30 30),(R (R Z2292 u76 76) u107 107),Z3801,Z6424⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6861 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1589,Z2669,(R (R (R (R Z5140 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z436,(R Z7813 u116 116),Z436,Z436⟩,Z1823,(R u121 Z3055 121),Z5670⟩,⟨(R u71 Z751 71),(R u120 Z2075 120),Z3498,(R Z6132 u28 28)⟩,⟨Z1128,(R u126 Z2384 126),Z3868,Z6484⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z6999 u28 28) u116 116),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u80 Z1640 80),(R u53 Z2837 53),(R (R Z5182 u20 20) u84 84)⟩,⟨(R u43 (R u12 Z500 12) 43),Z1845,(R u126 Z3197 126),(R (R Z5745 u38 38) u102 102)⟩,⟨(R u65 Z849 65),Z2149,Z3593,Z6224⟩,⟨(R u120 Z1224 120),(R u112 (R u80 Z2489 80) 112),(R (R Z4916 u20 20) u84 84),(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7393 u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1701 65),(R u57 Z2939 57),Z5431⟩,⟨(R u29 Z618 29),(R (R (R Z1921 u69 69) u102 102) u117 117),Z3257,Z5996⟩,⟨(R Z943 u3 3),(R u43 Z2212 43),Z3696,(R Z6288 u116 116)⟩,⟨Z1373,Z2576,(R (R Z5007 u38 38) u102 102),Z6614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6754 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u126 Z1541 126),Z2655,(R (R Z5115 u20 20) u84 84)⟩,⟨⟨Z387,(R Z7744 u28 28),Z387,Z387⟩,(R Z1788 u3 3),(R u126 (R u121 Z2997 121) 126),(R (R Z5600 u38 38) u102 102)⟩,⟨(R u7 Z722 7),(R u71 Z2019 71),Z3380,(R Z6064 u28 28)⟩,⟨Z1105,Z2313,Z3830,Z6440⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6869,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1603 u87 87) u93 93),(R u53 Z2731 53),(R (R (R (R Z5147 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z7828 u116 116),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,Z1827,(R (R Z3092 u58 58) u64 64),Z5701⟩,⟨(R u80 Z798 80),(R u57 Z2089 57),Z3531,Z6152⟩,⟨(R u7 Z1139 7),Z2401,Z3876,Z6500⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z7133 u28 28),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R u80 Z1649 80),(R u120 Z2857 120),Z5246⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z1851,(R u126 Z3205 126),Z5823⟩,⟨Z864,(R Z2160 u58 58),Z3614,Z6244⟩,⟨(R u121 Z1277 121),(R u112 (R u80 Z2498 80) 112),Z4927,(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7529 u28 28) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1740,(R u121 Z2949 121),Z5453⟩,⟨(R Z647 u69 69),(R u7 Z1981 7),(R Z3261 u128 128),Z6008⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u43 (R u12 Z2246 12) 43),Z3715,Z6360⟩,⟨Z1384,(R Z2607 u116 116),Z5016,Z6634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6839 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1553,Z2659,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),Z7798,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1814 u67 67),(R u57 Z3022 57),Z5616⟩,⟨(R u80 (R u71 Z736 71) 80),Z2024,Z3386,Z6084⟩,⟨Z1116,Z2345,Z3858,(R Z6454 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6876 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1627 u16 16) u28 28) u30 30),(R u62 (R u53 Z2777 53) 62),(R (R Z5155 u20 20) u84 84)⟩,⟨(R (R Z487 u76 76) u90 90),Z1831,(R (R Z3118 u116 116) u128 128),(R (R Z5715 u38 38) u102 102)⟩,⟨(R u80 (R Z805 u76 76) 80),(R u121 Z2117 121),Z3564,Z6188⟩,⟨(R u7 Z1146 7),(R u112 Z2429 112),Z3882,Z6524⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z7153,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u1 Z1677 1),(R u120 Z2908 120),(R (R Z5262 u38 38) u102 102)⟩,⟨(R u12 Z550 12),(R Z1865 u116 116),(R u126 Z3209 126),Z5964⟩,⟨Z909,Z2183,Z3620,(R Z6256 u28 28)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u57 (R u53 Z2512 53) 57),(R (R Z4980 u38 38) u102 102),Z6576⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z7648 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1753,(R u121 Z2955 121),(R (R Z5459 u38 38) u102 102)⟩,⟨Z652,(R u7 Z1990 7),Z3322,Z6016⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z2256,Z3754,Z6380⟩,⟨Z1391,(R Z2612 u116 116),(R (R Z5061 u20 20) u84 84),Z6656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6857,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1566 29),(R Z2663 u116 116),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z7806 u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1818,(R u57 (R u43 Z3034 43) 57),Z5652⟩,⟨(R u71 Z745 71),(R (R Z2055 u48 48) u56 56),Z3447,Z6120⟩,⟨Z1124,(R u62 Z2358 62),Z3862,Z6468⟩⟩,⟨⟨⟨Z141,Z6978,Z141,Z141⟩,Z1633,(R u126 (R u120 Z2813 120) 126),(R (R Z5170 u20 20) u84 84)⟩,⟨(R Z491 u90 90),Z1835,(R u126 (R u121 Z3151 121) 126),(R (R Z5730 u38 38) u102 102)⟩,⟨(R u65 Z840 65),(R Z2131 u107 107),Z3570,Z6200⟩,⟨(R Z1203 u20 20),(R u112 Z2437 112),(R (R (R (R Z4910 u20 20) u38 38) u84 84) u102 102),(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z7358 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u65 Z1694 65),(R (R u120 (R Z2926 u116 116) 120) u128 128),Z5276⟩,⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z1871,Z3231,Z5984⟩,⟨(R (R Z916 u84 84) u90 90),(R u43 Z2196 43),Z3663,Z6272⟩,⟨(R (R Z1363 u25 25) u28 28),(R u121 Z2542 121),Z4992,(R Z6596 u116 116)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7734 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1760 u102 102),(R u121 Z2959 121),Z5482⟩,⟨(R u80 Z680 80),(R u7 Z1996 7),Z3337,Z6028⟩,⟨Z1079,(R u112 Z2279 112),Z3776,Z6408⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z2623,(R (R Z5071 u20 20) u84 84),Z6680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z6704 u116 116),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z2637,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z7739 u28 28) u116 116),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1765,(R u121 Z2964 121),Z5593⟩,⟨(R u7 Z716 7),(R u71 Z2013 71),Z3373,Z6056⟩,⟨(R Z1101 u30 30),Z2295,Z3806,Z6428⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6864,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1598,Z2674,(R (R (R (R Z5142 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z440,(R Z7815 u116 116),Z440,Z440⟩,Z1824,(R u121 Z3057 121),Z5671⟩,⟨(R u80 Z787 80),(R u120 (R u112 Z2076 112) 120),Z3500,Z6136⟩,⟨(R u7 Z1132 7),(R u126 (R u112 Z2386 112) 126),Z3873,(R Z6488 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z7043 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1643,(R u53 Z2838 53),(R (R Z5186 u20 20) u84 84)⟩,⟨(R u43 (R u12 Z503 12) 43),Z1846,(R u126 Z3198 126),(R (R Z5746 u38 38) u102 102)⟩,⟨(R u65 Z851 65),Z2154,Z3609,(R Z6228 u116 116)⟩,⟨(R u120 Z1228 120),(R u112 Z2491 112),(R (R Z4919 u20 20) u84 84),(R Z6552 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7508,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1704 65),(R u57 Z2940 57),Z5435⟩,⟨(R Z621 u5 5),(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z3258 u128 128),Z5998⟩,⟨Z958,(R u43 Z2214 43),Z3708,Z6292⟩,⟨Z1375,(R Z2581 u58 58),(R (R Z5010 u38 38) u102 102),Z6620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6771,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u126 Z1542 126),Z2656,(R (R (R (R Z5116 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u1 Z392 1),(R Z7759 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1794,(R u57 Z3019 57),(R (R Z5602 u38 38) u102 102)⟩,⟨(R u7 Z723 7),(R u71 Z2021 71),Z3382,Z6068⟩,⟨Z1108,(R Z2318 u61 61),Z3833,(R Z6444 u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6872 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1604 u87 87),(R u53 Z2735 53),(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R u26 Z459 26),(R Z7835 u116 116),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1828,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5709 u38 38) u102 102)⟩,⟨(R u112 (R u80 Z799 80) 112),(R u57 (R u43 Z2095 43) 57),Z3545,Z6168⟩,⟨(R u7 Z1141 7),(R u43 Z2413 43),Z3879,Z6508⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z7145,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R Z1654 u128 128),(R u120 Z2859 120),Z5253⟩,⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z1853,(R u126 Z3206 126),Z5831⟩,⟨(R u26 Z881 26),(R Z2162 u58 58),Z3615,Z6248⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R u112 Z2501 112) u128 128),Z4953,(R (R Z6562 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7588 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1741,(R u121 Z2950 121),(R (R Z5454 u38 38) u102 102)⟩,⟨(R (R Z649 u69 69) u93 93),(R u7 Z1984 7),Z3318,Z6010⟩,⟨Z1023,(R u43 Z2250 43),Z3716,(R Z6362 u28 28)⟩,⟨Z1388,(R Z2608 u116 116),Z5019,Z6636⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6843 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u29 Z1554 29),(R Z2660 u116 116),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u65 Z421 65),Z7799,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1815 u67 67) u107 107),(R u57 Z3031 57),Z5626⟩,⟨(R u80 (R u71 Z739 71) 80),Z2030,Z3388,Z6092⟩,⟨Z1119,Z2346,Z3859,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6879 u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 (R u53 Z2781 53) 62),(R (R Z5156 u20 20) u84 84)⟩,⟨(R Z488 u76 76),Z1832,(R (R Z3119 u116 116) u128 128),(R (R Z5716 u38 38) u102 102)⟩,⟨Z811,(R u121 Z2119 121),Z3566,Z6192⟩,⟨(R u7 Z1148 7),(R u112 Z2430 112),Z3886,(R Z6528 u116 116)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z7168 u116 116),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u1 Z1678 1),(R u120 Z2914 120),(R (R Z5263 u38 38) u102 102)⟩,⟨(R u12 Z555 12),(R Z1867 u116 116),(R (R u126 Z3210 126) u128 128),Z5968⟩,⟨(R (R Z911 u84 84) u90 90),Z2185,Z3644,Z6260⟩,⟨Z1341,(R u57 (R u53 Z2518 53) 57),Z4985,Z6580⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7683 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1754,(R u121 Z2956 121),(R (R Z5462 u38 38) u102 102)⟩,⟨Z657,(R u7 Z1992 7),Z3325,Z6020⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R u12 Z2257 12),Z3756,Z6392⟩,⟨Z1392,Z2613,(R (R (R (R Z5062 u20 20) u38 38) u84 84) u102 102),Z6664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6858,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1578,(R Z2664 u116 116),(R (R Z5130 u20 20) u84 84)⟩,⟨⟨(R u65 Z428 65),Z7808,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1819,(R u121 Z3045 121),(R (R Z5653 u38 38) u102 102)⟩,⟨(R u71 Z746 71),(R u120 Z2062 120),Z3449,Z6124⟩,⟨Z1125,(R u62 Z2367 62),Z3863,Z6472⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6988,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u80 Z1635 80),(R u126 Z2816 126),(R (R Z5171 u20 20) u84 84)⟩,⟨(R (R Z492 u76 76) u90 90),Z1836,(R u126 (R u121 Z3156 121) 126),(R (R Z5731 u38 38) u102 102)⟩,⟨(R u65 Z843 65),Z2141,Z3575,Z6208⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z2453 u107 107),(R (R Z4911 u20 20) u84 84),(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z7372,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u65 Z1695 65),(R (R u120 Z2928 120) u128 128),Z5286⟩,⟨Z599,(R (R Z1893 u5 5) u38 38),(R (R Z3232 u61 61) u64 64),Z5988⟩,⟨(R (R Z938 u3 3) u20 20),(R u43 Z2198 43),Z3689,Z6276⟩,⟨Z1368,(R u121 Z2547 121),(R (R Z5002 u38 38) u102 102),Z6600⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z7735 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1761 u102 102),(R u121 Z2960 121),Z5483⟩,⟨(R u80 Z689 80),(R u7 Z1997 7),Z3351,Z6036⟩,⟨Z1082,(R u112 Z2280 112),Z3780,(R Z6410 u28 28)⟩,⟨(R (R Z1442 u84 84) u90 90),Z2626,(R (R Z5072 u20 20) u84 84),(R Z6682 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6708,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z2651,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z7740 u28 28),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u43 Z1773 43),(R u126 (R u121 Z2992 121) 126),Z5597⟩,⟨(R u7 Z719 7),(R u71 Z2016 71),Z3375,Z6060⟩,⟨Z1103,Z2304,Z3823,Z6432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6865,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1600 u87 87) u93 93),Z2680,(R (R (R (R Z5143 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z7823,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,Z1825,(R u121 Z3059 121),Z5682⟩,⟨(R u112 (R u80 Z788 80) 112),Z2083,Z3501,Z6144⟩,⟨(R u7 Z1135 7),(R u126 (R u112 Z2390 112) 126),Z3874,Z6492⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z7085 u28 28),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u80 Z1644 80),(R Z2850 u56 56),Z5214⟩,⟨Z531,Z1848,(R u126 Z3199 126),Z5762⟩,⟨(R u65 Z853 65),(R Z2157 u58 58),Z3610,Z6232⟩,⟨(R (R Z1229 u84 84) u87 87),(R u112 (R u80 Z2493 80) 112),(R (R Z4920 u20 20) u84 84),(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z7518,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,Z1712,(R u57 Z2945 57),Z5441⟩,⟨Z632,(R (R Z1923 u69 69) u117 117),(R Z3259 u128 128),Z6000⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z2242,Z3710,Z6352⟩,⟨Z1378,(R Z2582 u58 58),(R (R Z5011 u38 38) u102 102),(R Z6622 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6774,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 Z1546 126),Z2657,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R u1 Z398 1),(R (R Z7764 u28 28) u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1797,(R u57 Z3020 57),(R (R Z5603 u38 38) u102 102)⟩,⟨(R u7 Z725 7),(R u71 Z2022 71),Z3384,Z6076⟩,⟨Z1113,Z2342,Z3835,Z6448⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6874,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1605 u87 87) u93 93),(R (R u53 Z2741 53) u61 61),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨Z473,(R Z7844 u116 116),Z473,Z473⟩,Z1829,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5711 u38 38) u102 102)⟩,⟨(R u112 (R u80 Z800 80) 112),(R u57 (R u43 Z2097 43) 57),Z3546,Z6172⟩,⟨(R u7 Z1143 7),(R u43 Z2418 43),Z3880,Z6512⟩⟩,⟨⟨⟨Z290,Z7147,Z290,Z290⟩,Z1659,(R (R Z2877 u87 87) u117 117),(R (R Z5258 u38 38) u102 102)⟩,⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z1859,(R u126 Z3207 126),Z5956⟩,⟨(R u26 Z882 26),Z2171,Z3616,Z6252⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2507,(R (R Z4955 u38 38) u102 102),(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7639,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1746,(R u121 Z2953 121),(R (R Z5456 u38 38) u102 102)⟩,⟨(R (R Z650 u69 69) u93 93),(R u7 Z1986 7),Z3319,Z6012⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u43 (R u12 Z2251 12) 43),Z3718,(R Z6364 u28 28)⟩,⟨Z1389,(R Z2610 u116 116),Z5030,Z6644⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6844 u28 28),Z35,Z35⟩,(R u29 Z1557 29),(R Z2661 u116 116),(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z7801 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1816 u67 67) u107 107),(R u57 (R u43 Z3032 43) 57),Z5627⟩,⟨(R u80 (R u71 Z740 71) 80),(R (R Z2052 u38 38) u48 48),Z3390,Z6100⟩,⟨Z1121,Z2348,Z3860,Z6460⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6881 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u62 Z2790 62),(R (R Z5166 u20 20) u84 84)⟩,⟨(R (R Z489 u76 76) u90 90),Z1833,(R Z3120 u128 128),(R (R Z5726 u38 38) u102 102)⟩,⟨(R u1 Z814 1),(R u121 Z2126 121),Z3568,(R Z6194 u28 28)⟩,⟨(R u7 Z1149 7),(R u112 Z2431 112),(R (R Z4904 u20 20) u84 84),Z6532⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z7252 u28 28),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u65 Z1689 65),(R u120 Z2920 120),(R (R Z5266 u38 38) u102 102)⟩,⟨(R u12 Z561 12),(R Z1869 u116 116),Z3211,Z5976⟩,⟨(R (R Z912 u84 84) u90 90),Z2187,Z3645,Z6264⟩,⟨Z1358,(R u121 Z2535 121),Z4990,Z6584⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7688 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1758,(R u121 Z2957 121),(R (R Z5463 u38 38) u102 102)⟩,⟨(R (R Z675 u16 16) u30 30),(R u7 Z1993 7),Z3326,(R Z6022 u116 116)⟩,⟨Z1076,(R u12 Z2258 12),Z3757,Z6400⟩,⟨Z1393,Z2619,(R (R Z5065 u20 20) u84 84),(R Z6668 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6859,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1585,Z2665,(R (R Z5137 u20 20) u84 84)⟩,⟨⟨(R u65 Z430 65),Z7809,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1821,(R u121 Z3046 121),(R (R Z5655 u38 38) u102 102)⟩,⟨(R u71 Z748 71),(R u120 (R u112 Z2064 112) 120),Z3451,Z6128⟩,⟨Z1126,(R u126 (R u112 Z2377 112) 126),Z3864,Z6476⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6992 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1637,Z2825,(R (R Z5178 u20 20) u84 84)⟩,⟨Z493,Z1837,(R u62 Z3191 62),(R (R Z5741 u38 38) u102 102)⟩,⟨(R u65 Z845 65),Z2143,Z3589,Z6212⟩,⟨(R (R Z1207 u20 20) u56 56),(R u112 Z2485 112),(R (R Z4913 u20 20) u84 84),(R Z6542 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7375 u116 116),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u65 Z1698 65),(R (R u120 (R Z2929 u116 116) 120) u128 128),Z5287⟩,⟨(R u29 Z609 29),(R (R Z1919 u69 69) u102 102),(R (R Z3233 u61 61) u64 64),(R Z5990 u28 28)⟩,⟨(R (R Z940 u3 3) u20 20),(R u43 Z2207 43),Z3690,Z6280⟩,⟨Z1369,(R u121 Z2548 121),(R (R Z5004 u38 38) u102 102),Z6602⟩⟩,⟨⟨⟨(R u80 (R u71 Z365 71) 80),(R Z7736 u28 28),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,Z1762,(R u121 Z2961 121),Z5487⟩,⟨(R u80 Z690 80),(R u71 Z2007 71),Z3352,Z6040⟩,⟨Z1088,Z2282,Z3782,Z6416⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z2631,(R (R Z5089 u20 20) u84 84),(R Z6684 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18262 ok18262)
