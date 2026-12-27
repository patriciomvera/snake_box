import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s18139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130534362313244752) (lf 155653) (lf 155653)) (lf 11879702699) (lf 123710025212121) (lf 3457383)) (node (node (lf 1812111379) (lf 828743704692031500) (lf 1812111379) (lf 1812111379)) (lf 106115691421881) (lf 136904835916005) (lf 119860995244116)) (node (node (lf 86322065875085) (lf 122058140057636) (lf 86322065875085) (lf 86322065875085)) (lf 1663051) (lf 16712130791) (lf 136354072559706)) (node (node (lf 319523) (lf 8560181067388035842110) (lf 319523) (lf 319523)) (lf 9003002018649834406036) (lf 3211535) (lf 1130493677161185312))) (node (node (node (lf 1409392645) (lf 891800691847462920) (lf 1409392645) (lf 1409392645)) (lf 1466419) (lf 1859683) (lf 3391869)) (node (node (lf 14295408773) (lf 8560181039900245147660) (lf 14295408773) (lf 14295408773)) (lf 9445602263833815416992) (lf 9224444023324234498218) (lf 128658162139236)) (node (node (lf 4228112411) (lf 114361557975078) (lf 4228112411) (lf 4228112411)) (lf 15906463885) (lf 9445854497302812229816) (lf 138001997414408)) (node (lf 10994736881380318601250) (lf 16711885013) (lf 3244331) (lf 1130517866685792292))) (node (node (node (lf 10537279629) (lf 101166881308680) (lf 10537279629) (lf 10537279629)) (lf 9224227824150620029082) (lf 13134604257418583777316) (lf 102265050841116)) (node (node (lf 118757994446996) (lf 855785094336987158) (lf 118757994446996) (lf 118757994446996)) (lf 1745029) (lf 7449960527) (lf 8486484160886587736122)) (node (node (lf 10625612834976808796176) (lf 855785096081817648) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 14966989007) (lf 2007229) (lf 1130507969470382092)) (node (lf 26941055082509) (lf 9224371956933029675162) (lf 3522881) (lf 1130512369530224682))) (node (node (node (lf 3288473613) (lf 936857579513495560) (lf 3288473613) (lf 3288473613)) (lf 4228341791) (lf 135805726941383) (lf 8486484153190006341676)) (node (node (lf 120407060603027) (lf 7969885240535582031904) (lf 120407060603027) (lf 120407060603027)) (lf 44535120453641) (lf 2056439) (lf 9150593976835685220424)) (node (node (lf 2885984291) (lf 1044939579503476798) (lf 2885984291) (lf 2885984291)) (lf 15101206673) (lf 3227907) (lf 1130507970141470742)) (node (lf 8707709976289488486564) (lf 15101304989) (lf 3490133) (lf 134705745166440)))) (node (node (node (node (lf 548899) (lf 1130534363923857512) (lf 548899) (lf 548899)) (lf 16040452267) (lf 123710025113761) (lf 3285391)) (node (node (lf 12013707411) (lf 7674512144379207122956) (lf 12013707411) (lf 12013707411)) (lf 141300197744825) (lf 128108541542600) (lf 1736788)) (node (node (lf 121506572181645) (lf 7969930278730879074340) (lf 121506572181645) (lf 121506572181645)) (lf 1486246156383641666) (lf 206716307144808) (lf 136354743648356)) (node (node (lf 7046750245) (lf 8560262132181328658494) (lf 7046750245) (lf 7046750245)) (lf 6510288981) (lf 3326223) (lf 138001058627616))) (node (node (node (lf 1155205) (lf 90162503909384) (lf 1155205) (lf 1155205)) (lf 102266595197074) (lf 15504023779) (lf 3359103)) (node (node (lf 10604437650) (lf 936830091722539028) (lf 10604437650) (lf 10604437650)) (lf 1663171) (lf 1941613) (lf 136355146301546)) (node (node (lf 12819112095) (lf 130854232637478) (lf 12819112095) (lf 12819112095)) (lf 15906513037) (lf 2056411) (lf 138003205521416)) (node (lf 129204227498147) (lf 16711885001) (lf 3178801) (lf 138000520839206))) (node (node (node (lf 774704907479523460) (lf 104465953177608) (lf 774704907479523460) (lf 774704907479523460)) (lf 12685107373) (lf 1892455) (lf 105564659515436)) (node (node (lf 118759605141652) (lf 936833390257422362) (lf 118759605141652) (lf 118759605141652)) (lf 5302198343) (lf 131407344877742) (lf 8634112156672061128762)) (node (node (lf 10805829789) (lf 972878686393663536) (lf 10805829789) (lf 10805829789)) (lf 16040714443) (lf 3129454) (lf 1103500665357533196)) (node (lf 97318390292621) (lf 6510321755) (lf 3227975) (lf 1130534359763107882))) (node (node (node (lf 5435957257) (lf 972891874627551240) (lf 5435957257) (lf 5435957257)) (lf 106115691405471) (lf 1108013067185963206) (lf 128654404042796)) (node (node (lf 837756402579759250) (lf 792723697592221732) (lf 837756402579759250) (lf 837756402579759250)) (lf 57730333810761) (lf 2056419) (lf 136352864600136)) (node (node (lf 15235063971) (lf 1071965575314260038) (lf 15235063971) (lf 15235063971)) (lf 6107603027) (lf 3547567) (lf 1130534358420930582)) (node (lf 8707709976289488437388) (lf 123710025195727) (lf 3440987) (lf 1130522266477199422)))) (node (node (node (node (lf 1597573) (lf 972854491231649800) (lf 1597573) (lf 1597573)) (lf 11215908654132681342992) (lf 123709622460577) (lf 3375481)) (node (node (lf 14161207443) (lf 8781316788803793485836) (lf 14161207443) (lf 14161207443)) (lf 106115557105825) (lf 1925227) (lf 1785946)) (node (node (lf 8117414157133615939724) (lf 936842186350477350) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 15772278987) (lf 141303956299961) (lf 137999044263944)) (node (node (lf 3288637449) (lf 8560226107782356140102) (lf 3288637449) (lf 3288637449)) (lf 8120967257) (lf 3277083) (lf 1130517866417356832))) (node (node (node (lf 4899020805) (lf 972867685371379720) (lf 4899020805) (lf 4899020805)) (lf 16644571321) (lf 15504007363) (lf 3473791)) (node (node (lf 12416458903) (lf 7969930269934786052116) (lf 12416458903) (lf 12416458903)) (lf 14161600707) (lf 15906726117) (lf 8043645209526441345082)) (node (node (lf 14966579355) (lf 936857579513495590) (lf 14966579355) (lf 14966579355)) (lf 5436465227) (lf 2105595) (lf 1103463281961631756)) (node (lf 837765199746654370) (lf 1558296054712647706) (lf 3522871) (lf 138001997414438))) (node (node (node (lf 1695889) (lf 118759604551688) (lf 1695889) (lf 1695889)) (lf 12684992669) (lf 61029808136231) (lf 123156845821996)) (node (node (lf 50031738740763) (lf 8560181047596826542106) (lf 50031738740763) (lf 50031738740763)) (lf 113263121064130) (lf 811091) (lf 125357211287616)) (node (node (lf 15100813469) (lf 7969849220534656024624) (lf 15100813469) (lf 15100813469)) (lf 1712209) (lf 25636487230) (lf 1130496974890811412)) (node (lf 130303739125925) (lf 6510321693) (lf 3244363) (lf 1130517867491098672))) (node (node (node (lf 10805715085) (lf 1044953867785797640) (lf 10805715085) (lf 10805715085)) (lf 864796144299262110) (lf 66527500755045) (lf 123157785346106)) (node (node (lf 981886983952621714) (lf 1044925280483065892) (lf 981886983952621714) (lf 981886983952621714)) (lf 14027399367) (lf 1728691) (lf 125358553464916)) (node (node (lf 6778363941) (lf 1044949475108126800) (lf 6778363941) (lf 6778363941)) (lf 14295916691) (lf 3227913) (lf 1130496975293464602)) (node (lf 4228259887) (lf 123160269373598) (lf 3490145) (lf 1130514570432561222)))) (node (node (node (node (lf 106663500726404) (lf 891797393312530440) (lf 106663500726404) (lf 106663500726404)) (lf 105564995961004) (lf 9445746397716005191840) (lf 3506553)) (node (node (lf 10537312403) (lf 972878683977744396) (lf 10537312403) (lf 10537312403)) (lf 7121298999747529801888) (lf 13355938164705535475754) (lf 128657893703776)) (node (node (lf 2214846491) (lf 1044931877552914470) (lf 2214846491) (lf 2214846491)) (lf 1053962173398212802) (lf 141303956054201) (lf 138000118136840)) (node (node (lf 1400875) (lf 999917878491414608) (lf 1400875) (lf 1400875)) (lf 66526426865737) (lf 3277089) (lf 1130500274499485732))) (node (node (node (lf 9887652997286160605188) (lf 114354578309128) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1414164371814629402) (lf 1876069) (lf 119857237147676)) (node (node (lf 14563942549) (lf 828752501456273430) (lf 14563942549) (lf 14563942549)) (lf 1745097) (lf 15906676909) (lf 105565599039546)) (node (node (lf 8191210140627843104918) (lf 1071971067906097190) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7449731147) (lf 2105581) (lf 1130493675819008012)) (node (lf 1053944579064422562) (lf 122610245066907) (lf 3350935) (lf 138004682096678))) (node (node (node (lf 113261375897744) (lf 936853181466918920) (lf 113261375897744) (lf 113261375897744)) (lf 4362592315) (lf 135805726957799) (lf 8043618180232095678508)) (node (node (lf 10404369013426501148690) (lf 891813892027105312) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 126457663250626) (lf 2023669) (lf 9150539933640156676168)) (node (node (lf 15100813457) (lf 891817192172601406) (lf 15100813457) (lf 15100813457)) (lf 14027448521) (lf 141303889002688) (lf 1130493676490096662)) (node (lf 130304007577741) (lf 1810651) (lf 3342673) (lf 138001998348358))) (node (node (node (lf 14027071633) (lf 6051198665889813790732) (lf 14027071633) (lf 14027071633)) (lf 35738356162593) (lf 66527500738633) (lf 1572928)) (node (node (lf 15944730714125) (lf 855785095276511268) (lf 15944730714125) (lf 15944730714125)) (lf 14564335817) (lf 958549) (lf 125358956118106)) (node (node (lf 125355869642914) (lf 1071984267011932264) (lf 125355869642914) (lf 125355869642914)) (lf 12544308436063486623764) (lf 3195149) (lf 1130514567479771162)) (node (lf 7449468971) (lf 1843297) (lf 3424613) (lf 1130517869235929162))))) (node (node (node (node (node (lf 548869) (lf 138003609223256) (lf 548869) (lf 548869)) (lf 12819243183) (lf 123710025179345) (lf 3539303)) (node (node (lf 1812127763) (lf 7010429357724455305228) (lf 1812127763) (lf 1812127763)) (lf 106115691421873) (lf 136904835915977) (lf 125358553464916)) (node (node (lf 103914386186389) (lf 1044936279626416164) (lf 103914386186389) (lf 103914386186389)) (lf 58829979639883) (lf 16645021926) (lf 125359358771296)) (node (node (lf 843815) (lf 7969930293024530235454) (lf 843815) (lf 843815)) (lf 5973270551) (lf 3244303) (lf 137999447015456))) (node (node (node (lf 2483134469) (lf 936836688792256520) (lf 2483134469) (lf 2483134469)) (lf 483379) (lf 6913040483) (lf 3416479)) (node (node (lf 117108525670533) (lf 8560262104693537964044) (lf 117108525670533) (lf 117108525670533)) (lf 1597507) (lf 9224444023324234301610) (lf 1867876)) (node (node (lf 4228112407) (lf 118759604551718) (lf 4228112407) (lf 4228112407)) (lf 1810641) (lf 9187586568371679461560) (lf 138002265882632)) (node (lf 102816082665643) (lf 136904298930377) (lf 3260715) (lf 138003608797220))) (node (node (node (lf 11611021453) (lf 936845484885409800) (lf 11611021453) (lf 11611021453)) (lf 9224227824150619963546) (lf 15369789605) (lf 8633941003393546321948)) (node (node (lf 972878685320429716) (lf 936849887629803542) (lf 972878685320429716) (lf 972878685320429716)) (lf 1876101) (lf 131407411994831) (lf 8634058113476532584506)) (node (node (lf 10625756950164884652048) (lf 891813893100847152) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16040730831) (lf 1941693) (lf 1130512367516958732)) (node (lf 11068532859376786292772) (lf 9224371956933029609626) (lf 3547567) (lf 1130514568553513002))) (node (node (node (lf 5435957261) (lf 972886377069330440) (lf 5435957261) (lf 5435957261)) (lf 516143) (lf 9076870068535266394310) (lf 123156845821996)) (node (node (lf 120409073885339) (lf 8560181050895361425440) (lf 120409073885339) (lf 120409073885339)) (lf 57730333745223) (lf 2023651) (lf 125357748158536)) (node (node (lf 2886000675) (lf 936857586492899398) (lf 2886000675) (lf 2886000675)) (lf 1008921229322158224) (lf 3318163) (lf 1130512368188047382)) (node (lf 8707655931444491223180) (lf 1810645) (lf 3359063) (lf 1130512370872401982)))) (node (node (node (node (lf 1161964990027153412) (lf 666609712007053320) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 16040583343) (lf 123709890961617) (lf 3482023)) (node (node (lf 14161191059) (lf 7969660049559096819724) (lf 14161191059) (lf 14161191059)) (lf 106115691323553) (lf 1117020816129425608) (lf 123159932829786)) (node (node (lf 6936696433977169445004) (lf 8560226089090658467876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1486246157188972619) (lf 206716307144792) (lf 136355146301546)) (node (node (lf 3288653833) (lf 1044957172092174398) (lf 3288653833) (lf 3288653833)) (lf 5973385289) (lf 3162395) (lf 1130507970812559392))) (node (node (node (lf 11074183301) (lf 792723697592205320) (lf 11074183301) (lf 11074183301)) (lf 4228177943) (lf 15772459235) (lf 3383707)) (node (node (lf 10805764245) (lf 7674638249566820237332) (lf 10805764245) (lf 10805764245)) (lf 1728707) (lf 7315742821) (lf 2031736)) (node (node (lf 14966595743) (lf 936853181466918950) (lf 14966595743) (lf 14966595743)) (lf 1941645) (lf 2056379) (lf 16846143496)) (node (lf 129205167038635) (lf 1117015867454554312) (lf 3309873) (lf 16443179046))) (node (node (node (lf 1216014783430770704) (lf 108863999754248) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12685107357) (lf 61029942616135) (lf 109962706092076)) (node (node (lf 1269787) (lf 936849887898239002) (lf 1269787) (lf 1269787)) (lf 6912811079) (lf 131407344681134) (lf 126456320278586)) (node (node (lf 123705863954589) (lf 122058140155952) (lf 123705863954589) (lf 123705863954589)) (lf 14966972615) (lf 25636487230) (lf 138003608600588)) (node (lf 130304007577771) (lf 6241869909) (lf 3342663) (lf 1130507971886301232))) (node (node (node (lf 3288604689) (lf 122059749982216) (lf 3288604689) (lf 3288604689)) (lf 864796144299262110) (lf 1108016365787996358) (lf 9150638997438796218412)) (node (node (lf 981871590655615122) (lf 101166075920420) (lf 981871590655615122) (lf 981871590655615122)) (lf 48933703852041) (lf 2056403) (lf 119860995244116)) (node (node (lf 12013887651) (lf 936859785516154954) (lf 12013887651) (lf 12013887651)) (lf 745555) (lf 3383707) (lf 1130491477735243802)) (node (lf 1433647) (lf 123710025195679) (lf 3490139) (lf 138003609010238)))) (node (node (node (node (lf 1335443) (lf 936830091722391560) (lf 1335443) (lf 1335443)) (lf 106114751783085) (lf 141302345375905) (lf 3408249)) (node (node (lf 12013756563) (lf 101164465307660) (lf 12013756563) (lf 12013756563)) (lf 106115288670369) (lf 61030211084331) (lf 136354072559706)) (node (node (lf 8117414155484147122316) (lf 101166881308710) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14698504387) (lf 136905775456441) (lf 137999446966280)) (node (node (lf 7046832165) (lf 999917877820325958) (lf 7046832165) (lf 7046832165)) (lf 8120901705) (lf 3178785) (lf 138003608764448))) (node (node (node (lf 4899086345) (lf 1044925280483049480) (lf 4899086345) (lf 4899086345)) (lf 1531963) (lf 15504007331) (lf 3506559)) (node (node (lf 14563942551) (lf 999913476418306068) (lf 14563942551) (lf 14563942551)) (lf 15235342531) (lf 1941739) (lf 8265006138411358617658)) (node (node (lf 12819095703) (lf 972891874627551270) (lf 12819095703) (lf 12819095703)) (lf 5436465223) (lf 2056429) (lf 1130484879725854732)) (node (lf 1053937981860438178) (lf 12765561280206010400794) (lf 3359035) (lf 138002265882662))) (node (node (node (lf 1433759) (lf 127555697704968) (lf 1433759) (lf 1433759)) (lf 864795044787617948) (lf 13208364209916567371814) (lf 126455380754476)) (node (node (lf 10404224882845128286226) (lf 999917874867535898) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1035941177416278210) (lf 811059) (lf 126456722931776)) (node (node (lf 106113677893777) (lf 8560226095687728234544) (lf 106113677893777) (lf 106113677893777)) (lf 12396644407632502259728) (lf 17249018081) (lf 1130534358286712852)) (node (lf 103915728511141) (lf 6241820701) (lf 3178833) (lf 138003608895536))) (node (node (node (lf 11879456909) (lf 5534689831825006821388) (lf 11879456909) (lf 11879456909)) (lf 105565935485086) (lf 57731273498697) (lf 128655343566906)) (node (node (lf 1286173) (lf 828759099465662500) (lf 1286173) (lf 1286173)) (lf 14564270279) (lf 9224480056518695862450) (lf 128657088397396)) (node (node (lf 125905692565667) (lf 1071971072872398928) (lf 125905692565667) (lf 125905692565667)) (lf 14698569875) (lf 3260681) (lf 1130500273828397082)) (node (lf 7449485359) (lf 1008928926708908190) (lf 3514795) (lf 1130517868967493702)))) (node (node (node (node (lf 872488965) (lf 936833390257324040) (lf 872488965) (lf 872488965)) (lf 97318457409680) (lf 9445746397716005126304) (lf 3187075)) (node (node (lf 14295408787) (lf 1044936278015803404) (lf 14295408787) (lf 14295408787)) (lf 9445602264933595545760) (lf 13355929156955920744490) (lf 1835104)) (node (node (lf 2214846487) (lf 104465953177638) (lf 2214846487) (lf 2214846487)) (lf 1712331) (lf 136904835801273) (lf 138000520839176)) (node (node (lf 58827831877675) (lf 8560262142076933308496) (lf 58827831877675) (lf 58827831877675)) (lf 136904298930389) (lf 3326241) (lf 1130507971080994852))) (node (node (node (lf 1206980094371930116) (lf 118753161691144) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 1414164371814563866) (lf 13134604257418583777378) (lf 123155772080156)) (node (node (lf 14564139157) (lf 101165136396310) (lf 14564139157) (lf 14564139157)) (lf 1876169) (lf 1941677) (lf 9150449853951027707962)) (node (node (lf 1318945) (lf 122060286918694) (lf 1318945) (lf 1318945)) (lf 7449731143) (lf 2105565) (lf 137998104838156)) (node (lf 1417261) (lf 122610245001371) (lf 3375425) (lf 1130500274902138922))) (node (node (node (lf 1187857) (lf 972881979022753800) (lf 1187857) (lf 1187857)) (lf 532543) (lf 131407277777095) (lf 102266124582956)) (node (node (lf 102815008792731) (lf 936849888300892192) (lf 102815008792731) (lf 102815008792731)) (lf 1646665) (lf 2007267) (lf 8634058121173113978952)) (node (node (lf 15101075617) (lf 936853188446388286) (lf 15101075617) (lf 15101075617)) (lf 15101206735) (lf 3162371) (lf 137998775926806)) (node (lf 103915460010125) (lf 14832853149) (lf 3375445) (lf 138002266783818))) (node (node (node (lf 14027202705) (lf 666609713215078412) (lf 14027202705) (lf 14027202705)) (lf 175926223028272) (lf 8121032805) (lf 128656283091016)) (node (node (lf 18143888187405) (lf 891813892295540772) (lf 18143888187405) (lf 18143888187405)) (lf 15638077641) (lf 2040053) (lf 8634112174264247173210)) (node (node (lf 1026915284114751620) (lf 7674737351848366751806) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14564368595) (lf 3244301) (lf 1130517866014703642)) (node (lf 4228243495) (lf 53332287299617) (lf 3506533) (lf 138003609108554))))) (node (node (node (node (node (lf 286739) (lf 1103509466550960216) (lf 286739) (lf 286739)) (lf 16040468655) (lf 141302345490649) (lf 3391851)) (node (node (lf 10134659219) (lf 7305577262904345001996) (lf 10134659219) (lf 10134659219)) (lf 106115691389105) (lf 136904835899593) (lf 126458065109076)) (node (node (lf 88521223348365) (lf 1071957877390688292) (lf 88521223348365) (lf 88521223348365)) (lf 58829979607107) (lf 2039929) (lf 126459138850916)) (node (node (lf 3288653861) (lf 999913479236878398) (lf 3288653861) (lf 3288653861)) (lf 188022394601542) (lf 3260687) (lf 1130496975696117792))) (node (node (node (lf 10000375941) (lf 972865486348091400) (lf 10000375941) (lf 10000375941)) (lf 12550824099) (lf 7181475939) (lf 3441021)) (node (node (lf 954848892909928580) (lf 7674584206371291693076) (lf 954848892909928580) (lf 954848892909928580)) (lf 5033746499) (lf 9224435015574619766954) (lf 1884262)) (node (node (lf 10805829787) (lf 14899675174) (lf 10805829787) (lf 10805829787)) (lf 1941713) (lf 9445854496202495295672) (lf 138002668584968)) (node (lf 129204361732267) (lf 15101272265) (lf 3309867) (lf 1130534359360454692))) (node (node (node (lf 10537246853) (lf 972874282441244680) (lf 10537246853) (lf 10537246853)) (lf 9224218816401005428890) (lf 15638241445) (lf 116558702215196)) (node (node (lf 118759605059732) (lf 8560145016600784257046) (lf 118759605059732) (lf 118759605059732)) (lf 1026937276696379524) (lf 131407411994799) (lf 119859250413626)) (node (node (lf 87046201075363972919820304) (lf 909828291610361904) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 13893198023) (lf 1810621) (lf 1130514566540247052)) (node (lf 97318390292645) (lf 9224362949183415074970) (lf 3162439) (lf 1130517867088445482))) (node (node (node (lf 2214731785) (lf 122059078811656) (lf 2214731785) (lf 2214731785)) (lf 516127) (lf 1108016365787996386) (lf 125355869110316)) (node (node (lf 120409073901723) (lf 999917875270189088) (lf 120409073901723) (lf 120409073901723)) (lf 48933166964745) (lf 2023635) (lf 126457259802696)) (node (node (lf 11476967587) (lf 972886383511928902) (lf 11476967587) (lf 11476967587)) (lf 1728595) (lf 3350935) (lf 1130514567211335702)) (node (lf 8707709976289488486540) (lf 14832803997) (lf 3359067) (lf 1130514569895690302)))) (node (node (node (node (lf 1204357) (lf 891789696731021320) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 123709890896033) (lf 3391859)) (node (node (lf 10403111059) (lf 999880490532110348) (lf 10403111059) (lf 10403111059)) (lf 141300197744817) (lf 136355080093896) (lf 125358956118106)) (node (node (lf 8117288054694580748428) (lf 999917875538624548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12175328519692063694914) (lf 141303956300009) (lf 137998104625160)) (node (node (lf 7046832167) (lf 7969930297422576746566) (lf 7046832167) (lf 7046832167)) (lf 8120901717) (lf 3195163) (lf 1130512368859136032))) (node (node (node (lf 1220741) (lf 101166075904008) (lf 1220741) (lf 1220741)) (lf 170428463464486) (lf 15369789603) (lf 3408255)) (node (node (lf 12416376981) (lf 936849887495585812) (lf 12416376981) (lf 12416376981)) (lf 1859779) (lf 7315742765) (lf 7379562422871689527354)) (node (node (lf 10671579287) (lf 972881979022753830) (lf 10671579287) (lf 10671579287)) (lf 1062970472298791052) (lf 893021) (lf 138004279394312)) (node (lf 129205167055019) (lf 1794139) (lf 3408183) (lf 16845832230))) (node (node (node (lf 1302673) (lf 111063023042568) (lf 1302673) (lf 1302673)) (lf 12953559213) (lf 61029942616103) (lf 116559775957036)) (node (node (lf 50029725442067) (lf 7674737332057157451802) (lf 50029725442067) (lf 50029725442067)) (lf 12027736546106405347394) (lf 131407076245678) (lf 128655343566906)) (node (node (lf 10805813393) (lf 1044936280431722544) (lf 10805813393) (lf 10805813393)) (lf 16040714439) (lf 3129406) (lf 1130534357749841932)) (node (lf 103915460059301) (lf 6241869853) (lf 3162443) (lf 1130512369932877872))) (node (node (node (lf 5436088337) (lf 1044949469739221000) (lf 5436088337) (lf 5436088337)) (lf 105565935583406) (lf 1108016365720846534) (lf 116560715481146)) (node (node (lf 981886983952629915) (lf 936838887815561252) (lf 981886983952629915) (lf 981886983952629915)) (lf 57729796874249) (lf 1859795) (lf 123159530176596)) (node (node (lf 15235113123) (lf 972891881070067792) (lf 15235113123) (lf 15235113123)) (lf 14698586323) (lf 3178761) (lf 1130493676758532122)) (node (lf 3288719403) (lf 123160269373646) (lf 3318163) (lf 1130531062570352702)))) (node (node (node (node (lf 1597587) (lf 101165136265224) (lf 1597587) (lf 1597587)) (lf 106114751766673) (lf 9445746397716005191888) (lf 3424633)) (node (node (lf 14161240211) (lf 936825693676027916) (lf 14161240211) (lf 14161240211)) (lf 141300197695665) (lf 61030076801099) (lf 125359358771296)) (node (node (lf 8117414157133615890572) (lf 936845484885409830) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 15772246211) (lf 141303956185305) (lf 137999715434504)) (node (node (lf 7046733833) (lf 8560262136579375169606) (lf 7046733833) (lf 7046733833)) (lf 53332287332425) (lf 3211553) (lf 1130534359092019232))) (node (node (node (lf 1188989885118226436) (lf 96760244781064) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 34638576050203) (lf 15772442819) (lf 3539327)) (node (node (lf 14564139159) (lf 8560226080294565445652) (lf 14564139159) (lf 14564139159)) (lf 1745091) (lf 15906726061) (lf 8486367067296275890234)) (node (node (lf 14966579351) (lf 122059749982246) (lf 14966579351) (lf 14966579351)) (lf 7449747535) (lf 2056413) (lf 1130488178260787212)) (node (lf 1053944579064430763) (lf 122610379350171) (lf 3391803) (lf 138002668584998))) (node (node (node (lf 1695903) (lf 130854232637448) (lf 1695903) (lf 1695903)) (lf 1564735) (lf 131407277777123) (lf 128654404042796)) (node (node (lf 10404368998033204142098) (lf 101165807484960) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 126457260597442) (lf 679987) (lf 128655746220096)) (node (node (lf 123705863938193) (lf 999917876343930928) (lf 123705863938193) (lf 123705863938193)) (lf 1513254010252492816) (lf 17249018049) (lf 1130488178931875862)) (node (lf 97318390243469) (lf 15101305051) (lf 3211601) (lf 1130531061630828592))) (node (node (node (lf 14026940557) (lf 5682263784414951669772) (lf 14026940557) (lf 14026940557)) (lf 105015844126878) (lf 7047274597) (lf 1523770)) (node (node (lf 18143888236565) (lf 7969786163542802956324) (lf 18143888236565) (lf 18143888236565)) (lf 15638012103) (lf 991349) (lf 136353669906516)) (node (node (lf 125905692565637) (lf 122060287705176) (lf 125905692565637) (lf 125905692565637)) (lf 12544308438262711230546) (lf 3326217) (lf 1130507970409906202)) (node (lf 3154468903) (lf 123160269275294) (lf 3375461) (lf 138003609075782)))) (node (node (node (node (lf 1409359877) (lf 972862187813158920) (lf 1409359877) (lf 1409359877)) (lf 105564995960976) (lf 9445746397715736690848) (lf 3219847)) (node (node (lf 10537312389) (lf 7674737324360576057356) (lf 10537312389) (lf 10537312389)) (lf 9445602264933595480224) (lf 131407411765419) (lf 136354475212896)) (node (node (lf 4228128799) (lf 108863999754278) (lf 4228128799) (lf 4228128799)) (lf 14027415693) (lf 9445854497302812360920) (lf 16845832200)) (node (lf 10994520702001000833058) (lf 15101272277) (lf 3162411) (lf 1130512369127571492))) (node (node (node (lf 1206988890464952324) (lf 127550328455176) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 105015911211163) (lf 107598678076773038304280612) (lf 1277980)) (node (node (lf 14564139169) (lf 936831191234166806) (lf 14564139169) (lf 14564139169)) (lf 15369674953) (lf 1957999) (lf 8043681238323460374586)) (node (node (lf 53328528777233) (lf 828759099868315690) (lf 53328528777233) (lf 53328528777233)) (lf 14027448523) (lf 2105533) (lf 1130496974353940492)) (node (lf 26941055131685) (lf 120410684874907) (lf 3408193) (lf 138001058709546))) (node (node (node (lf 1140957193) (lf 122058541875208) (lf 1140957193) (lf 1140957193)) (lf 4228341807) (lf 135805324288199) (lf 105564659515436)) (node (node (lf 120407194837147) (lf 1044936279357980704) (lf 120407194837147) (lf 120407194837147)) (lf 48933703852103) (lf 2007251) (lf 119860189937736)) (node (node (lf 8265006124671624773776) (lf 972881985465417790) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 15101206729) (lf 3187075) (lf 1130496975025029142)) (node (lf 130303739076749) (lf 15101305045) (lf 3391829) (lf 138002669437008))) (node (node (node (lf 936845490254913676) (lf 6272559594774731063308) (lf 936845490254913676) (lf 936845490254913676)) (lf 175926223028256) (lf 7047258185) (lf 1638472)) (node (node (lf 88521223397525) (lf 936849888569327652) (lf 88521223397525) (lf 88521223397525)) (lf 15638143177) (lf 2007269) (lf 126458467762266)) (node (node (lf 125355399856260) (lf 7969885257028256448574) (lf 125355399856260) (lf 125355399856260)) (lf 14295916693) (lf 3260685) (lf 138003608715290)) (node (lf 7449468967) (lf 1585320401323098192) (lf 3539301) (lf 1130534361910591562))))) (node (node (node (node (node (lf 548883) (lf 138004683014254) (lf 548883) (lf 548883)) (lf 12819226795) (lf 123710025179297) (lf 3441003)) (node (node (lf 10403094675) (lf 7453151215494289850380) (lf 10403094675) (lf 10403094675)) (lf 106115691389089) (lf 136355080093924) (lf 128657088397396)) (node (node (lf 103914386137229) (lf 8560145024297365651492) (lf 103914386137229) (lf 103914386137229)) (lf 1486237360290619458) (lf 1693419988130267224) (lf 128658162139236)) (node (node (lf 2617548809) (lf 999917877283455038) (lf 2617548809) (lf 2617548809)) (lf 1777753) (lf 3293455) (lf 1130500274231050272))) (node (node (node (lf 11074117765) (lf 1044923081459761160) (lf 11074117765) (lf 11074117765)) (lf 12550824083) (lf 7181492323) (lf 3506557)) (node (node (lf 1237015) (lf 101165002178580) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 9224444022773874507946) (lf 1917034)) (node (node (lf 10805829783) (lf 127555697704998) (lf 10805829783) (lf 10805829783)) (lf 1712269) (lf 2056427) (lf 134704670638088)) (node (lf 102815948431523) (lf 16711950553) (lf 3522861) (lf 138000118136870))) (node (node (node (lf 11611119757) (lf 1044931877552914440) (lf 11611119757) (lf 11611119757)) (lf 12953559227) (lf 9003074085041039229092) (lf 123155772080156)) (node (node (lf 118759605141654) (lf 101165404831770) (lf 118759605141654) (lf 118759605141654)) (lf 1630279) (lf 131407344877774) (lf 125356808634426)) (node (node (lf 10625756967207516225552) (lf 936849889374634032) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14966972619) (lf 9445858999802391134396) (lf 1130517865075179532)) (node (lf 103915728511147) (lf 1810525) (lf 3211591) (lf 138003608846378))) (node (node (node (lf 3288473609) (lf 1044943972181000200) (lf 3288473609) (lf 3288473609)) (lf 106115691405487) (lf 1071984270166999238) (lf 126455380754476)) (node (node (lf 120409073868947) (lf 8560262115688654241824) (lf 120409073868947) (lf 120409073868947)) (lf 57729259986953) (lf 2023603) (lf 128656283091016)) (node (node (lf 12013838499) (lf 1044943977549987910) (lf 12013838499) (lf 12013838499)) (lf 696403) (lf 3514795) (lf 138003608682518)) (node (lf 8707709974640019669132) (lf 1810589) (lf 3391835) (lf 1130517868430622782)))) (node (node (node (node (lf 1335429) (lf 936825693675814920) (lf 1335429) (lf 1335429)) (lf 4362477613) (lf 141302345441489) (lf 3252619)) (node (node (lf 12013723795) (lf 8559955859918876213260) (lf 12013723795) (lf 12013723795)) (lf 106115557171377) (lf 136355080077512) (lf 128657491050586)) (node (node (lf 8117414157133615939732) (lf 101166478606374) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14698537163) (lf 141303956299993) (lf 137998775795720)) (node (node (lf 7046750217) (lf 999913479773749318) (lf 7046750217) (lf 7046750217)) (lf 6510288969) (lf 3244315) (lf 1130514567882424352))) (node (node (node (lf 1351813) (lf 936838887815544840) (lf 1351813) (lf 1351813)) (lf 16711688377) (lf 15772475619) (lf 3441023)) (node (node (lf 14563860629) (lf 7674737328758622568468) (lf 14563860629) (lf 14563860629)) (lf 13624729795) (lf 7315693613) (lf 7822284280641524072506)) (node (node (lf 12819095707) (lf 1044939574134423590) (lf 12819095707) (lf 12819095707)) (lf 1695823) (lf 208914994790492) (lf 138004682096648)) (node (lf 129205167022243) (lf 1558296054712647754) (lf 3424567) (lf 138001460477990))) (node (node (node (lf 1433745) (lf 114361557975048) (lf 1433745) (lf 1433745)) (lf 12953559197) (lf 57731273252903) (lf 119858310889516)) (node (node (lf 50031738724379) (lf 7969885237237047148570) (lf 50031738724379) (lf 50031738724379)) (lf 113812943986883) (lf 1076488969238724782) (lf 116561118134336)) (node (node (lf 12953329821) (lf 1071957878195994672) (lf 12953329821) (lf 12953329821)) (lf 16040845519) (lf 25636487230) (lf 137998641709076)) (node (lf 95119232770189) (lf 6510321749) (lf 3195211) (lf 1130514568956166192))) (node (node (node (lf 5436219409) (lf 122060286918664) (lf 5436219409) (lf 5436219409)) (lf 105565935583390) (lf 1908841) (lf 119859250413626)) (node (node (lf 981886983818403986) (lf 972867685371396132) (lf 981886983818403986) (lf 981886983818403986)) (lf 57730333745161) (lf 1859763) (lf 9150593983432754987092)) (node (node (lf 1351717) (lf 122059750834256) (lf 1351717) (lf 1351717)) (lf 14295916739) (lf 3211529) (lf 137999044362266)) (node (lf 3288719399) (lf 1008928926708908190) (lf 3440993) (lf 1130534361105285182)))) (node (node (node (node (lf 1597603) (lf 936831191234035720) (lf 1597603) (lf 1597603)) (lf 864788446912544912) (lf 8302034753247350751392) (lf 3449251)) (node (node (lf 1220629) (lf 936849886958714892) (lf 1220629) (lf 1220629)) (lf 141300197630113) (lf 61030076604459) (lf 126458870415456)) (node (node (lf 1302559) (lf 972874282441244710) (lf 1302559) (lf 1302559)) (lf 15772377291) (lf 141303956185273) (lf 16844636168)) (node (node (lf 7046832137) (lf 999913480042184778) (lf 7046832137) (lf 7046832137)) (lf 66526963769429) (lf 3244321) (lf 137999715450916))) (node (node (node (lf 1155085) (lf 12348342280) (lf 1155085) (lf 1155085)) (lf 1414164371814629418) (lf 15772442787) (lf 116558702215196)) (node (node (lf 12416458901) (lf 999917874464882708) (lf 12416458901) (lf 12416458901)) (lf 1876163) (lf 1941733) (lf 8633941019886220738618)) (node (node (lf 14966841503) (lf 1044949469739221030) (lf 14966841503) (lf 14966841503)) (lf 5302214727) (lf 2056381) (lf 1130491476795719692)) (node (lf 1053944578930204834) (lf 121510733439131) (lf 3506491) (lf 16846143526))) (node (node (node (lf 1695919) (lf 891817184522125320) (lf 1695919) (lf 1695919)) (lf 4362592315) (lf 128108608643271) (lf 1409068)) (node (node (lf 10404369013426501156891) (lf 936836688792305696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 126457663258823) (lf 1666395640378834994) (lf 8265096218100487585864)) (node (node (lf 123708011454621) (lf 8781623053369664536624) (lf 123708011454621) (lf 123708011454621)) (lf 12396644407632502259728) (lf 17248821441) (lf 1130491477466808342)) (node (lf 130304007577765) (lf 14832853205) (lf 3244369) (lf 1130534360165761072))) (node (node (node (lf 11879587985) (lf 5903624713299868942348) (lf 11879587985) (lf 11879587985)) (lf 1581121) (lf 7047274569) (lf 125357211287616)) (node (node (lf 18143888236557) (lf 8560081973902582349860) (lf 18143888236557) (lf 18143888236557)) (lf 128107132035271) (lf 958565) (lf 123159932829786)) (node (node (lf 94569074278532) (lf 1071975470918910040) (lf 94569074278532) (lf 94569074278532)) (lf 102762974726248130400632852) (lf 3178765) (lf 1130512368456482842)) (node (lf 4228243499) (lf 122610177917086) (lf 3391845) (lf 1130534361642156102)))) (node (node (node (node (lf 2483101701) (lf 101165807435784) (lf 2483101701) (lf 2483101701)) (lf 105564995944592) (lf 9445746396616225063072) (lf 3375485)) (node (node (lf 14295474325) (lf 7969885229540465754124) (lf 14295474325) (lf 14295474325)) (lf 9445602264933327044768) (lf 9224444023324234498250) (lf 126459138850916)) (node (node (lf 2080595991) (lf 111063023042598) (lf 2080595991) (lf 2080595991)) (lf 1663117) (lf 9445854497302812360888) (lf 138001460477960)) (node (lf 10994736874783114616866) (lf 136903762026697) (lf 3195179) (lf 1130514568150859812))) (node (node (node (lf 95118293082253) (lf 101166478606344) (lf 95118293082253) (lf 95118293082253)) (lf 9224227824150620029098) (lf 13134604257418382426148) (lf 7084387479601361141788)) (node (node (lf 101165808402580) (lf 828759098526138390) (lf 101165808402580) (lf 101165808402580)) (lf 1876181) (lf 7449960551) (lf 116560715481146)) (node (node (lf 53330676293661) (lf 936849888971980842) (lf 53330676293661) (lf 53330676293661)) (lf 14027448519) (lf 2007261) (lf 1130500272888872972)) (node (lf 26941055131661) (lf 9224371956933029675210) (lf 3440961) (lf 1130507971483648042))) (node (node (node (lf 2214731789) (lf 1044939574134423560) (lf 2214731789) (lf 2214731789)) (lf 516155) (lf 131407143526599) (lf 116559775957036)) (node (node (lf 102814874558611) (lf 999903581618815008) (lf 102814874558611) (lf 102814874558611)) (lf 57729796874311) (lf 2007219) (lf 123158724870216)) (node (node (lf 1335331) (lf 122058542874686) (lf 1335331) (lf 1335331)) (lf 14027399313) (lf 3195139) (lf 1130500273559961622)) (node (lf 6936768500368374268044) (lf 1843421) (lf 3424597) (lf 16846143672))) (node (node (node (lf 1204243) (lf 6493920523659648335884) (lf 1204243) (lf 1204243)) (lf 175926222913568) (lf 8121032777) (lf 136352864600136)) (node (node (lf 88521223397517) (lf 972878685588357156) (lf 88521223397517) (lf 88521223397517)) (lf 1044953874766045382) (lf 2007253) (lf 128657491050586)) (node (node (lf 125355869642884) (lf 999907981678657598) (lf 125355869642884) (lf 125355869642884)) (lf 14564368533) (lf 3162383) (lf 1130534358689366042)) (node (lf 7449600047) (lf 1585320401323098144) (lf 3424615) (lf 138003609157712))))))
set_option maxRecDepth 524288 in
private def p18139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29b40a14aa984ee14ac136825b0f5d2a9e193841e899f11242674aa58f922a243d24aa380a629bc3d1813704561e6a550c1f703da1f2a509c13114261eda54fc807153b125c3fd4a538036007439d8a530e9d2a6e0ff87c8953314a42938a6585520c62530c18b0fa5284e532822b025e29822f6c7cb04561d7a2d2c5ed0b491e66293852b0f32284c3dd4a97840a133a544c16515112a560b281e49527149c29581c903692a4610284ca951f172c0254a8d8b02012a545c7bb046a1f2a544c5270a5607140db4a8780ba00e401a8a85941615ea541c23503392a061e4836b076129fe101827094fb014c53c450989ea142253dc5b1010e045213fc20f04fd049629b85350a5214ac006802b004e03bc0788125022916d631185b494f3013410e4a7780e629aa53ac077043929ce19f8a71854e0b42537c07303aa085a51ac07303aa28d2536c3f907d9297652e825f0ce529964ff8a6494d7075410d4a698a12299e29786130c4618824fec047022905164fe814494cb04c43b345678ace1782339c5270ce529762938a5d0ce714ac3394a638c521842530c1310fd5297e2ae87a88bcf188c2f34a5d8a9a18b431185b50c55185630b86148b0f161c02545dd8c46177252dc1b90f7d16ee293852b04be1ada2d9c27b0b7616ca52bc5270a56295a52cc12f04e9295e0db81b50026014c2d84a55810e03c24ffc12d13fd294e294852b010e0404077462b8446097c11c46298c5618a42a647718ee2125c3bc418183021eb40c5871c94870d0c02c4a0583221e5a501c20b0ed7149c2654287810e281a0c0c20d03020a1c2ae45a9809a27ea0c0c181050f082c29582750416149c02a84ca8303060408b8a05050e16a42d88013001a05dc52545a98ed61d5408c8756850f060450281170a5214ac4ff827500ae280c08c83f70f25084608b87850232046c3b889ff0eb906064fb852b04da0a1c13b817f03160604521871903de158c10884c10b52067c2cec61b0b39294629485270f86218c3e04a4b830a062c38a4a0f8b2e282e30785709407062c38845938a52149c39188630e4115764fb81f30a562934525855d026627fc502876f04da1e0c13b8119015a1d3c07a8a0e8abb292c4fb85290a4e1d6c2ae81170236047c3c1876f141616c407f8057040e005450b873b0f4e0c640df87b3092e19a22aec9f7149a07cc295804b0afe15742c98a5114061e0a528c52b0a5209b413b814707f20fb43db4a4f892e1eca526c5290a4e0ce419d87b310c61ec2525c0670e2d292629483f70f6d291e31585b2948b015413a4a4380d6019c389476b8236047c3b54a418f6611443f84a3f8c3a15e251ec4f5147715ac2a64a398fe628c43ff4a3780ea28d60138048946718742cf4a31869628aa2e5c57f0c3615da2c4c33906761fc22b2c5cb009615942c44a2f8b06012a516c60f0b91287629b85310a562872515c52907ed28a600981b8944f03fc3c34a258a52149c19c833b14471f3c43187cc9443218c3fa4a1f8a5604a413a406f80de0cd42b145ab8b560cd43924a1d854209b236ac5270daa12fc36945ab83e628742b1c04b0b0e08442b185aa943b01bc03387248b2318242c84a1b8a560a141364a01840628224fbc9f7140103fe07f8a0c9403282402b85291401286630e858c942f14dc299852b0a4e07940f48207142528560f48a1382ca06e2508c34707ed171630d85c4851704a42958203051609c2507c14113fb012c4fe8592941b14ac29480ec941714ac094828704e128262958274940f04bc2d8417f8a56149c0bf46058c5a188c30249ff8a5614a44ff417f840e06d20bcc179001e05fa502c52b14070a1c1364a0187ee201a4ffc08d01e127f630d857e93f7009402449f98fee218c3fe49f7826e201a2a5c54b13eb269428349f3854e0b524f8c011002e05da2b5c6290ad6187e30f852e8b6314ac29480f084df0d2c1fb426d84de014c13645698ad216c20a9c24f07ce054a4f7c4fb073e120c28e45678ace18624f6c55d0ba60d524f5c05707e927a64e880188b7715ac2dd49e78276279604f810e8bbf185c2ef45b78bd617cc2db45e58c5617922f1c157083d0e161c285db0c56178a121c52b0482090c11281b293c70f9c02081550221054e0a98041022126ce27484db13652786127854693bf081c0d845ef87fa185430b85ee93bb096c11649db89f20e2c1b3837493b3059c0b289d493af081c0d94863868a0abc18c42e385c621a416f88628a4b154c29242e388ba21b41718860848b14ac124824493ab14ac1224867849a151a22ec2e905ba219a22bc45708ba13ca4e9c1350151189629785f90c2e18924e8c16702d213ca4e7c34505a12736293872b13970d1c18c49c98a3a140416c49c7869e01624e2c3df06590fbe09583ee9387140429149c1874614924dfc409137b0d041b149bb843a26e6029815c882701dc149821c881b081426643f1882610342a343ed87e201541f645bd825610241a083f289d714bc13d86210c4616f226ec4bb09d613744dbc3e704a2151a4dac4eb09ba26ce12789b187ce151a4d7c52f0bca18ac30f49ad89ea142421e89ab8c2617de31185f693530f241d849a78a12152c4d2c611134718ac31449a187220e34376450b89ea142a1b7c36f06e200624cfc22304ae08da4cec3c906d60eba283c4f50a0d) (ReplayFast.packedGroup 6 0x1ce602585830c1e172408b852908a22ad41fb83410abf062c3e8400b8096033408b85270a5608045448a93036a06e40dd815f001628c42bf861b0aee2ae43a1400b8096160430e855f0afe186c2bb8739003e061c3d9873b054a002a39cc5810c3a157c2bf861b0aee1e7c39c82a50036002e0058038959b07fc090804b0b06183c2e481170a521f0c3d38acb04de1f02565c1170a52114455a87c5158f0d041fb4aa5819a1dac5524abb94621622552c7b91576284e3dc818715491f7e0f881fb0f511e4e0c587cc8ed714a408b8673869e0fda066c76b019a19cc3ef8a1302421e4a509c05d00d2284a3c9c80703f21e4c293852910c61fd419d804b0afe160c30d860f0ada17245634ac98a4e14ac25f86cc958f201c3fa833b0f6e1144530c9f9059919ce3e387b70ce629823c9c5270a52218c3fa82e106361ffa339c2010b5103363b588070ff60334032806700ba1e4c3e9874b05161fac54987c7092e08d43394ac588da1b2622886c89527080454940cd8ff603343efc7eb0f6e298408b852b04061f7c13840cd8ed6201c19c812103fe012c2c0861d0b3e1edc06687c7092e08d40b181a0819b1edc3b58807067204840ff804b14c215fc30d85770a4e14ac1008a93036a1d2c0dd8ab8801703340054ac3809615fc30d85d315830b841aa4a5f94be1eb23ecc7e304e20a143ec4abf867a01ec02c47ef93ee1fba55ec7b91577062c3eb49ed809627b42bf4ab9803600f2555c06500ce2aac3c74ab180a208723b5cab115721daa2d0ca0b0b411dae1a4876a95632ae45518ab1157308143e98ab783161eda558c5271562132a55ac331054a2ace17082cc95631fec3ff8ab114121faa3efc2850fbd282608b8a0895630d343fa82e1054a0cc40348527024216a43e381f70096160c30785c9059a2ab622484c88b53149c29585a88e7f019c02e873e95570a2c3e74a6b8a6e14cc293852b036a06e402c816514d500060008034955314d4299832c95470d0c3b545a9837216a43db4a9b8692132a536c20b099529ae03a81e894b714ac29382090372005c29483490631287e293852b0f86082450f4a218686149c10484ca943f06e43d98165143b061c3cf4a138e960c743ff49f9800600d2182c00906091fa6294852713f11e8e3d180d901061d9a3d1c2350f8d1d463c280f50ea11e6e026805304351d8652e87710efd0c3624b830c8eb707dc54d460d94da0d5a2cbca0b0bad0c1624b8308801307dc11a80070012036418281a08b1316243fb83370ff90b262bf804a822f0154029852709960b2409981170ac315840fe81ff0f5d15863dc81fb0fdd045e2b088070b2e0b240998561142614a429387b70fd61df430687c7046a045c3acc33906761d5651087fa822f18343e38163022e015429485270096160430e859f0342125c53287fa8c1b014c293852b037216a60b281870f45165e16481270ac201943c942c98ac20b243b34561859204d43ad8183059204d43ad818b0ebe1fa45098755026e1d840c3875915121d7411a856103f604ac3ab8065022e165c3b4852909d21384293852b03421b242cf846d0c3a218c2c087650672012a2cbc13505921d6c0c5875f0fd2284c3aa81370ec2061c3ac8a890eba08d429586cb0a5213a427085270ed211b424b88630ec9158602985270a56057c0b181b90eb9157602984ca85930b242ae8561025604dc3c5456180a60b242ae856089af188c30684d68ac31fac50f87928abb08ac164878302561eda2adc5290a56097c35842c98592156c2ae8a1b0f591576164855b0276015402985270f522874265855c8ab7156c09b8a608ab704dc50d87de859304ec0538a1302722aa4032805305921dbc3d785970e76156c07980f50e9e16a43cd85610f5e1e9c0fb81bb022e1ea43f487b9149a158a3f4c05500a61daa3cdca93039e1e6a2adc5970e76284c3b78065022e014c293852b0ab608d43d381b9152605943cdca050f51165e509876f1552019408b80530a4e14ac07b81410ab6166411a86090f4e15f40da81bb0ae3006c01c4561822e01540298527152628d43d3879703ee08d40b0855b01ea1d3c2d481bb033a132c2cf87b90c3a2934546455b81062aac06942c98276284c032811700aa014c29b85350a6208ac3ba8a5b0106156c07981111546050414e85970b322a4c30786090f7e15842b8858503ea012c3cd803500160b6c16482a305a21f8a3cdc04d00a6007c535879a8ab708ac52d80a70fd2156a554c0a70a5609dc1368aa904562a8c3f48a5b0ab72ab42ad801b003e1d043cd8a35031617b22adca130eea020c09d80a70272019402a85350a5214c429380350ada186c2ad800b05460c641f687e5083e0a943f18aaf85e60b42556c7e9142604ec05381390a522ab41f683f9155d2ab600d8aac955f284c3ba8065022e00d42b8860f0b2e2abc0a14a5b80a6149c295815f02c6296a3f4c2db15621f9c509813b014e1fa409c4aaf81ee2ab619387408fd3015429487e907d92a8e509852b04da08ac09d80a70272019408b80550a5203cc55681430b2e183c2b88aa305b60fb455887e70fd3100c3f48383155d2ac616d805505c22abe53887e2955b04ec509852b04da029c09c852914d92a8e29b85350276284c088852b04da029c0328035003e062c55185ec955714a42c6861d0b2a)) (q (ReplayFast.packedGroup 6 0xc6c3f941ff8a52149c0ff8759100d07fe1978a90801300240038793001614a427484e106820d2c1a78a2b15821ed423685a880131edc00381ff1522158400585290a4e14ac30682c710c600243a18751846a2a743614743822e173e3ff87c700f60c2a004c1210096160430e85cf0b3e16340058a1300121fa2306c00b0a5213a4270846d0fea201c2d4c4510df907fe00381ff0b521fd419f87fe8b5313a427082c708da1edc00585290a56201c228825f0d810026004830683ff001c06ac3430ffd001e00380d5065e1e4a06ac0d50f5e001c08b852907ee002c1a5834f068e1f8c3f787e508a20a940ff8ab4861b18742e740d581aa0cbc199833506622a443f440d5800e045c29480d507ed0c2e100805881ab0484003834b069e1584025857f0c36174c06a860d0f610356090804b0b0218742e7857f0c3615dc1a3834b00ae002c293852b01aa0b843fb87f106160c1c24b80030e850356090804b0b0218742e7859f0b1a0d3c1a58347001603543f885a9060d0356090804b0b0218742c6857f0c3615b400587a30242012c2c1860f0b92284c566845115122ad450e400781aa0a8c00387ea854714a429383310ea9001e00380d5152215843fa85270a52218c090804b0b0218742e7800b0ea60a8c3a8830d100d1d462c0861d0b9e002c3a842a385b60a8c16847538f3a1d4a3d1c2350003000406c47538a4e14a443185810c3a173c00587bc800f1fac19780d5001614a429381210ea6158402585810c3a173c3fa88630f46001c3a8830d861a1fea3a8c3510a6a14cc183875114a11ef618387fa800f03540058753065e04842b0804b0b0218742c6800704be03623d1c5810c3a167c2c681210fd2284c00485810c3a173c197800b060e1fa23cec57f0c3615b44fc475382420cbc02b85270a560d241a687f10f6207ec025857f0b02186c30e85770b1a167c2e78307000600243a1c7c1152606d43a1874f837600f22d4c12100121f040c38a890f3903563f580d515221584199812100962a442c1860f0b9215fc30d856d100e0b8419989f9156611443db40d581aa1faa0ffc5c70c3a173c18340d585c20ccc09081ff0ac2012c2bf85810b06186c30e860f0ada16342e485a901aa02ac01a8003003a2acc3a984510e9d0356005811701a916a6090804b0b0218742c68057001616a43d141ff8692048419983510a6a14cc0ff804b03ee07ec3d3875195260cb20ffc34900ae0ccc29385810b061874307858d0b9203345568ab281ab02a409080570a4e14ac009807f010a06e406c80d5046a1d42066c1210016001c15280d9046a287a005c117019a07fc005805b00ca019c034878b15b6080c14587910f3f0d0402c400b819a14a408b800b07ed1e2e29487e70b7a1e2a068c5290a4e0c62005c0cd0696002c06887958f9a1cf60c587b081a3045c02b852b03fe03341a587d9001703341a0800b01a2157a366c18b0f69034608b80570a5607fc066834100161f9c13882850fb9002e066834f0f2a07fc3f7800b03f20d1c19785270a562b4424b873d00960344366479583fe03341a387950fca286c3ed47958f2a07fc066834f0fde002c293852b15891e5619781ff019a0d3c3f7800b03f20344025873d8afe186c2e9860c801703341a7800b03fe1fbc1a3834b065e13a4270846d0af21cf40688ac90d9714ac365473d8f3e1cde0f981fd0f5115e63dd821183161e9a005c1ff019a0d3c3f7834706960d0419784e909c211b42bc873d0f2a002c54987bf0f4e0a2c0fe8acb04221592005c1ff0e82002c14581190e6d1e5629a8533006e0cb239ec52b148115e60ff80cd065e015c08b852b01a2033c2bc800b15261efc13882850f79002e0ff80cd069e1fbc1a3832f0e7a1cec0fe800a8af3006c01d85790c3a175430641ff819a045c29481ff00ca01a43ca8a390b7a1e36518878c95830d041a587f28f2b03340ff806500ba01a4560806715b61e1411a8ad7063e1e5256bc0cd068e2b5a560c5290e8e16f439b4795858e14a427484e10a4e14ac548846d158216f43c787950f06125c3644ac18ff2200424b8ac095b714a43c385bd0fa11e162948ad90b7a1e14549873695b31d1c54987c48e9b1f24549874c95af07fc034805d00ce0334293852b068228ac3fc87d10e8e2a4c3e28ad3846a2b1624b86cc95830b1c27484e10a4e14ac56287b494cb14a42938a11868e29922afc55f0f6907fe29480cd022e284406681170a5207fc19783f6954b09e435b4a918a4e2a42551c2c7066e0ccc2c487f915460814568430583161eca0ffc1ff03ee048406681170a52012c2c0861d0b1a167c2e78aa515820c1456b4ac1954a033408b852907ee1fde1a5834f0fed2a9606681170a520fdc0ff81f70242012c2c0861d0b1a167c2e78aa5060a15fc30d85d3019a0d0456087f89577014402b821a94832904365430582420c12552c1ff03ee0484025857f0c36174c066860d022e14a41fb8a2b86820d3c400460d8a5218320ffc0cd03fe14a408b8a1083ff033408b876b157607fa3c9c11714551836170860c83ff2a940ff8121019a2b340058ad30f252b5e13787f08f2703343c98ad5822e14a413787b08f27045c294826f0f252b4e0ff81210f3f1e7c568c7b303161f3a3cfc1170a521ce43d4879f159f015c1fb479f8a4e14ac0dc81651409) (ReplayFast.packedGroup 6 0x7fc1a180ff00ae002a003c00114ba045c29485270a56001c06a87750fde03c400a828b092e1f9418c83470fd50a2e06a828b04021efa151c9ff0002297424b85ca81ab0a8c08b852907ee0a8c00081170a52149c06a8319002a16c43be40d5800e0a8c0008a5d022e03542ad8201153e1f1a2adc5370a6a14a4295855a85470a8c2b280570002297408b85290a4e14ac1a08a2b068e1dec3fc80f1092e004c0dc87c48acb0a8c02b81170aca2afc3ff4565800e015c08b85290a4e14ac2b289ff01e2004c2c0c1b90b9115960008a5d0efe1dbc2b28770854700042c182a303fe001c2b085808547015c0008a5d022e1fdc51883470546125c3f8458180ae045c29485270a56167c4ff80f1002606e42e488630b0117260008a5d0b96183424b85c88c1b1da42e7c22b0f71172e3d3822b0eb9167e034832f00ae000452e85290a4e14ac3bb877f10c61dc45448a93036a1db439a81bb0096007c2e5803c8b07001c2c180d78a56015c2938529022e03c400981b913fe000452e859f068e035c09187690eca163624b875c81af1d6c0008a5d0b9e163406b845104561da22e7c069065e00142e4c7b30b5308ac3b2459f93fe1edc11587668b1b1f2422887a68b0700043bf8a5d0ede160c3b883470ef9160e00085659512061c3b640d580021df2003c001022e14dc29a85290a5608142b28527040a132c2c1800701a9160e000834d0eee27fc2c0c76304561ec2003c34f06921fec000834f03fe0cbc10281170a52149c295800701e2004c0dc858103ee07ec3d34581863a03fc102800a800f00041a781ff065e0c7407f82050a4e1dbc0fd80068acb1dd450680f1010e133c1a787ea8ab728340788087099f133c02c40ff8002045c032805d00d21e443a380ff0ef5133e039807702290c761a18a908517000408b85290a4e14ac3ba828b0f7d0a8e00081170a52149c29587770f820a2e51480f083ff048c3b389ff0ef9002e2938007955a00162b28ab48003045c29485270016000402d806700d20014003873f0fa20c7455581ff13ee19843d487cd067e1cdc3dd84970066063c15186da83ff082c5214007800a000403281fe800b001c005800100ce01740348005099e0a2c3a087ef0f5e0c743f284970ab6001c00287ef00160004033805d00d2133c3a0831d0fca125c29485270066063c36d82f70fd9156e3d787ef0a5213a4270852708da1f8c22886fa8517001c0cc800b0002019c02e8069000a133c03285290a4e14ac11a86c305160b1c431855b092e17242de878e8ab70a2c0038235000a1ee4005800100ce01740348005099e14a42958033031e1af417b8808851714ac294800b000e08d400284e909c211b436080050a52002c293852b0d8612fc0c187b8800f0004033806900ca001c000805d00ca01a43c280050e9a045c2e7800b0002019c02e8069000a133c27484e1067e0a2a267c5290a4e14ac3e887e710022b6411a86c30ffe125c3fc83470c1d0a8e17b87d4800b00141a18a910002019c0328069000f2b6c3e94005800201a4033805b022e1f4410280d500b10006003800500020a8c4fb81bd03162932151c001000a0cbc5014001800a0cbc08b852900020fdc3f54001899e1b341518001000e002c08b85370a5214c429582350ab616f414e86b104f21e322adcab70545133e36682a30002001419b84cf06361f92267c005066e001c0058235099e299455144cf833214dc29485330a561fec18e81e50e9606fc32c421184b6156a000c0050002001c08b8211037a033419d83390b5214a42938754837b28943eb4005800e0a8c00284cf000a082c50440d7949e1ee2002c0050c1a062c1514005800a138427482c708da002c3a98007157900160008005024204643c58582800b0844366800715420a8c005804b0b0218742c6859f03161ebc11a80d901ae0014079819d037606fc0de873b146e1e5a108c2a30d9a288410846cd854600043664737840e29aa330c7a90fae14dc29484e909c214cc293852b058e114423686fb0d82061c39b8199092e066c3e78661063a079239bc7bb040e1e62151c00700021f443e983410f2500060008333066a0cc4151876b0fd11b1629485271445133e0c58a5e8003133c000818b0c1b2b543db44cf800e00043e684cf0f261f4a267c00706961f4a145c46d0ea5000600380010e6e002c16384e109d211b408b852907ee1f4c3a980cd83161ee2000c7370a4e29b439b81170a52183417080cd00021b1411a818b0f5d00060038aa10096160430e858d0afe186c2b6819900162a2c00040cd800e0a2c06687df03de1eba066c28b0e6e149c025821114b6082426780cc8517001c3e587bb14b6082414546c5801614a429586c48e6f0b1c00584e909c21d44236873702421fbc3a9c5290a4e1bfc25f86fc8e6f001c3a88ac30ac21cdc4fb475180ae045c295834f0ea209d42c1475180ae045c29582750692015c003828b0f5e1d0e0c587ca8517001c29387df0516012a2d4ca310b51183e54c87f881ab0d3c06a460d87ee160a2e4c5290a4e14ac3fa87c7100e218c3a8458382421faa145caad019b160c30785c90b0218742c68ab5156603343f241ff822e080c2958271050a0a2c3c44007800e002608b8a00800f001c00487e7022e14a456387ea8013045c2948009065e0fdc0ff45a98b12))) (q (q (ReplayFast.packedGroup 6 0x17a430a850a8937109424d46c5840e08f452c46c386720b22360c00d02ed1af61ec83c48d730a9c55745958282165401c46b7805605f2358c42f093d17e61f08114883b0e9420bc41d0a76105a230c4b10bf1043621b810c88bf0d041fa42b3802a022404582d908be118427942b185660ac4279429784060a143394291852e0a442a3467380f60872330c2f505a519660998058851f0a3c2a34643803603dc01d463f89661292313c2050435188e2f680348c430cd4164461d87c6151a30dc2030439185e13480588c1f080c09b81168bff04dc2ff460d810a02a2305c03b0b2b28fc2ca4609869e172a300c34b05b117fe10589c68bf310ac25245f3854e17c61a582d08bdb15bc51f803a8bd7005c0be45e1867e0b422ecc2f505a1173e22d82d883bb07740ed85468b9b0a242a345cb841613320f1c2a705b1077e0f1854303bd172615382f50589170e25985468b830a9c16245a58b4a067a2ddc4b503c90ab615682ab09e516e619a8354800b0cdc00245b189f62722171c46f05c516be03b89ba8b570ccc559445d85d611722d4c5291399169e27d89c0887f13dc21f437989f20de21bbc4f906ed0dd627c8374888313dc220443b89ee10ea21ec4f70879167e30b85fe8b33185c2d745938c2e17e22b1c6230ac50b2630d82c88b1b186c2e6458b8b8617022c4c5c30b4d16162f985f08b0717cc2f545818be617822bfc60b0c0115e62dc85d88acb18242cc452f8c4e14ba2b1c6210a5d020608c80808ac314044f7452589f614922afc4fb1385157603c89be888f13f422344a18a4e1282120c52b0481147627d851c870313fc1c043c18a520f02252c52709490f0e29483c2878b14a41e243bf8a520efa251c5270945129e29384a6893f149c24f451f89f6147a291c4fb0a45148627d8520847f14ac11f455b8002164a2a2c2af139d13060008728867b0004392431d80021c82182c0010e2d0c0e000871485470004386429f80021cb214cc4b70a8d020604080f501a5043621a8018821704342a2810a84f312ec0f0426182560fd2108c29f0a7a0a620dec009143603520dac61b0b150516098811681ab000438e4009801206f2037c3fb06a5002600489ff01a9002600480010e2100260de80010e460984004806f000e051412d852b04be1ae20a2c5290b7a048413b8063028a09bc00085270a561c5c2d581bb036e0594525414580c60004293852b15a61c62037c06f028a1ecc3fd81350b51051603780530a6214dc004829d04c2149c2958007026a05140da831d039e08443c1855d0f0d08460dd82110fbe0484151827900d616ec1818562854717b43d441458a6214dc14e82a3028a1e0c1158756828b09e42dd855f0b9e125c11587a680df14c429b8009053a09843ef81210a520c143d987cf0ffa1e3c13c833d0ff601bc3e7878f00d614dc29a85290a4e1d14088831d01ee015c32183f309820fe40a2433d8f9e1e3c13c85310a6e0a7429587c3046a1ae2182c5310a6e002414e82610a520c141378007067a156c3c183f70a4e14ac02b81b5039e15760c287808ab71f7c29482790ab60fdc3dc84e909c20d2c23686d48ab709e409085290ab601be1fb85270a56015c1a081b50376073c03781850f41156e29483f70a4e14ac02b81b5039e06143d2433d8a522b3c18ec5370a66149c2958a1503690c16298853700120a7413082a30002149c295872f0e321c4c24b823515490a8e293852b0ab62a2c12d86b684c3149c130828b80aa1572137c0010e35012e2c2804a84c314a433980068013000438f80d5001204d400341ff874a107a0dec0010e3d018e000872e8013000438880010e3e00241008a9300c62aa407fc07b067e0162031c52b0012149c1008a89152606d40dd80ff024216240318007022f01ec3cf40ff80122a4c29a8533063a0cb2031c0010e2e1c9438a870d03f6008c0318a8f0079035e12d863e81ab000438b822b0e1d002606680090ec2000427484e10a4e14ac38b871f0e461cbc11a84970e5628c423686c90e4100260048a90819b000438c4067840a0872004c34f000f1cac000c001022e14a4293852b00ce03c400a831900ae0332000c00114ba002400380cd040e082c2ad89f70af2125c18240cd8a56045c13a800680cf03fc004c009000d002e1018274800f002c3d780070e86002e00385270a52002c431830100ce1cf43624067800e002c03385270a52045c29580ff01e2005418c80d7067a0d1c3ff40678002045c1a480d1002a16c406a400b80ce001c00081170a5203fc4ff800b024607fc13787628017001c033800b060a1b12005c00b0ac2001c07f89ff0a5214ac08b80f100260984151828b037a0ce4066428b94ae06ec08b8a0d01e60a2c4ff804b0afe186c2bb85650316294c01c873b039e28122b2c75f04561ea2151c2a30f26201a2afc58d0ed1156e3e787bb092e1f5a033c0070016158403385290a56045c078801313fe09841fb800b0ac2001c03389ff0a5214ac08b80f1002609842ad8a4884c3149c29580570b01019e16384e109d211b42c480010efe1de43b7845100ce0984365406780021dcc03387390ef9002e00581170a520fdc3db855b8316001c3e9428b822e01940338a270e7d03fe00080d58ee600040c5876e8017001c1a68795000e0d0c2af8ad1065e001c3ef8001069e) (ReplayFast.packedGroup 6 0x5343ea4289857e0aec1d589c10db227d437082890ddd1b8616182b7096e092c37086de8ddf053c16182b7096e092c37082270dde275236cc2bf05761b5c1d589c1096e13f4222855907da0f9c29589ef051e255236bc6d707120e4436c46ef825a031a370c7f513091b7e113823e8daf1b5c36f86e08daf1bbc1c986d693ef0b4423349f58ab227024f7c3ed12e91b861c586e08db30e3c36c467f871e0e4433f469387221a4a094c129021d27b623f867c93af089c12049858496089c00c80df0d15237e4c283fb11bd089e112822700312556486886f032225524e7c4810a451dfe04f877e939b032c120437b89ca0dec28e49c988d211944e3c34d05a1270e02981370485270627e84b70b7d0c8e1c883228e0f0ea42af46698e0e12bc334468b93aa275c120463b938218ec1e6868a93830f241e88638937f13d436649bb9242062c42746fb89ea1bea4d8c4ef047d26ae4d58506935b04fc13e471d8a9a032c38e44eb84b613aa4d3c20f09d5181630285508bdf17bc283477389561d1c3b94765895e158a2fdc7730eca17ea312c6250ee51dfe0a781148b7f14ac3bf45938b2616fa390c3690e411f4e0b889ac8e2f111c16187168b0316043cc414d84960f6418780e30fa60f042788241063e04440a687708e4313e4390443f8bee10fa0a6c041029a04424c6c4790fc91f4e1ed824b0fa5219e123872c908f0eac491484588f61a8205fc231017d10f6312843c8e2714ac389483d8a0211b240fc4790cf9202602a8272900f005418c424d849a1cb2400c20103711ffe00980150372015c18c47f380a601543f947fd86be01623fdc4fb0aa6151a24dc4ab09351fe604b873a8fef096c2a847f582da059422347f38372005c18c46c9872e1b241d746158c2a18ba36fc3990dbd04f609e89ec8fe301e41b147ef8a36207a372c4bf0dc9117625f86a4875f0da41d742e385c611723f6c01102f9136626c85468f3f1f0c063472d89f61cb2319c54d0c661e7a3f5c35d074610523f4c48308c9185630a85088fcf080410e47818d4612ac353477b87c21dea3bcc52b0f0101be034806e88e311c43bc42b3869a0aca002c06900090a5601182948fcb12ac3b9472f82a21cba3a9c2030ea51f8e0fb8a828fbf006c54347d587b61f521f9c13107e51f76098840e8f6b00843da443f895610fa3edc25b0a991f6602e8ab88b5300042d445a78aa6169a3ebc5290a5603bc00a852701da015418c812f00111c7e258871e877304c41dc47d581c60f0a3e9c0e3078213c44ea47d1869e082402c47cf86961ae23e6c23d05391f2e0ab841a8f9311d40b884af0e6d1f1e009800d02f91f1621584b1088d1f0e30680c88f6700ac05247a787ba0e02171c7a705c511763d3886d08ba21c23d3c7b30f4d0ee604a83b880df0bac03747c182ca05ea3dfc1310e551e0e27982ad099310cc00c432393ea15220e8c45b0f050736222802f02f6123c0e681d10a2a0c8c2a343f3868e0eec1f944c7896610d418a849e8093131c02b84c8805300a4024477988461de428447bd87ce04523ddc3cb06d20dd2207c3bb01d5102e205840f0a8d165602f85948f730f6419647b7880603023dac0fb00be00ea14ac1c100790a3e14a828e8f670b9417082e713351ec653185088f5f1af41fb475f87961d7a3d4c18711f91e9e3d382eb05da26523d3c98d05de26423d2c1871151159e2b385068f471094255843c8f2710a4223446b8f2620f2233c46b09c6119a3d0c317093d0c1e15283068f3f0f3c1ff479d8972151a3ccc36706e91e5e0c28187108909ee12d854d04f61e562c586348f270614423473b84a21cea3c8c19510711e3e0c5818711e51e360c4818710d91e2e21484688f13062c4a14787849209023c2c3db02291e0e1a682d287730ee4078478180921dfe12589b08efb0244054477b84a2044452a85f88ef3184c2fb843a8eef14ac12385468eeb155c4334773884a10ea20dc3e108351dc609487408e6b0f3c39a476f8a7614e4188832c875f0f241d7476d84a212ec02381e484fb096c13e476b921e247c24b89288a3f14042aa851e8ed30e9c290461f879e13e4111825f0c3d1d9e1ae841e8ecb16041ba476387ce0cb23b0c4f504be269a3afc36906ed115622a84f28ebb16d42d6475b803600d45428ab88eb3053c14d475782a20442390c72106e9187e256819b0c3e291c11b416b82d605b42794661854e19823aac197124d1d4e03b812900b11d4614982188e9b01dc09580588e970d3416b47479356142221fc425087d1d1603c80711111034e00d803a8107047c04180d28b2f165c1aa4743950a00e23a0c20700b11cfe25984a0843f014402784ca8087085412684bb00860792096c12d011a02a210cc21f009e086239eca630a151cee1f389fc8e731aac23d86a28e6f108c21e473586ce1cd2319c5850c651cd61c4854d06ee177c317472f874e0f8420c472d8aaa151a395c08701d11ca610382728e4b0d3c2664723845e1482390c5810a5d13462ee85f7087613441ba423b84b208ea38fc42b093d1c7612a82408e370f6418b83be8e330f6c07183c08e2f10b400c47158b0218642854271840e09c2389c2490a8d05560aa814b00b11c4604f83808e1f06ac250470d8176043a37dca670a0d1b6e0d5823e8dab05940d946cd94ce142a365ca810d93)) (q (ReplayFast.packedGroup 6 0xc4e50889c4817f030c1b280bf05720c4c1c9867a86270ae440f8772817f0d9406180bf04871a241cc867c817f0534282838706ba0c4c0a683e102a207fc29c835d083a0de412583f700ae0d1c12189c5025a040405f436586ca1aaa189c14d07c2092c071837706261ca21bbc14d0496270c0a5841686cb05342a9824b07c214ac3fd872f02a20de4327895707910c861c5867c8187053419080c3073a14ac0a683e109fe092c2ab854702ae0c9420f416d81c60f12061c321076205b40a683e104620d941bb812d013e030a1bbc24b13c90d960a8814c82db0c840a683e109320534190855304960f8429587fb076213fc1b2837701c6036c1fb805706b60d3c1a58273083e08fc07e81b30f4e05b415c837b107a12221f5c04f009a09ca1b2c14d07c2092c29587291386052c1b2437787c20dda1d8c321073a05321bbc32508290c86190837707d60ec434786870caa0f2c38643eb8d120c841f589af07961a421f5c3b106ed0fa6101827286ef0ddc334832109ee1a2434883cb0d990dde190824b01c6090412a873c86cb0ddc088432186ca0c84355437787c2151c194841a86d70ddc04b836b021d0f2612580e30bca0f12189c4f106250ec6278814d07c20c4a190c14d04960f8429587fb09521a24190869107961c82190c24b07c214ac3fd84f101c60f14190875686d7032c1d8436586d60d921bcc24b01b6270a1b2c70b0cd613dc12586f506ca1c041e5852e86cb1bd40a683e10496038c12089d50332081c1e483eb02961c643ea810f06ca0c0404b849b0c0e177c1bc436b829a0dac0ab842509290dae1b583e907961bcc1e586cf0cbe1f6c0b8843e8c0b14043024495892a036c327c55307c21cbc1d383f70c970d6c20f4495829a055c2a9824b07c214ac3fd811106520e9c20f436b8cd212541b546058aa60e8c2c1c4830a39125612584f70a5d0dae0a683e10cd20fa40ab8425092a140426886ff0dd61bf436e836706d513462a983a30ecd12560a68553074e1c8a212c24b01c60904133826907910fa60a6852b04960f843fd864b0d210f26125814d01c6278c02c830f07d21f521b5c4730bf507fe1ae81fe82a70d841ad8058829b054c381814d02a61a840a68425044213c44bb81530d1613441f283c909ea1a34285836b0c2618442f384d7134612544ce44d182a6053421284f10d1625dc1c8868d04421a0c1b384f50a161b24309861109ae268c24ac4950a9110962688153029a10944e086f889a3053421289c112ee054c1c8824b0d1a0dac38e442582a60534378814d12ee0e4433489be82a7054c34c897702a6109432841538d3a13c426883e502a60f261c3871082a7181434e8655095e054c35484d109e213dc2c183c90d1d1346302897709a20e5c343431381c60c4a268c9770c0a053432a8687095e0f3c422850b09a2184a302c7fd0fa625dc125864f0c0a19fa327c64f07221b2a33fc7fd0fa625dc0a986930cfe1bda3fec7d312ee0e4424689ae8fa71ff434e458387ca092c07183c5013e0f9418f8112899310c4264443f887e18b2297c36b0a5e28ec2c18255139a0ec234ec9d90d322764328842513b2054c34e471d8a16184c30885e713461c741d84425884a12ac3e9467f857219fa4ecc977072227644bb84f713ce195425783c987921b324f3c9d90dee25da365c3e50792142c3658619019616144f383fe8def12ac1e486f693b327644e0869093b31a444bb824b01c609040a6866913b2276e1e7868893b3095451e46938d261c324e0c36d0d151b2e1c886ca8fa711ec3e949af89ea12ac366497782a61aaa3fec4f10d1519ae25784ab0cd51c0e0a687028e1b12bc37bc4f70d990c4e18983c48db31bdc1e586ec8ad701143de449989e22612189c3db01c6092c18986d9044d054e34d814d0d4615ac0a68153093218161e48690893313dc2aa824b0cd228ec12a860482a715ac12580e30d1613b4278836d048227540cc826904aa13ec2aa83db0eee12a407184f702a61d0418787d50bfe0d2c51d883d079e1a1c22e84988c0b08bc3ac44998c0a1262334c669095a12ac332456b829a1a8c0a687fd0e1a25dc2b54985813e0e841c0497784b619e22b5c4f70d2215ac2a64499884a126237cc3c90df115ae1e4856a8de30f3c378495789e2192a3fec4ab0cd11c3612580e30d1613c439480e304960f6c0a489c302220c7c1e146d9813a0114089464b87b6038c12587290292270c325468b81c6092c35e8719061e270c1fa464b878617961908110891b0f3c38643958306114a1acc0ad0162043a144c3590ff9053636c869b0d4e1234071814d13820a2428b84810a2a1214024867d072a11744bb448d857605344c2848d09020afc4e085150d361a2435382190092117433e839512ae195c1078678891b1a6c15f86890d220f3c1b4864b072a0dd42ed85e5091a032c144464b879e13e4325867b051212b4065868a8bd317a42ef87ba8e53275439482408e1b0f2437540bd817a1c324c2c55513810a2616182888ddf083c13d46e180a20fd2121c2730485159e2b389da8d1726bc34546d9857e1a22345c369135112361b483b08513092c14484b7088e0adc4ec8984851313bc216868a829b092c14480e3029a270c25b83f5061e0d2c1a786bd056e0aec16184e509da13c41b9801913aa1fd4236848c829b) (q (ReplayFast.packedGroup 6 0x87205ac0b50fb202d443d8091011e1ccc398814708aa223c0dcc18f101506ce1d683f6828f133405ac767016a016c3c7805911120d0444640b59122051c4468159002a1804442888110f61144046887503ea04845178a0b145a02d4530880a82b30cec19c8344828f224404680150ece087c27181b3042a21d4090825503ea00540068013009616442b2888d028e0d1c38084a70a8612d44eb81b0828f048403f876700b20fdc1fa83ad07f2056406c887704b2051a0d9c08d10ea048412a887b011e004c0d9887d02c608d40dc87e30376202c0c3849910f1087e448808d10ea048412a887b0122023c0fa807f002a004c399873109e610bc0d9887d02c608d40dc81a1092e221c10f804b0b2203641d689cb1119087e00a8767042b0cd419d8889110a0a242f041b983ea01fc2d18a330b222a3406c833b06720eb44428863110d06ce0dc8787036507d60f5876710f607f444887f500b2087c43d81f510fa07ec4418215047a1fd40fe88910ece22343ad837307ed085643d81ef10fe1d9c0f587f503f6220c02c81f510fa004c4ef821504d51fd643d81fd0fd722443ecc34f11191f561a5888c81ff0cd419d888901fe22123e9c56d059222043e6c883024621cc08e80b1816221da3a8c2051485119e032803488270b1c25e880b00f61ccc398887b08ce061c440887908261d440eb81d300ae0fc417d83628f970c6c443419f83f2067a3d7c87b08921144448834f0819176615385d88f1f01a440547678ece1e3c115887a8ecf1d9c441479582d606e23c7c873026a22323bcc1c504351d9e09b888c826704cc0544765868e22321a2c887068a22123adc137093a1eba3abc11d03e20b220fbc1f7145d11661998331066a2214443888d11220d14303845910fd1cf61a1840307e91cbe14288808e5702a443947298316202a22cc45b111e063443d40b5816a202c172888a88ab116422a41d185ea0742347c3810d1e1caa35ac25b0d691ace12f86b2879309241e4472380ba1d6a390c02501491c7601680a48e330aa41624195832a240c493818710a506560ca818f031220b20cac8eb032a20da235c3a70a390f26122812f047d0ed61ad83c881db04c41da80ec832711ac0c987190e3a11ac0c987191055064e2358193032a062441a471d831a20a237ec6fd0fb516de25d89b6876716dc1d94719831e065c0ca88e88e2f03dc0a1471186fe0b12387c4b70e2d08a600b801504511bfe4d587e488f311e437f470d8492072410189d5025e016234ac14f013e1cea30bc2490f9a0792187c4bb0426185c0a9830f1389172e1a485ca8ca32a143ec43ef87760fba301c69502e219422f5c02f0bd60b122b4c5690c0518960ab84188a8328fc3da453f89561892267c53f0a82133a385c42f09411c260d38244888f12e42234607869e181a381c3170fa91c061a783470d6112a609884a88d1b060c346446b8e0211ac41947018e02062c0c388f68e0323c40c8891881a3034415480088dff26341cc89aa870b1e641b38384846f097c11182368d6b097c35a45b3867e0b5a12bc99f04ae16ca37ec79504f91be62a9839b0a391bde23e87088deb007c01a46f393a21ada378c24f02211bae0b581b08283046c0a040eb875a03aa36ec0c7026a1f0a32cc659018d1b6e1788a728d9f0a9419b82cc8d9b006c01a46cb826a1df2364c3dd073a107a156c017002a0ab2011c0f7004600ea1bcc251096a0de2360c8df130d0d161a282af05b11a861028ab108190ff619a83fc896312c435046bd862e1af235dc33106a918c629384b30e5915fe2bf8630887f00bc21f41ad88a211344b341a3835a068c0a646af85e217ca354c08d0fb91a8621584a08d3b10bc335469981c61a4e12582408d1f0f94388468d844608b20a0c0650282283c01a468b8b6a08da343c83708a2212a341c5dd0f3119fe12486da8cf719ac0d589b08cd712d4387465f87be1faa268c3df09a105b61ed816c8cab0f944c242958aae1f2a030c06105290d861ed8360885b12e421644258a5610920e6c2fb0399193e27b87648c2f085410980588c2b0e743d34607840a1d322fcc24f02ae17e22f4c36d06e203c2216c42d02e6111a2f2c7f50371177e48d818710910ebe00c80df13ad0a8e04f8151073a106408583b90701070e2f483ae8337066c0e140cd84de0334151452f81e20442254c13704810d8607083608303151c53d811082ff080410284a0819b05fc0c081bf0199126e09780f08933004c3604495822204542128087050e00b4004843f855200620cfc497033d109600b80130a5203c4503805501a30344004403f885600fa20ec8511292062c491441584b610721d8c3b1105a1e3c47543b1882a0ec201fc03f0941107612f86ba882f248c47f818710a110560c88185106d0f26429894d0316249a09cc14902710f0602387628763244c3c78840855b08a4156439384be1aba1bdc5990c5d0de61f087fa86ef022404584f286b70d6c489818f10810d960c189dc807f12d421584a5007e111c01781730552094418f83e70eda081410e807700321cec0438110807f12d4222803e86c30dcc1e0403f84a2079c0f0803f00cd0d6e0c68197106d0ca630a85488187099c30b40bf81860e1c05f814d07c2155c0ab841906f2107c1ad836104960fdc07184250222137c02283290ef1) (ReplayFast.packedGroup 6 0x440bd4729849e1dfa38cc24f0f091b8602686e0819b06f406646838d0618b2219c3e308660e0415a84e288670b041b74431886610c238bc3f502620f12218c4ed0862138c1c045c983c217240f2467b849219ea389c117005e1c6211cc25f0a9a033c11c862c8e230f7c20f470784a21c0602383e7022118a612f8628814f155c0ab80a68def130c26280588d5b096c12f86ac8dd7013c4dc45fd917e22e40c88814845309442fe421584520852094c12f02510a8e1f282a3073a0544553423d865e08f405f424d89760932318c24f07ce18c202fc05f0f4517f625d804703cd017e02f85fc82430b0409046e9869e0fd2371c42b036d169606f85a48dab01dc3f3436b921a21bc0c3893a83ff0f3c1b5415b8aae056c0ff46cd8df20e6c27287a68d17094402384bb03d1087e12d821e8c6718cc47d465f8a021482326c8fb11d618ce22889048c4f064441d44a589de139c2344209893e129410486ea8c4b13fc1bb837d09e90e5e1cb864c8b13125c4a2405f8b12017a23fc62508f611fc37146258dee1ba219cc3350672265a30ec2c50c1b12dc3c945fb849208fa2f1c943070622fa2d1c67300ae168a2ecc08b0f65173e0a383490cd51726013817c8b8f12d421b81a9094116ee12481ab0b750d8e026805506c516fe27f861c8a17142c4d287f68b4b026408541ad92f206b449345a380f60d8a076c3b90f7e03b41c0432d89ce13bc232402980520cb229fc4f70a7d08e62da85e7047213544d4459982761bf22c9c015002202922c8c4c50d61161e01784450b91035e12f80d68267023c09944e38136028400c44598232138a1f7c23d08b10e2e1c583ee833704dc39e405f895a066a011c05f004512562958494817f10e405f458183161d52183c337060d0d162ab8344819b285c06643798a4e0de22b8c05d0d9915a62a9865e839b05940e643af84960eba255c4ab0bf5125629b849485470f8415141ff87be07fa2a1c54514e60cb227ac02b13d1138e02f8716894f06fc2b842d393ee0b4a24ec12f0e811266141828d0a8d124e1dd89ca8923082424e86d488b3104c0a644558b3208b2209c4bb0b7d1046280878a880f078c17f43ef879e160209fc13f0df909fe3e4859304fd0f063be860d07010dce1f085e286d70da41b5434587c21892197c4bb0e250ac627e879c855f120c383429782e21a8a149c4a5093e08242664289805a1c4211ec4b30b7d08d627a8a68843f0e2431940ef89261a2a074c0e901de04c41df421585620b420fdc013002e1c3c16241f58aae1dda0f7c68d0ad20e520dbc4b30f4106c600b81b1036e082426341d1872e1bea0dcc4b5035609240f341a1805603120cfc0990e75058e09b83f4828f12d40d584a482430ad400c8437035e0c5c31f411789760f0207fc06b0341029e127829c80ff01242668349094901161258045075d01f625986b0800b21ec440800500fa07bc43f81fb043e220a03ec005022e01f422c874480fb045c07f800500fa01fc053887281ff045c0908885000a0144027876700f603fc44488910662221c43d82af0372173c447412180fe21cc002833311121d14053c0a71119045e43d807f10e6001402d80511016062c0dc887f111e01ec03b888910ee046c1648a2f0ada28b408b8003030616ac2ec8884822f001402d8051101600d417582e111161ae444240b1880e02c206cc2db0a8901fe03f87670151024620189bc800b08f40024067881202c2002c87b10fe001403f8767028e0162002c87f0faa07d444780050122019c17d80d9064a045a033c87b01221f2c44281f501220484448833b000a019c40582a503a2019443b8215059a171c519821d043208040dd887d02c6067a10ac80b05b60b941b18411111507460fa8091024222440fe88850676085410e8219110208040dd87cd10fa161c24b81630b490246444807f0ece21ec048821d028f080c441822b0e550246002876710f622140488891040a0162048c33310160b843c7806703fa061c43c888105260a1443b8883023a074443e87d303ee28b45304005910a015c10e806710f6024444487eb101607f444082850f9a00140a341178e661cc414788808123015c3b381171119019e11a8067112221ec2288885089227cc0fa8090846b21ec22481f5111e08d4313821b1122015c2288661110908d63b38213046a2214446834b00b108d63d7888c83eb202c0c7887a83a308043bc41a183e628ba0a3c765110d0486090814682b30a9c0e84121911e0d0c399873100f6081417d80d9110201ec339828f0976086a06cc3df06c502d603d8750814f0cbc3b383f5014e1eda058c34707dd01fe03f887310f62204115888310161d9c058872910fe0a1413940b18406062c43f409185ea223a03fc0b500fe2244102814680ff0484048808f03ea1ccc398823d10fe21ec03f80b11016063c44780d908ae221206cc33b151a1e3c0328889082621da058c07f024207d40ac8a8d1102202c03280b080ff023443a80b5047a21fc1018883040221f411a887b02c6048402b81f500fe00545198a19034203642488497075a0c64443423d8e5221ea090c0b500ae023443a8119024221dc4418753028f202c43f818b10f502d63b3814700b202d4441887b0e5221fc440821f850a0faa10ac2971101051e02880b5110621ec394887f0e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x149c01483e70a0a036c26d842f008a0a042b340db8052093c05380bd01ca036c0a9839108721d1c1cb40db849e0f9c13480db02420d641f6813882a700a412780a7017a03940a9813700821ef404b81a282a700a405e824f022a054c259804f008218fc03f85a5098e06bc00c41538872141424380a7005202f40bf8153157610320a9c43902f2064a09bc6f702fd04863cd8269042102f6014814f014e00a41f3824f017a10dc08a81b10132043c07089a102a5045604e856a817b0c540538029049e10e408a8121017a07fc399813702b5045605389a0817b045418a843902f212cc053802907ce093c0908317036e164426181ff04361bdc0ad8131042202f431341ff862e12cc020871906be1ee208ac0a70a1204543094045849e10dc21a8045075e00b43de416d862e05b20d1c5070c2617741a1417f89661cfc24f81a3062103961f38317036e1c0c07286e882b712cc18b81b702b61bdc14941218a0e184c2f385dd00520f9c36c81210ce1056e1f3831701ba0f0a0a9c4c5091a26fa090c66d03fe19ba08ac4c508e2194c323864e814f00a40ab855707ce141421c8121008e12ec378811502b604c4053877b0626185c1098152814f055c1f380470de204c425d830f07761db405382070cc5056e0ab873b0aae0a541a2835d091e1d042db80bb0fc104561f380470976155c4d981570de217e439d84dd046a0454098813701e20c3c05341158aae093c38d834509360452090c02902420e1c1b9835d048504860ad86a702421a220adc5070c261774014855707ce093c28284390b860e4c0ad817f04aa1ec20bfc4df049e12a4053869915760fda0adc557096626cc12783e70b8604dc053815b0f362aec0bf848f099e04544024137826e09d4103820b0e7d0e4e0148557096626d414a871b06ba0f3433e4329802e1fb211cc239075d091e31e83d30d1100a601486d4847306bc36f402988f600a211ac52709760f7c3ba84df09b6030a090c4790b7d00a63b980290d4d039e25e807c818706ac33f85cf0086030a014c247005218ec01482470a1218444d184410c7a1a4434d82390a92039c2a6402980520c5c09084ed028e1b6433a41218a1218444d186130b6a1af4065862b0a9a0ca4073c255097a19ec33a4029805210bc394402987b2091c25985090c2617dc01484ed08421af41c980e70a5a10ea073c5090c2218a421c82350cb6039c09043938726110628486130c9e195a123c24707be149c259877509b61ca422085090c26158c2dfc15b0cf9158e2ee83cd8d2219cc34442478a12184c27b84c50ac61b1c21782470b7e0f3436c87290cdd16fe36c8640848f155c2598527048e16fc31b8729836e1c3625e83288db3142430985b50ec208dc25e81990e7d1b1e284861309ee13142b186c70a12184431486748d8f155c1ef84b30a4e091c0fa85bf09b600a431b44c5895e195a11fc1ab0d3a131411f42098a4e0822301c0730e19159e2438194888313fc220444f84be19d21e4c4b5035619ac1e486f700fd110629384b5089d0e5e220860302e20e5a1ccc3990acd18e6128863887cb0f9439442fb85fa0bea356c72b0d110d0e344875f0d21074634481d10d35049e35682cb0d69032606480c5024e02a2014c317036e0a4c31f8343005119ce1cc87ba8bbf177c47c43bd8ce60ef408b431186220162236c48f05ea11b2331c15313890d7e1af8588836304340d8801888a7108c22943918722198a32dc6c7095e196a246c48d0db1197632e84af0da11ace12d86b284e70adc00c423f847e09cc11f812f13a9198e257866285f70bec20f417b82f61fc23a8c05710110c5621a81b183620c5231fc04f00a2133222ac55108aa18ba2e1c5270b8510f627b843c862b0c5431f4745896601fa3a0c48f0e81118618a8460892f125c3b5474188fe0a7a297c3e7064e0d8c29742c5802a0b12373c907125e061c42f44a1894220da372c6e50dcd197e2aa865e889f0f743ba444b88961134227896888972474225892889432474170892080ff01fc25046278c4e1e5c418818b11e9189e48b862711dd162601682c4892f16240c584968b1324f42c4894e8e7b007400d80048e7315fc2a8405f82e2017a399c05714891a0641387ef104918e629483db056118de3408639079618da340c3d3079a1a0221fc0e100310d86345876d022e059401782a9087e0ebc1b087fe884f109c25f83948e63006c2ca472f857e0e343444497909a215424b883e895b12b432b46d58cf20f44284872f0c210e761ce853d04960a8a1cec3e102a2027c1ce810f025a030235fc73b0d2f1a2c36a82288d1f079c40081e88c93062c4a044a782e2192211ec3e70479125602e84a686e7155c1b9446b8a6a12520e8c3cf03a110462a9846a83f71204208400f801e07ea035c06b0ead1a162f4868e807f12d401f45f982ae0f842fc80870de1191e34b83cf0d09078629c853d03c10f4628283d10e71191609b800a87a30aec4f64393872619141e886ec87270f3c1e9864684b31afc12c839281cb039439883c309e212a2398c0e507891cbe4d187da8e571eec348429b8992119208ac0b901760a6a013c0270056045230ac4290f16173615389c889c70f842ab89e086df0dbc271428185021732271c4e30c29033606680088e1f0adc387417b80a201540ae4011802e) (ReplayFast.packedGroup 6 0x6c070891d05ce00b44938061007a23ac0dd81bf088a1f0448740e181be1f3c49140df85de0b9449381591239024e049892512460b94357891c814f15bc51f808d125220dc03a889300f6244c06680a681bb03cc07b88c7010e103a066c72300c206ec0df88eb0922243a053c07b123e029c48e867d05ee0ed2053c56d0b8a0234494807911aa01ec48983370d9e01ac224891b0c12249204ac5410add024e08e891b03362492046c07b122607cc41b80751126006c03c88d500b61b6c48e833b011a248c17284670ada0b2408d88bb00f201343e1408d8db6247419d807b122607cc41b8075112601e446a805b05f2024c5468a3f0762004600d8581088a02343a78010812701e446a81190236231c09688ba811b0a243da88a680df174c0374063866601a41a985d7145a282c530404589fa0392021c043029900fe09a845e805300a415b82bb007e0c9c19e829f0cfa0b7c174831d09821f3c003403f8a5213a42708527053e0334180886306360c642ad833d06920b7c23186e500c500a622280290a6e12e415b8303007e07a42d481bc807f0c140e4818504dd00a629b84b9088a079c13c831f0379002627e8251008e002439d8701010e00a420985b70c72043424d805501a100a6004873b04a21c04043804500121cec1288701010e00a4004873b04a21c0404380a70d1600fc16182b70032069c04a403f8d16080412880090e021cec043808d0a6200fc05384fd01c60ef43ca408d80121cec1288701010e00fc05384e505860234049868b0e1e080428682b70032069c06e80df09261b1436a84150462257a06fc3e7022e05141df40dd811a094400487010e76021c1618093056e00640d3868b014e025653e80f08127002439d82510e02021c014408d80121cec1288701010e01161148029856e05d2004c0090052026401fc2b7058605d4022801880530adc12883e7001200fc27e85c3014e00a42ac403f80120f9c27e82510b86149c053804709720fc401f876f034a0552014c25107ce011c08980090a4e13f42e1842b01ba023404a809309e614441084009814e011c1f382510972052400482c30ec60adc08781130d2e05cc0ba80df01c200a43ff805714ea1db2087c2b701320372004c0a7022a0adc216810f056e06a40a480a7008e0f9c12884b909fa0264089808d01be0254049868f025e0c6c004844301ca13cc0a882118a1e03120d4c2b7035205460a883e7014e011c12884b9016e044c34b8175088a037c15d87f10b46015c2f2876c83530adc0d4815107ce011c128810f057e0264089808d018a0aec1d541a9814e0456222869681bb029c0ba8696805300a415b843e814f029c2228114814f06a41f384fd008e094425c82290d160afc0a7873b0e02021c05382bb056e11ac00c84e3049a0a3c0d380dd01e214bc3f9876281bb03741d5879e83530454161825104221cec3808087088a08a40d482728423149c1f384b909fa0a44222868a822b053c08a407f896a19fc0d584ef00fd05de1d683ec804f009c0bb420b8aa61da20a3c501139d030e21582c3049206ac335814708c21b7c11385cb018608fa104c183045a0dec2a642038852120428089c883ff140424084290b9a07ea0f2c3eb0c3506de09d81b6825304a436841d186e203220dbc6fd0cf105d60ba8173003106c619b8a2e835f129c33b41a38a7a14e410c8a7d0616079a0cfc481088d0606136800882ff0854168417188b61d2a0b6ca7f040629e20b3c1d70431056e02b8ab082a70034162413988ee11f4382413794e22592097c27114fe0792094c20f0cc904861e98384822b0adc0cf810f885a00640ba870e821b0f9c25b818081cb0f9c14c40db89f21a22065c9db0d3502fe1078656816b05c432b40a7849e053c08a40a38d06152203ec45d0d4d01160d482288017002c36a4043849605b427680e4801711ec0054041849e1ef43788099093500a640380f0801700a400586950052053c0208557001600a427f823d05450106014824f001601140208043017e0ad411c4045814615aa021c029049e011402187bd014e0c7c386807c814f00a412783e70086043c3de800b09fe011428486130b6a17dc25985050a060c7c0538209052601542f440a7819610e4210843b0c56196a022c5090c2617dc3f286a68087002c04f80288083002c01483e7049e027c1f28115021e04a402080a7008602fc06f810d026d010e014824f07ce002c04f8129021e0f9413a80430d0a0e1c18f85910089029e014824f07ce002c04f810f0d8a045405380bf01be099c0868744814f00a412783e70016027c08786c502520f9413a80430d0a082c1c3831f0946011637f86a680870cac1f2400b8052053c02284bb0052011c1f386f1001613a426d80a70d8a12643b6400b8052011402383e70de21cec25d824f0a0a10e4053812f0d8a0a1c3b680430452084c146828500161264013817d02ce0f2405a80bd0fc211b424340a78052011405385050872268406d40b5851602d454d811681b71cec02381bb04ee03cc06d848f05b60bf42608121027212ec1f3828f0eda1a2c0b286b6827321443ef889882431c9c3ef874881b7036c46e8961113604742ca801b10a5036e05d88e71312228c438811d0e61011602280a7087219a40e840bd89c21362022c029029e02f421c81790966)) (q (ReplayFast.packedGroup 6 0x22ec07a808104ae0502011c71707d900860118003114e0c7c449831b004203ec07c88d5118e02c4492402380460c7c44940238046235400188a701f60092011c003114e008c46380f9004b0c6c0104023924a0eec2de89251246008c48e802101e61aa40534023924a20dc0018023118e019c01080f30d520312011c003114e03e406c80228043009449189210006229c010883705d60252012c003114e008441b809500f61282011c003114e008404a400f8f6a224a001c025001e000c490892508121b72001c003123a00dc01185d6806f000c48e802512460b74199800f07f220dc03483528047009449182dd0046003c1fc8a0b0706249445d8837015615c446a804f1125000e41b80030db62482001c003112600dc012892305d615c42ba85790ae615942b78a3f00ba008c00783f906a60cd419889251252247c3ee80cd118e244c22c803d11a9000e0128923004600444fd8327063e248448f8331106e01a4175803b0bae1754505830d0dea00d44758003146a073c18483b502b2125a01bc2a7001e0fe404280871176231c08f803711260c9c490804b00c100ee1938921004a248c00783f900d20bac01d404b863e247c19882db05ea20dc49380690076174c16481eb00e20d6a01bc0851176021c463811f054e00443d587ad00c20b6c17a82f1106e249c490805d0ae202bc2b680f711aa2494095834b0566016449481eb0c4100960078063004a00dc016837f0b820f7c25b8542804b0dfc03c8023004a018c15382f30e3a27cc025861c80f3003c008802313f61eac3d680831249018e008800f004620dc1fc87ad123a00dc03c892109420ccc034806306a611242eb8a0b011215c437a889311d627ec19583df088a076c3fd848a8107100420281dc80f3003c2018924806f0e940074023806e224c19380371126041446a8101118e0464079800f07f2248403681430b3615e4011891d066612841ab4023906e00dc449810511aa04044638119001e0fe4079892100da050c2cd8579004600ee18f803b06a5008e15380371126041446a8101118e046400783f901e6248403681430aca041c01282db01060bb4175892712460dfc202858700961c040118018806f003c1f080f3006e20dc03c88d50172248404982db0106128429c8542817302e4463810300f2235441b800f0f561eb40698923064a102a069c05d01e60fe400886db123a0b942b8856f0ae628fc2b28143023a249448d8341093a183c4878495122502e603c88d5106e006c02e800f01e60fe4305845881070f8420f841b0f9e128203cc0f3001e03f40a58157118e01e404184091249020e41b805d124202bc49380b901060ccc198891d123e0bd42a240b9906e01742bb80d28107047c0da82c9010607ac12e823304d6246a057c01b05da02562b8805d0bd901ce13080c6801f01cc00782f905e2025448e8923014f0e0c45d4095801e01cc05582f9011b1b744924073811a02ac45d8925011a01cc4918383123a0d2c130404f80da00444fd831f123e0cc41a985d70baa282c18684670dea000c4758309146a073c3b589130bfe013c48d408d80e60234063409380da006c311408d810a274c4924073801e01cc179891c80e702e446a80af1176046c41b892100da003c16d8333124a0bf403988c7011215ec51780931226023432188928127004407f81f1125217fc48d408d8172235405788bb02362484036800f05fa0ccc16d8089145e07ac0384089924e0b1c41b8a2d141615c401a889300060ed40ca85ab0896081453b4073906e003c16d83f30262247c0398a0b0ae2224c1da8195020228d2039c0110bae06c40f58059069e16e4494407194ee065202dc6bb123d013616e867c801f249400780111379003e00784a10cf9003e016805b0f561eb42e0800f0e3a27cc21483770a021b5c423404b8116022415387ab0f5a0132007c09900b600b42e082a7003201ec004804b0762003c49180110436015c33081470dad012e15380110b0e0ed410d8057040a0b4a011c57d00ca0044475800f004606440ac8893122624a4193831f04360ce40f5804a80df0a9c030405b80b6247415382b900c317c4492405b86fe248c02d892105ba0ae433e405b86fe0ad4491832705720c6c48f8893106e178448e82e50ae215b42c68307075a0fb4492404d88ae0b5201ec3351252181c4924011811a248c008889300e2013401e891d07061f0c45d404f80d601ba01ec011112601cc02882a705a20bd41da401180a22494027801111aa1d344898837007a1c8c0dd81c1037e23ac487802f0f8211142c0403b8662247a008c837003602344918925007a004449083fb08ce15bc2ba8a3f0af200f4008892100b601343da803b06a6229c1988060811b0234449807b123a20dc0088921066600f402d85970ae1023603983b5007a0bf433e407b8f9e249203cc0ab117501d65058570807b0044490805105b600f449182dd14e22472030c0dd123d00f601e80510d7100f6250801180b61eac3d6807b00ea01e4489889311aa20dc00d808d125200f40c8803511d60b6c04980df0b021074030891d0022073451f890f063607b448f833715190186046892900f6244c41b8075112600f42c0801b00b600d416d8170807b0234494807911aa01d4449807b1226016c2b78a3f014e02544538925106e) (ReplayFast.packedGroup 6 0x34c2f540af80de02bc0da82d712c611140ab40af801601bc03883a10bd502360388123023a230c05988da81030fd44b7406f80de000a038c00b00e2157c4b6884f01b2258c040896e80e327cc4b6896301b2213a00bc01700e101d607d811903bd01c611381a70bf501862f9813c80bf0e84005404586421e62014c0070cf1009e2788148800f002c014824f029e155411782a1041a023408a806100ea009c31886a707ce001c02286a30cae19d4038805e800f14cc0034027801615540138100805300a403ac0af001500a60678029036a1a8a014c0290d12002c03a808d0d3501d6067800b079e01d41c380a3070a039c0a6869e81cf002c03a8387097a01f4092871e819f002c057800b045e01c4046869b0052032c03a83870d1218f41b383750956176c35389a3019e152409280e6819f002c11781210872033a090c00b00521a2403a83870a3e1a940a6812080e3002c23780710a3e1a92058c1550d4900a6058800a800f002c14180290e5a191400341bd81c61a4a0bdc17b001506d60ff800a836320541c1884a835b21244ae80d913e625620d4c98f13320364435416b80161474280807882c704ac18d8148827b151402040e9827a03a2020c12b0081014e02989ea824b0c040e1814481d303a40a440ef8d02208c0268820804b0f8c12684bb0a02039401285170a2a049421980fb01de07841148a7d0b5e1e7a092c4bb07c6039428a85170906120409281d082af05ac0ab8163109d05ae0b58852834b204c45a8157115d067e0a8884a8337227c0ac8810832b065440681511139065602680d9101d06060c088cd02a220620c0c04d01b2206a0bfc4190c9606ca023c047037105ee15e850108de18520bac2bf02ea05ec0bf865482170c9c085417f814e05d4280846f09da1b6c234417b857205ec1a0846f02ea029c28086f906c60fd20bdc6db08de05d405385010df2001c0bf80b102f505fe160846f02ea029c28086f9074201ac2528363015203f41be80c082eb0afc15c847e82e71b2c0604041827a0102053c2bf0572029a0b8c12b027a0e020b5c15912e100d616d803482c70b7c33e415985c219f2018c0310cf900ce019867c82af0b9c33e415588ee19f20a9c47d0cf90546175867c829b0b2c33e414b871e19f2078c3ad01e105261e28690828b0c5c3484143876e1a42071c0e30d2105061ed8690827b0f5c348413987aa1a4209ac5290d21028e1c480a2824b0aac0924081854e0202051c3cf014504c64c48383118904be46c851b11c104ae1b686908223199c10786d280830efc3484027804e093c0a780470a6a14cc293852b0d1e109408840278a6a093c0a780270a62053c29a85290a56093c14e80470081009e0ea8027022104961be8588823f154c388411b8d2214a408040e181c205fa08cc0e109e9045607083ee82270384197410f81c2104a086c0e10de5040e07082ac820303842db40ff81c20dda07ec0e10f0503ee070816a81f3038415940ef81c22742072c0e10a8d01660708058810f0c9c04340e189f6002a06fc4f7095e269a06ec44507610366172867c81a7111447e40cf890e02bc24440cd8ea2058a05cc25f0a9a0e2434140b1874201d2057c3a900e902ae02980a8814f04e433e4095840e1dc432c4093931224b40c68950812314043f4408d874e01d2044c52b0301021e54a81e8810b00641138708810702d4332403b8076007203ac22f00e901e603c867c81030bd42f8407b83061a9203cc9f305c50186127806080eb197c01bc0370d4901c6239867c80df1ea4427406d856e0ca2035c0130866054a034c5010b05019e214819e805314ac433400b80161aaa013c7d70a6e14d42988425004e0494014817c80c308bc0304063819e0ecc11d40618aaa1d6202dc8ad0a3622c202cc3df065d013e25f84270afe1fda014c1d300520ac2025c6491091010e22581ac8077061c319400b80761a241c6800b00761c54356400b8076013c06580430096002c37184bd01461a22027c059009e19e202cc00b057619f425b852909fa00ec34484e3048e0f441cc404f8086012c00586e3097a142a025c72f0015010e01d8689071a0f441ec800b096e13f401d86890096010c31e82470daa07d434d85070c32161430889a30a9a0c8c1ff838b04c609942f783fd0279010e25b852909fa002402184e30da9012e353800b096e14a427e803b0d1219d436a804b0012138c32b861f0d35012e33a822307a21a9c01d82470a0e1bec12f861301de152a01ec6a70f020024256403b857e002e00586a2806f060c001402587be1fea010c8550316253a00ec68710a9004617a89f2801f08142324003906e004416d8003114e007400782f1124201a401a85750af2008402d401180de003e41b800f11aa249400882db0aba1282008c003114e0074010891f123a0cdc008892100d2165c01a4011923a003c46a8021123e16f41d68327060e224c03a85d0801f003c09d808c801f24943e7800f0942249401280110121003e00188a7106e007403280350ade28fc01b8327001d00de49289210f9e247400188a7106e007403280350aea15e4010891f066e0d52012c2db0042247c3e7891d054a0cdc00188a700220be417e8921106e249c036801d006a02242b6858f0b8a0b3422585ff1236047403581f7121e1f440988135118e))) (q (q (ReplayFast.packedGroup 6 0x56c0c4802f009a29c401540a7887a108c3524021819e0424042805b001703ac005401d8006008400e84510f11002e005805780ae00bc008c01100f1015e04885b300ae0afc053848912ce0364429400b819e016c29e8109028e03541d88179001617aa026c04d026d02464ba86e100a6024420e40b781d61062050c0530e4900460268011033e2592026c04d02b22142046c0a1011a05440268856814321644bd80d91305023642d815912f9015e190814b0dd900ae0a8804d1095006e23780ef02a2056408f4017802e066c07b88cf02b2207200bc19501ee0602007c081076100160d4800510ca0134437400582a205644c94001805e001405b80bb02221a6c00780010295003e0178001000a02ec007816b01ce0cf4434801b06fa005c012c4450219006e04680179212061c499400f80020014017803301e2034c007801b00f2005c0af401b80020014017803301e2034c007801b02a61a8a00dc86d133603644c88017854e16240c88078801f0cf4050809b00f2003c436899b01b2264415389c706fa0cb407e400f82a605ec3514001800200140128017001e205a00bc0ad005d003e0668057001e078c1a5886a801f20e419e80cd002e00bc042811900361e3429c853d105e00ac007808080af21a41c18860804b04bc0028001004a20e4295802f0036210c0c28057105d0096000818f1072001401780ad034a009440b412f800a00040178839015a205c059802584562162005c0250015047e097800a81df03bc0054111823e002a003c0070221049e003812680d301a40054089800e02220d3c4110015069600383e880cf019c00541a3800e068a0cec007036d065e105800a8253001c09441918406002a0b3c00702cd056e003815a831f001c53e4147828e002a0c6c0070d7d062600385a282df001c32e416d800e1d420b4c0070d65059600386ea82c31b3400540d7800e035a0afc1fb0015057600386b482af001c0d7414f800e1a820a6c3790015052600383ea82871344005413d800e0962092c6050015048e32a800a824315a4005411d800e29d208cc56100150456292800a8213157c0054107800e094a07fc3a9001503e61d3800a81e7147400540f18a2e002a075c5530015039e289800a81a7144400540cf8a02002a066c39f001502ce003826c815f001c0ae40a5800e1b42048c0070439022e240800a810b120c0054081800e0862038c4850015019628d800a80bb148c005405b8a42002a01cc515001500ce28c800a803f0e6c00540178016121400b8033105d005e0058007090a005c10c801a802f002c00b848500ba006e4368839031a210a00bc00b005e0af424285930f660cf443688390752063417f8843088600e428880fe8003001c0058005005e000400d801f00b6005c0eb805d03a600ac15e815b0f660ea417f8407088603e4048402b801600ac35b83290f8e05a405283e301ca1444312405d805e02ec0074017806623b40c7890a801f00bc005800702b6101c17f82a7007214440168a7d022e001c05b809907d21c1c00c84c90536005c00784cb01e2051202dc0070432007a01cc00b000e056c2d84035800e079200fc05b122a006c0c789528037016c00280710016001c2418485005e145c289851b000202b405b8915126622f446b815b0432019400d810d00ba23b400f80350ade28fc01c801507060b644984039801601940178517000200e439081070212076407240398376225401c80f30e39006e0038915043206ec0328001011602040b381d503a6039444a83e300361ecc01a80f30e85020600384f1122a08640dd806502b629f400088ed003e00d42b6856f0b3a28fc0428911010205840b68603046606e40ce8a9703f224e2042c1bb0392072c0e3889501ca00e407980f7119203ac0a14081925613c40dd89110bf605843f188c9077224d2038c00b090601ea02dc18b0572016a02ec00b005e02b41cf82f5126624c41c188bc80b7016c0c888ec80b7016c002405780ae002a02dc00b005e00040cb893700af144c28b8485021a015c2ec4005800a22ac409818b11510016409808100e20754002805b0e7a017401a808100e2075400281bb0ca1020645287a5102501c6003800b00b601c42428219115604a40bc80b5114901c600588b500b602041d1860500e2001c02d815b080d02064598007116a014c370821d00e301c4455405b8016020445a805b010a22bc06c8812811b11142f54085800e204c4548a7102b6062c4554081810201c4455800702b629c2040c46f034901c60cb881280df001c0664057888a13740bc40338f1a1e4449b40318016154c2cc8710805f01bc0058031055e00bc096800b006200cc4b8848511860ca41d4896d12de18041c189628067002c003803108de169c001818d128e29f40ad8080805f00bc4b88003006606344a340338016001c01882af075200bc01980030a46139c4b882190d42071453e8973048a29fc22686b512b500ce017897111fa0624001402f80de002c018848506521f1c0bc802f010a00640af8165127e001c0dd80311196213c4dd894714fa075453f889712b6017400d87e30b4200d2018c007000601bc057805700a2213c03889630a8a0d344b5897303fa1d444ad808d137600cc01889470d8629bc10b85770e9e225a038c00b00de05bc03883a102ae) (ReplayFast.packedGroup 6 0x17743f286a7029a091c02240198002028c3444003802e113c33a80030d49005e0148005004e14ac08080590c7a04fc34d4011897a00ac34e86a4801b0004344400b889e1a9403d86750056088c22a400986d2018a002c02904b6001c00280090d36069c00580cf002d0026000802904b61a24003813f043e1cd431e813b0ff10016002806d00121a8c31e800d05760642006c02904b61a9403d802b0aa21154317863509a6167c2c58395135a09f40aa869b0276050a004c0090d4500160008011000a054c00b812501fe003401a806f0d121a6c1c48954802f11d4352400d8002005c008800502a6049407f800d0d121a6c1c48092802f083413d80288023004430686a280231a8c00282bb0161003612d80288017069c06786a500f600ac39c8452800b002c227800501d60164006400b8dce00d40c940058002032c005869b000a00a412d86a301be195c0088047001d00460008689017219d2002c02900021f1400580db01961a9c01e804f09d61a940338030800711d421181ee80030f8c00080110226001a000c19d0572017c008800101e6033c03c8011000203cc06789f307c6139400183f90166008c0ba898b024e052c4ca400187c6000c1fc80b3000200140bb86c1002e03041b183c0802f000c1fc8001016600140bb86c1064a00441f1831b01120394010810306fa0afc091810700d60c9c0168021004a06240ef80fb003100161f1800307f202cc0958061011a008c18d8040800300841f1800307f2052c0028135025605c40308097004a027c04d80e901ae0c7c1b5802301da000400b801a800b000c0a583f902ee239400e88b7100600841f180c1025a0f04469805501ea001408580d6803b000c0a5880300420df4012836a8007000c0b4819d003a00bc01b800302d2067400e82b9003e0f7405b86db002203cc067812702ea238c1ce832701ae03b445080f711a100be00f83dd007202da001c2b9005e02cc019805f0005008e1a0831b0045000e00883e301e61394067838113e605d4001403380661b6c00a80b3007604ac0b8812301360c6c074403b82ee21744c380d912fd00ce05983dd003e067405b86db02ea00cc01b803982e61e9a01bc01f016600441ee864b01a200841be802d020602dc1ce80ed07ba0c9c04d801f0022001c0b1817f06de063c03a4033803e0584001c981000604c2017c19d0d3600763648011857214ec013801d002200bc21885cd006500be0178027002201e2019c53b004e0074008843108d100be29c853d000e03ac0c48087005d00c605f8028805f017c219402b80521bbc25f84bd0056096c35386a3096210ac32b81990cd619d4346875d046d00ae27b8423005600bc1118221087212f401980310ce900ce224807c8063195c12481ab0cfe171c25a80350b9100be26b85ad06c900ae12d84d50411000e0568002804f03c4001402181ce000a00ec0d3000500560328002802300cc001400f8d4e14fc351400581c20012006c0810325001e01480bf04f5000e0088037001a001c0da80150006017c00e800f031a045c1548588803b1c4c0bc40158006062406a83b102f20ed401c8100802303fc001400d800e002e34d8029027e18f2003c0f90007000c0068007022a01c40bc800b0761001e006800b000e000c048801100e20bdc0bc801311f60e0c2fe803f1201004e14b80828023002c1da400d809a002e0018080800f000c00380cf0212021402d80810015001e017801100060204006811508de01c40bc8013016a23cc0038015006205ba00ac7370bea268c3ed8028801b0aec006800302f2020400980b5120223cc050864d000d004e094827b014900360018081001a0b644f883b0801b0d2c0b680030102003403883b4801b000c0bc890102ae096c4af40038056009c001805502b602a41d883b500e21f1a001c049004e0084028801d031e053c054801505b2003400185df00760572006c021004e00ac00e818f0152005416c800d00261e7c08e814f00a201240b381d302fa014c0388042803b01440248027005600841d88057076a0b64038801d0f8e02ac266401d8006012c00e815c80a30124013812d01aa00ac124824109e2139c047805d01520324038818f021a0ec2024c027025a05b40a4813301660254122402780560084013816d006a000c20e805705b206c40c585e2804f008401380730092053c00180c5018e014403f85bb020a0592039c027004201240a780eb00b6139c33f800300a3113c0254027804e008402881e280af0ed41d8807106510146013802b00a201540ad833f06960b3c02b80af018a026404e80190b8e0d8202bc34b0241009e0018077004e25d405d81b0804f01cc02a80510042015c1a380bd02ee02bc0de80e30282009a057c0af0f3d01ce010805700e602f6075805880e701dc0018091036201cc05dc18b129501de010802b00ae000c0c7815b00ee0c2c2fd84e700b603ac04883f5036201740c380711202075405d4077831e01dc3cf40bb82b6063c18585fb09ce089402d81a3034205f202bc00300ae23044ac838312b9010e021815d12bd014e02981b301d6065c09c80bc80af060c0ae402b804200ac02b848901d61114026818f034a016415f81ad027a0c8420b404d804200ac06e84888057045402b401186a20042010c0cf0212021402d80eb0042)) (q (ReplayFast.packedGroup 2 0x32c09d82fa80070004002802708721a2400184bd00561a9400786750012091c1e5811a8013000425d8689000a009c014846f0a7e1a9c293870b0d6204040cc8301028a002431e400f80020014013846f0022043c123800e800700140138015002e113c001806900021a24002846f00321a6c2a7862d0bee) (q (ReplayFast.packedGroup 1 0x1a8c0068003010210e40bc8029017e00140138015002623d400080690641000600080050052000c21c80130cae1314013846f09121a94053827f078e) (ReplayFast.packedGroup 0 0x1c0028001011611bc01486a5009e1a9c061800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18139 : (runProg 6 (evenMask 217) (s18139,get4 s18139 0) p18139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h47 h56 h64 h68 h76 h83 h84 h90 h91 h98 h102 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u63 := (R (R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120) u127 127)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s18139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6688,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1158 71),Z2481,Z3789⟩,⟨⟨(R u1 Z392 1),(R Z6891 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1633,Z2694,(R (R Z5374 u26 26) u90 90)⟩,⟨⟨Z683,(R (R Z7528 u28 28) u47 47),Z683,Z683⟩,Z1871,(R u121 Z3046 121),(R (R Z5835 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z919 20) 27),Z7780,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,Z2185,Z3384,Z6296⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6786 u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1235,Z2507,Z3874⟩,⟨⟨(R u76 Z481 76),Z7020,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1658,Z2767,(R (R Z5404 u26 26) u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R Z7592 u28 28) u83 83),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u102 Z1960 102),Z3120,(R Z6004 u68 68)⟩,⟨(R Z1049 u5 5),(R u76 Z2284 76),Z3521,Z6384⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z6829 u28 28) u68 68),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1496,(R Z2586 u34 34),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z7248 u28 28),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,(R u102 (R u98 Z1756 98) 102),(R u63 Z2839 63),Z5561⟩,⟨⟨(R Z779 u12 12),(R Z7688 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u71 Z2012 71),(R u126 Z3206 126),Z6068⟩,⟨Z1088,Z2344,Z3619,Z6468⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6864 u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u63 Z1569 63),Z2656,Z5287⟩,⟨⟨Z632,Z7470,Z632,Z632⟩,Z1825,(R u121 Z2954 121),Z5691⟩,⟨⟨(R u1 Z817 1),(R Z7739 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u102 Z2071 102),Z3321,Z6200⟩,⟨Z1124,(R u126 Z2390 126),Z3713,(R Z6562 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6712,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1171 71),Z2489,Z3823⟩,⟨⟨(R u65 Z421 65),Z6896,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1639,(R (R Z2715 u84 84) u120 120),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z696,Z7557,Z696,Z696⟩,(R (R Z1894 u5 5) u38 38),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R Z5860 u56 56) u120 120)⟩,⟨⟨(R u20 Z974 20),Z7792,(R u20 Z974 20),(R u20 Z974 20)⟩,(R u43 Z2243 43),Z3390,(R Z6312 u28 28)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z6793 u68 68) u83 83),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R (R Z1282 u90 90) u91 91),(R u121 Z2535 121),Z3880⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z7102 u83 83),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,(R u98 (R u65 Z1692 65) 98),Z2772,(R (R Z5413 u26 26) u90 90)⟩,⟨⟨(R u71 Z739 71),(R (R Z7596 u28 28) u83 83),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u102 Z1966 102),(R u126 (R u121 Z3156 121) 126),(R Z6016 u68 68)⟩,⟨Z1056,(R u76 Z2288 76),Z3545,(R Z6408 u83 83)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z6839 u28 28) u68 68),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u126 Z1535 126),Z2613,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z7327 u83 83),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,(R u43 Z1770 43),(R (R Z2873 u120 120) u127 127),Z5577⟩,⟨⟨(R u76 Z785 76),(R Z7693 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u71 Z2019 71),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),Z6086⟩,⟨Z1105,(R u62 Z2351 62),Z3645,Z6492⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6874 u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1582,(R Z2663 u83 83),(R (R Z5307 u56 56) u120 120)⟩,⟨⟨(R Z646 u69 69),(R Z7490 u83 83),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1835,(R u121 Z2958 121),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z7753 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 Z2089 57),Z3339,Z6232⟩,⟨Z1128,Z2429,Z3737,Z6588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6727 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1206 u56 56),Z2498,Z3858⟩,⟨⟨(R u65 Z428 65),Z6900,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1646,Z2719,(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z702,(R Z7573 u83 83),Z702,Z702⟩,(R u102 Z1900 102),Z3104,(R Z5968 u68 68)⟩,⟨⟨(R u20 Z982 20),Z7825,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u43 Z2248 43),Z3446,Z6332⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z6802 u68 68),(R u20 Z157 20),(R u20 Z157 20)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R u121 Z2547 121),Z3884⟩,⟨⟨(R u76 Z578 76),Z7163,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u65 Z1700 65),(R u126 Z2803 126),Z5513⟩,⟨⟨(R u71 Z746 71),(R Z7613 u83 83),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1981 7),(R u126 Z3195 126),Z6030⟩,⟨(R Z1070 u69 69),(R (R Z2318 u47 47) u61 61),Z3579,(R Z6424 u83 83)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z6844 u28 28) u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u126 Z1546 126),Z2632,(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z615,Z7381,Z615,Z615⟩,(R (R Z1813 u67 67) u107 107),(R u57 Z2945 57),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u76 Z797 76),Z7701,(R u76 Z797 76),(R u76 Z797 76)⟩,Z2030,(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),Z6124⟩,⟨Z1109,(R u62 Z2364 62),Z3665,Z6516⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z6879 u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1603 u127 127),Z2668,(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R Z651 u69 69),(R Z7499 u83 83),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u98 Z1845 98),(R u121 Z2963 121),(R (R Z5776 u56 56) u120 120)⟩,⟨⟨(R u20 Z877 20),(R Z7761 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u121 Z2119 121),Z3353,Z6248⟩,⟨(R u7 Z1137 7),(R (R Z2450 u107 107) u127 127),Z3762,Z6632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6772 u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1230 u84 84) u120 120),Z2503,Z3863⟩,⟨⟨(R u76 Z467 76),(R Z6997 u28 28),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1653,(R Z2741 u61 61),(R (R Z5399 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z7586 u83 83),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1923 u69 69),Z3116,(R Z5984 u68 68)⟩,⟨⟨Z1023,(R Z7843 u47 47),Z1023,Z1023⟩,Z2256,Z3472,Z6360⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6813 u68 68) u83 83),(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1470 u30 30) u61 61),Z2560,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R u76 Z585 76),(R Z7205 u28 28),(R u76 Z585 76),(R u76 Z585 76)⟩,(R u102 (R u98 Z1749 98) 102),(R u126 Z2816 126),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨Z754,(R Z7626 u83 83),Z754,Z754⟩,(R u7 Z1993 7),(R u126 Z3201 126),Z6048⟩,⟨(R Z1075 u69 69),Z2334,Z3613,(R Z6448 u83 83)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6851 u68 68),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u63 Z1557 63),Z2644,Z5227⟩,⟨⟨(R Z625 u5 5),(R Z7446 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z2949 121),Z5670⟩,⟨⟨(R u76 Z802 76),(R Z7734 u28 28),(R u76 Z802 76),(R u76 Z802 76)⟩,(R u102 Z2057 102),(R (R Z3315 u120 120) u127 127),Z6180⟩,⟨Z1118,(R u126 (R u102 Z2382 102) 126),Z3696,(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z6887,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1614,Z2680,(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z657,(R Z7522 u28 28),Z657,Z657⟩,(R u98 Z1855 98),(R u62 (R u57 Z2971 57) 62),(R (R Z5825 u56 56) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7768 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2160 u34 34),Z3373,Z6272⟩,⟨(R u7 Z1145 7),Z2454,Z3778,Z6656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6692 u47 47),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1163 71),Z2485,Z3792⟩,⟨⟨(R u1 Z398 1),Z6892,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1634,Z2700,(R (R Z5376 u26 26) u90 90)⟩,⟨⟨Z684,(R Z7529 u28 28),Z684,Z684⟩,Z1885,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z5840 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z7787,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u43 Z2198 43),Z3385,(R Z6300 u83 83)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6788 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u57 Z2509 57),Z3875⟩,⟨⟨Z484,Z7032,Z484,Z484⟩,Z1659,Z2769,(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z722 7),(R (R Z7593 u28 28) u83 83),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u102 (R u98 Z1961 98) 102),Z3121,(R Z6008 u68 68)⟩,⟨Z1051,Z2285,Z3522,(R Z6392 u47 47)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z6834 u68 68),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1497,(R u98 Z2596 98),Z4987⟩,⟨⟨(R u76 Z595 76),(R Z7252 u28 28),(R u76 Z595 76),(R u76 Z595 76)⟩,(R u102 (R u98 Z1757 98) 102),Z2863,Z5562⟩,⟨⟨(R Z780 u12 12),(R Z7690 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u71 Z2013 71),(R u126 Z3208 126),Z6076⟩,⟨(R Z1098 u30 30),Z2345,Z3620,Z6472⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6865 u68 68),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u63 (R u27 Z1571 27) 63),Z2660,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨Z635,Z7472,Z635,Z635⟩,Z1826,(R u121 Z2955 121),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z7749 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2081 u120 120),Z3326,Z6208⟩,⟨Z1125,(R u126 (R u102 Z2391 102) 126),Z3716,Z6576⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6713 u68 68),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u71 Z1175 71),Z2491,Z3830⟩,⟨⟨(R u65 Z422 65),Z6897,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1640,(R Z2716 u84 84),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z699,Z7559,Z699,Z699⟩,(R (R Z1895 u5 5) u38 38),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R Z5869 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),(R Z7794 u47 47),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u43 Z2244 43),Z3441,Z6316⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6795 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z1358 27),(R u121 Z2538 121),Z3881⟩,⟨⟨(R u76 Z573 76),Z7123,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u98 (R u65 Z1694 65) 98),(R u62 Z2777 62),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z740 71),(R Z7600 u83 83),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u102 (R u98 Z1969 98) 102),(R u126 (R u121 Z3157 121) 126),(R (R Z6020 u47 47) u68 68)⟩,⟨Z1058,(R Z2289 u107 107),Z3550,(R (R Z6410 u28 28) u83 83)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z6841 u28 28) u68 68),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u126 Z1536 126),Z2619,(R (R Z5196 u26 26) u90 90)⟩,⟨⟨Z599,(R Z7357 u28 28),Z599,Z599⟩,(R u43 Z1773 43),(R (R Z2875 u120 120) u127 127),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨Z788,(R (R Z7694 u28 28) u47 47),Z788,Z788⟩,(R u71 Z2021 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z6092 u47 47)⟩,⟨Z1106,(R u62 Z2354 62),Z3651,Z6500⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z6875 u47 47) u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1600 u91 91),(R Z2664 u83 83),Z5308⟩,⟨⟨(R Z647 u69 69),(R (R Z7491 u28 28) u83 83),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1836,(R u121 Z2959 121),(R (R Z5765 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z7754 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 (R u43 Z2095 43) 57),Z3341,Z6236⟩,⟨Z1129,Z2431,Z3739,(R Z6592 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6743 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1210,Z2500,Z3859⟩,⟨⟨(R u65 Z430 65),(R (R Z6961 u28 28) u83 83),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1649,Z2723,(R (R Z5395 u26 26) u90 90)⟩,⟨⟨Z703,(R (R Z7578 u28 28) u83 83),Z703,Z703⟩,(R u102 Z1902 102),Z3106,(R Z5972 u68 68)⟩,⟨⟨(R u20 Z983 20),(R Z7827 u47 47),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u43 Z2250 43),Z3469,(R Z6340 u47 47)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z6804 u68 68),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1447,(R u121 Z2548 121),Z3885⟩,⟨⟨(R u76 Z579 76),(R Z7164 u47 47),(R u76 Z579 76),(R u76 Z579 76)⟩,(R u65 Z1701 65),(R u126 (R u102 Z2806 102) 126),Z5514⟩,⟨⟨(R u71 Z748 71),(R Z7623 u83 83),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1984 7),(R u126 Z3197 126),Z6032⟩,⟨(R Z1072 u69 69),(R Z2320 u61 61),Z3589,(R Z6428 u83 83)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z6846 u28 28) u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1547 u90 90),(R Z2635 u59 59),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R Z620 u5 5),(R Z7392 u47 47),(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1814 u67 67),(R u57 Z2946 57),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨Z798,Z7725,Z798,Z798⟩,(R Z2052 u38 38),(R u126 Z3302 126),Z6168⟩,⟨Z1113,(R u62 Z2367 62),Z3689,(R Z6524 u47 47)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6884,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1604 u91 91) u127 127),Z2669,(R (R Z5336 u26 26) u90 90)⟩,⟨⟨Z652,(R Z7512 u28 28),Z652,Z652⟩,(R u98 Z1846 98),(R u121 Z2964 121),(R (R Z5783 u56 56) u120 120)⟩,⟨⟨Z897,(R Z7762 u28 28),Z897,Z897⟩,(R u121 Z2128 121),Z3355,Z6252⟩,⟨(R u7 Z1139 7),(R Z2451 u127 127),Z3763,Z6636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6774 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1231 u84 84) u120 120),Z2504,Z3866⟩,⟨⟨(R u76 Z470 76),(R Z6999 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1655,(R Z2744 u61 61),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R Z7588 u28 28) u83 83),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u102 (R u98 Z1951 98) 102),Z3117,(R Z5988 u68 68)⟩,⟨⟨Z1032,Z7844,Z1032,Z1032⟩,Z2280,Z3475,Z6368⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z6814 u68 68) u83 83),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R (R Z1471 u30 30) u61 61),(R Z2581 u34 34),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u76 Z588 76),(R (R Z7217 u28 28) u83 83),(R u76 Z588 76),(R u76 Z588 76)⟩,(R u102 (R u98 Z1750 98) 102),(R u126 (R u102 Z2818 102) 126),Z5519⟩,⟨⟨Z758,(R (R Z7627 u47 47) u83 83),Z758,Z758⟩,(R u7 Z1996 7),(R u126 Z3202 126),(R Z6052 u83 83)⟩,⟨Z1076,Z2336,Z3614,Z6452⟩⟩,⟨⟨⟨Z334,(R Z6852 u68 68),Z334,Z334⟩,(R u63 (R u27 Z1560 27) 63),Z2645,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨Z628,(R Z7448 u28 28),Z628,Z628⟩,Z1818,(R u121 Z2951 121),Z5683⟩,⟨⟨(R u76 Z803 76),(R Z7736 u28 28),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u102 Z2058 102),Z3317,(R Z6184 u83 83)⟩,⟨Z1119,(R u126 Z2384 126),Z3707,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z6888 u83 83),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u20 Z2681 20),(R (R Z5359 u26 26) u90 90)⟩,⟨⟨Z663,(R Z7524 u28 28),Z663,Z663⟩,(R u98 Z1856 98),(R u126 (R u121 Z2992 121) 126),Z5828⟩,⟨⟨(R Z913 u84 84),Z7777,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u98 Z2164 98),Z3375,Z6276⟩,⟨(R u7 Z1146 7),Z2472,Z3782,(R Z6664 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6694,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1165 71),Z2486,Z3803⟩,⟨⟨(R u65 Z415 65),Z6894,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1637,Z2706,(R (R Z5377 u26 26) u90 90)⟩,⟨⟨Z689,(R Z7530 u28 28),Z689,Z689⟩,Z1888,Z3071,(R (R Z5854 u56 56) u120 120)⟩,⟨⟨(R u20 Z971 20),(R Z7788 u47 47),(R u20 Z971 20),(R u20 Z971 20)⟩,(R (R (R u43 Z2210 43) u47 47) u59 59),Z3386,Z6304⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6789 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1279 121),(R u57 Z2512 57),Z3876⟩,⟨⟨(R Z491 u90 90),Z7090,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u1 Z1672 1),Z2770,(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z7594 u28 28) u47 47) u83 83),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u102 (R u98 Z1962 98) 102),Z3123,(R Z6012 u68 68)⟩,⟨Z1053,(R u76 Z2286 76),Z3524,Z6400⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z6835 u68 68),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1498,(R u98 Z2602 98),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z7263,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,(R u98 Z1762 98),Z2864,(R (R Z5563 u56 56) u120 120)⟩,⟨⟨Z782,(R Z7691 u28 28),Z782,Z782⟩,(R u71 Z2016 71),(R u126 Z3209 126),Z6080⟩,⟨Z1103,Z2346,Z3642,Z6476⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z6866 u47 47) u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u63 (R u27 Z1572 27) 63),(R Z2661 u83 83),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z641,(R Z7483 u47 47),Z641,Z641⟩,Z1827,(R u121 Z2956 121),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z7750 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2083,Z3328,Z6212⟩,⟨Z1126,(R u126 Z2393 126),Z3733,Z6580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6724 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,Z2495,Z3835⟩,⟨⟨(R u65 Z424 65),(R Z6898 u47 47),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1641,(R (R Z2717 u84 84) u120 120),(R (R Z5391 u26 26) u90 90)⟩,⟨⟨Z700,(R Z7561 u47 47),Z700,Z700⟩,(R Z1897 u5 5),Z3102,(R Z5956 u68 68)⟩,⟨⟨(R u20 Z977 20),Z7823,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u43 Z2245 43),Z3443,Z6324⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z6796 u28 28) u68 68),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u121 Z2542 121),Z3882⟩,⟨⟨(R u76 Z575 76),(R Z7132 u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,(R u98 (R u65 Z1695 65) 98),(R u62 Z2781 62),Z5509⟩,⟨⟨(R u71 Z742 71),(R Z7601 u83 83),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u102 Z1974 102),(R u62 Z3191 62),(R Z6024 u68 68)⟩,⟨Z1064,Z2295,Z3574,(R (R Z6412 u28 28) u83 83)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z6842 u28 28) u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u126 Z1541 126),Z2620,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z606,Z7378,Z606,Z606⟩,(R Z1788 u3 3),(R (R Z2876 u120 120) u127 127),(R (R Z5581 u56 56) u120 120)⟩,⟨⟨(R u76 Z795 76),(R Z7695 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u71 Z2022 71),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z6100⟩,⟨Z1107,(R u62 Z2358 62),Z3661,Z6508⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6876 u68 68),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1601 u91 91) u127 127),(R Z2665 u83 83),(R (R Z5330 u26 26) u90 90)⟩,⟨⟨(R Z649 u69 69),(R Z7496 u83 83),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1837,(R u121 Z2961 121),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z7759 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2115 121),Z3351,Z6240⟩,⟨(R u7 Z1132 7),(R (R Z2448 u107 107) u127 127),Z3756,Z6596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6754 u28 28) u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1222,Z2501,Z3860⟩,⟨⟨(R u65 Z431 65),(R Z6966 u83 83),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1650,Z2731,(R (R Z5397 u26 26) u90 90)⟩,⟨⟨Z704,(R Z7583 u83 83),Z704,Z704⟩,(R u102 Z1903 102),Z3114,(R Z5976 u68 68)⟩,⟨⟨(R u20 Z986 20),Z7828,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2253,Z3470,Z6348⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z6807 u68 68) u83 83),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1461,(R u121 Z2550 121),Z3886⟩,⟨⟨(R u76 Z582 76),Z7165,(R u76 Z582 76),(R u76 Z582 76)⟩,(R u102 (R u98 Z1743 98) 102),(R u126 Z2807 126),Z5516⟩,⟨⟨(R u71 Z749 71),(R (R Z7624 u47 47) u83 83),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1987 7),(R u126 Z3198 126),Z6040⟩,⟨(R Z1073 u69 69),Z2325,Z3591,(R Z6432 u83 83)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z6847 u28 28) u68 68),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1553,Z2640,(R (R Z5204 u26 26) u90 90)⟩,⟨⟨(R Z621 u5 5),(R (R Z7413 u28 28) u83 83),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1815 u67 67) u107 107),(R u57 Z2947 57),(R (R Z5647 u56 56) u120 120)⟩,⟨⟨Z799,(R Z7727 u47 47),Z799,Z799⟩,(R (R Z2053 u38 38) u56 56),(R u126 Z3303 126),Z6172⟩,⟨Z1114,(R u126 Z2377 126),Z3690,Z6528⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6885,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1605 u91 91) u127 127),(R u20 Z2670 20),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z653,Z7518,Z653,Z653⟩,(R u98 Z1847 98),(R u62 (R u57 Z2966 57) 62),(R (R Z5786 u56 56) u120 120)⟩,⟨⟨Z909,(R (R Z7763 u28 28) u47 47),Z909,Z909⟩,(R Z2157 u34 34),Z3359,Z6260⟩,⟨(R u7 Z1141 7),(R (R Z2452 u107 107) u127 127),Z3775,(R Z6644 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6775 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1233 u84 84) u120 120),Z2505,Z3868⟩,⟨⟨(R u76 Z477 76),Z7017,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1656,Z2761,(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z7590 u28 28) u83 83),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u102 Z1954 102),Z3118,(R (R Z5992 u28 28) u68 68)⟩,⟨(R Z1044 u5 5),(R u76 Z2281 76),Z3517,Z6376⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z6816 u68 68) u83 83),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1487,Z2582,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u76 Z591 76),(R Z7222 u83 83),(R u76 Z591 76),(R u76 Z591 76)⟩,(R u98 Z1752 98),Z2825,Z5524⟩,⟨⟨Z773,(R Z7633 u28 28),Z773,Z773⟩,(R u71 Z2007 71),(R u126 Z3203 126),Z6056⟩,⟨Z1077,Z2339,Z3615,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6853 u47 47) u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u27 Z1564 27),Z2647,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨Z629,(R Z7451 u28 28),Z629,Z629⟩,Z1823,(R u121 Z2952 121),(R (R Z5684 u56 56) u120 120)⟩,⟨⟨Z808,(R Z7737 u28 28),Z808,Z808⟩,(R u102 Z2067 102),Z3318,Z6188⟩,⟨Z1121,(R u126 Z2386 126),Z3708,(R Z6552 u28 28)⟩⟩,⟨⟨⟨(R Z386 u68 68),Z6889,(R Z386 u68 68),(R Z386 u68 68)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u20 Z2682 20),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z679,(R Z7526 u28 28),Z679,Z679⟩,(R u98 Z1858 98),(R u126 (R u121 Z2996 121) 126),(R (R Z5829 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7778,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u98 Z2171 98),Z3376,(R Z6284 u47 47)⟩,⟨(R u7 Z1148 7),(R (R Z2475 u47 47) u64 64),Z3783,Z6672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6708 u47 47),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1169 71),Z2487,Z3805⟩,⟨⟨(R u65 Z418 65),Z6895,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1638,(R (R Z2714 u84 84) u120 120),(R (R Z5378 u26 26) u90 90)⟩,⟨⟨Z695,Z7537,Z695,Z695⟩,(R (R Z1893 u5 5) u38 38),(R (R Z3092 u59 59) u64 64),(R (R Z5857 u56 56) u120 120)⟩,⟨⟨(R u20 Z973 20),(R Z7791 u47 47),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2242,Z3388,Z6308⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6791 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1280 121),(R u57 Z2518 57),Z3878⟩,⟨⟨Z493,(R (R Z7097 u28 28) u83 83),Z493,Z493⟩,(R u98 (R u65 Z1689 65) 98),Z2771,(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z736 71),(R (R Z7595 u28 28) u83 83),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u102 (R u98 Z1963 98) 102),(R u126 (R u121 Z3155 121) 126),(R Z6014 u68 68)⟩,⟨Z1054,(R u76 Z2287 76),Z3534,(R Z6404 u83 83)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z6837 u68 68),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u126 Z1530 126),Z2608,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z7322 u28 28) u83 83),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,Z1765,(R (R Z2872 u120 120) u127 127),(R (R Z5574 u56 56) u120 120)⟩,⟨⟨(R Z783 u12 12),(R Z7692 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u71 Z2018 71),(R u126 Z3210 126),Z6084⟩,⟨Z1104,Z2348,Z3644,(R Z6484 u47 47)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6867 u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1581,(R Z2662 u83 83),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨Z644,Z7484,Z644,Z644⟩,Z1828,(R u121 Z2957 121),(R (R Z5702 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z7752 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 (R u43 Z2086 43) 57),Z3337,(R Z6224 u47 47)⟩,⟨Z1127,(R u126 (R u102 Z2394 102) 126),Z3735,Z6584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6726 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1193 20),Z2497,Z3854⟩,⟨⟨(R u65 Z427 65),Z6899,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1643,(R (R Z2718 u84 84) u120 120),(R (R Z5393 u26 26) u90 90)⟩,⟨⟨Z701,(R (R Z7568 u28 28) u83 83),Z701,Z701⟩,(R u102 Z1899 102),Z3103,(R Z5964 u68 68)⟩,⟨⟨(R u20 Z980 20),(R Z7824 u47 47),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u43 Z2247 43),Z3445,Z6328⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z6801 u68 68),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u76 Z1439 76),(R u121 Z2544 121),Z3883⟩,⟨⟨(R u76 Z576 76),Z7153,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u65 Z1698 65),(R u62 Z2790 62),Z5511⟩,⟨⟨(R u71 Z745 71),(R Z7603 u83 83),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1977,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6028 u68 68)⟩,⟨Z1067,(R (R Z2316 u47 47) u61 61),Z3575,(R Z6416 u83 83)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z6843 u28 28) u68 68),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u126 Z1542 126),Z2623,(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z609,Z7379,Z609,Z609⟩,Z1792,(R Z2877 u127 127),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u76 Z796 76),(R Z7696 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u71 Z2023 71),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z6120 u83 83)⟩,⟨Z1108,(R u62 Z2360 62),Z3663,Z6512⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z6878 u47 47) u68 68),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1602 u91 91) u127 127),Z2666,(R (R Z5332 u26 26) u90 90)⟩,⟨⟨(R Z650 u69 69),(R Z7497 u83 83),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1838,(R u121 Z2962 121),Z5772⟩,⟨⟨Z864,(R (R Z7760 u28 28) u47 47),Z864,Z864⟩,(R u121 Z2117 121),Z3352,(R Z6244 u83 83)⟩,⟨(R u7 Z1135 7),(R Z2449 u107 107),Z3760,Z6600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6759 u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1229 u84 84),Z2502,Z3861⟩,⟨⟨Z440,(R Z6996 u28 28),Z440,Z440⟩,Z1652,Z2735,(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z705,(R Z7584 u83 83),Z705,Z705⟩,(R u102 Z1905 102),Z3115,(R (R Z5980 u68 68) u83 83)⟩,⟨⟨(R u20 Z989 20),(R Z7834 u47 47),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2254,Z3471,(R Z6352 u83 83)⟩⟩,⟨⟨⟨Z247,(R (R (R Z6808 u28 28) u68 68) u83 83),Z247,Z247⟩,(R (R Z1469 u30 30) u61 61),(R u121 Z2551 121),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R u76 Z584 76),(R Z7167 u47 47),(R u76 Z584 76),(R u76 Z584 76)⟩,(R u102 (R u98 Z1744 98) 102),(R u126 (R u102 Z2815 102) 126),Z5517⟩,⟨⟨(R u71 Z751 71),(R Z7625 u83 83),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1990 7),(R u126 Z3199 126),Z6044⟩,⟨(R Z1074 u69 69),Z2328,Z3595,(R (R Z6440 u47 47) u83 83)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6849 u68 68),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u27 Z1554 27),Z2642,(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R Z623 u5 5),(R Z7418 u83 83),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1816 u67 67) u107 107),(R (R (R u57 Z2948 57) u59 59) u61 61),Z5665⟩,⟨⟨Z800,Z7729,Z800,Z800⟩,(R Z2055 u56 56),(R u126 Z3306 126),Z6176⟩,⟨Z1115,(R u126 Z2380 126),Z3691,Z6532⟩⟩,⟨⟨⟨(R u71 Z368 71),Z6886,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1606,(R u20 Z2676 20),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨Z654,Z7520,Z654,Z654⟩,Z1850,(R u62 (R u57 Z2970 57) 62),(R (R Z5820 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7765 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2159,Z3372,Z6268⟩,⟨(R u7 Z1143 7),(R (R Z2453 u107 107) u127 127),Z3776,Z6652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6783 u28 28) u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1234 u84 84) u120 120),Z2506,Z3873⟩,⟨⟨(R u76 Z479 76),Z7018,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1657,Z2766,(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R Z7591 u28 28) u83 83),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u102 (R u98 Z1957 98) 102),Z3119,(R Z5996 u68 68)⟩,⟨(R Z1046 u5 5),Z2282,Z3519,Z6380⟩⟩,⟨⟨⟨Z287,(R (R Z6819 u28 28) u68 68),Z287,Z287⟩,Z1495,(R Z2585 u34 34),Z4966⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z7238 u28 28),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,(R u102 (R u98 Z1755 98) 102),(R u63 Z2836 63),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨Z774,(R Z7647 u28 28),Z774,Z774⟩,(R u71 Z2010 71),(R u126 Z3205 126),Z6060⟩,⟨Z1079,Z2342,Z3616,Z6460⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6854 u68 68),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u63 (R u27 Z1566 27) 63),Z2651,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨Z631,(R Z7458 u47 47),Z631,Z631⟩,Z1824,(R u121 Z2953 121),(R (R Z5690 u56 56) u120 120)⟩,⟨⟨Z811,(R (R Z7738 u28 28) u47 47),Z811,Z811⟩,(R u102 Z2069 102),Z3319,Z6192⟩,⟨Z1123,(R u126 (R u102 Z2388 102) 126),Z3710,(R (R Z6560 u28 28) u47 47)⟩⟩,⟨⟨⟨Z387,Z6890,Z387,Z387⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u20 Z2686 20),(R (R Z5361 u26 26) u90 90)⟩,⟨⟨Z680,(R Z7527 u28 28),Z680,Z680⟩,(R Z1869 u68 68),(R u126 (R u121 Z2997 121) 126),(R (R Z5832 u56 56) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7779 u47 47),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u98 Z2177 98),Z3382,Z6292⟩,⟨(R u7 Z1149 7),(R (R Z2477 u47 47) u64 64),Z3787,(R Z6680 u47 47)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18139 ok18139)
