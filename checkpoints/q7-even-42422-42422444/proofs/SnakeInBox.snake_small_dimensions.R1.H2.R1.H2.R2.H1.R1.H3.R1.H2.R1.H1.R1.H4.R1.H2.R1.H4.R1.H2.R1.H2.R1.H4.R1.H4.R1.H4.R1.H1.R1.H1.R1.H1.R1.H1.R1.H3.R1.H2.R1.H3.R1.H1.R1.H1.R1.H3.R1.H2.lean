import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s22311 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351439925259) (lf 90117) (lf 90117)) (node (lf 56627600613411) (lf 109964048269376) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695947) (lf 104462731952136) (lf 1695947) (lf 1695947)) (lf 3440925)) (node (node (lf 352267) (lf 1035913683047989276) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 8486529217773582450784) (lf 4228243495) (lf 4228243495)) (node (lf 136903762026697) (lf 891794094777647124) (lf 136903762026697) (lf 136903762026697)) (lf 3318163)) (node (node (lf 46732801187861) (lf 954857684640104492) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 1103473178237517846) (lf 136352328261814) (lf 136352328261814)) (node (lf 135805726941351) (lf 828755800662294560) (lf 135805726941351) (lf 135805726941351)) (lf 1116978478823964700)) (node (node (lf 2214846491) (lf 116554004594740) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1103490773510832196) (lf 15235375299) (lf 15235375299)) (node (lf 8121147447) (lf 14899675230) (lf 8121147447) (lf 8121147447)) (lf 100064886964278))) (node (node (node (lf 1335431) (lf 774704900767809564) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508196) (lf 954873077937373256) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (lf 3309867)) (node (node (lf 253969) (lf 1035922479140667432) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 1103458883646619656) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810589) (lf 12349243412) (lf 1810589) (lf 1810589)) (lf 3359083)) (node (node (lf 819742003734659206) (lf 864785693569187884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 134703730999322) (lf 12953559197) (lf 12953559197)) (node (lf 892973) (lf 93469494558756) (lf 892973) (lf 892973)) (lf 126452897726504)) (node (node (lf 999903581619609750) (lf 1117018059967332404) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8412670170696942895236) (lf 5903588682303826657288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905573990584) (lf 118760409858116) (lf 136905573990584) (lf 136905573990584)) (lf 102263910383674))) (node (node (node (lf 4630814725) (lf 954848888547082268) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 9150611991234194735176) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 828750301761896460) (lf 119311307415701) (lf 119311307415701)) (lf 3424567)) (node (node (lf 1695879) (lf 102261695397928) (lf 1695879) (lf 1695879)) (node (lf 837769598262853778) (lf 1103463281961631756) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101321433) (lf 91269531746326) (lf 15101321433) (lf 15101321433)) (lf 3424633)) (node (node (lf 14564139157) (lf 8486511174787770613804) (lf 14564139157) (lf 14564139157)) (node (lf 864796144299327646) (lf 134702523777060) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 974947) (lf 891813892429758502) (lf 974947) (lf 974947)) (lf 94563771711499)) (node (node (lf 123708011454621) (lf 8486457137089800208438) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177349128326) (lf 82472499068936) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3350935) (lf 13422878792))) (node (node (node (lf 581639) (lf 864776896133988380) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 125358553464916) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 828759097855049740) (lf 53332287348821) (lf 53332287348821)) (lf 3293511)) (node (node (lf 11879456905) (lf 7114244136) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 1103469879568367636) (lf 101717107859607) (lf 101717107859607)) (node (lf 13134604257418382426180) (lf 122055857782806) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 9060401163)) (node (node (lf 15944730714125) (lf 1026920777309929524) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118368) (lf 134702523826218) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2023603) (lf 118758665027626) (lf 2023603) (lf 2023603)) (lf 9060401204)) (node (node (lf 15235113123) (lf 900822187169611834) (lf 15235113123) (lf 15235113123)) (node (lf 14564270217) (lf 7231871349203642138632) (lf 14564270217) (lf 14564270217)) (lf 3260687) (lf 123154362794070)))) (node (node (node (node (lf 155659) (lf 15301927012) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1116998268757917760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 107761266884616) (lf 13893198023) (lf 13893198023)) (lf 3211553)) (node (node (lf 1663115) (lf 8412724189696705167388) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 9150621011627589025888) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 7010483405318030360596) (lf 16711950553) (lf 16711950553)) (lf 3490145)) (node (node (lf 117108525670547) (lf 1116987273641361452) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957909034) (lf 1103489670912180246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1071983720075411622) (lf 107762877497376) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 94560953106443)) (node (node (lf 2080595991) (lf 1117009263874179124) (lf 2080595991) (lf 2080595991)) (node (lf 6778593349) (lf 1103500669249847366) (lf 6778593349) (lf 6778593349)) (node (lf 16712130791) (lf 8191246185913173721150) (lf 16712130791) (lf 16712130791)) (lf 1008906381418037302))) (node (node (node (lf 1597579) (lf 1026906483658653724) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 954873079279550536) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 7231799293808627335180) (lf 14295916691) (lf 14295916691)) (lf 3457325)) (node (node (lf 385055) (lf 5771788328) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 1103472077786349576) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911)) (lf 3506539)) (node (node (lf 14563860629) (lf 8265042159511796252716) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244535) (lf 1103473178908606496) (lf 35738356244535) (lf 35738356244535)) (node (lf 1957999) (lf 7969786163542802956324) (lf 1957999) (lf 1957999)) (lf 1105960)) (node (node (lf 53330676293649) (lf 868404) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630151028807) (lf 7969624018563054534664) (lf 56630151028807) (lf 56630151028807)) (node (lf 208915397509228) (lf 118760544075846) (lf 208915397509228) (lf 208915397509228)) (lf 12483387450))) (node (node (node (lf 13221568645) (lf 1035913683047710748) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 136352864600136) (lf 26941055082509) (lf 26941055082509)) (node (lf 9002984002601856041108) (lf 7969714092754625363980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3440955)) (node (node (lf 7600842271574581133446) (lf 12885426216) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461588500) (lf 1103472078054785036) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272225) (lf 972878684648833046) (lf 15101272225) (lf 15101272225)) (lf 3539321)) (node (node (lf 14564139145) (lf 8486529189186280128556) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 882795695173042212) (lf 1581121) (lf 1581121)) (node (lf 1007699) (lf 7969885243834116915238) (lf 1007699) (lf 1007699)) (lf 1035922481355735084)) (node (node (lf 1335331) (lf 1008906378532274230) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 972852292208508936) (lf 48933166964745) (lf 48933166964745)) (lf 3211529) (lf 1008922873824018516))) (node (node (node (lf 1630343) (lf 7822320292945868685340) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769431) (lf 107761535320076) (lf 66526963769431) (lf 66526963769431)) (lf 3391821)) (node (node (lf 1450129) (lf 123152416636968) (lf 1450129) (lf 1450129)) (node (lf 105015642742935) (lf 1103478675661520916) (lf 105015642742935) (lf 105015642742935)) (node (lf 13134604257418382180388) (lf 882793492458504218) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 85771235524636)) (node (node (lf 1279038238836817932) (lf 1008908577555300404) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 16443113520) (lf 1597507) (lf 1597507)) (node (lf 1108019663920054450) (lf 12349472816) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 7113965579)) (node (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263322349706) (lf 91268592222216) (lf 113263322349706) (lf 113263322349706)) (lf 3195157) (lf 126452897726550)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495776267) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 9150593972437638709312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 108860778528776) (lf 16040714439) (lf 16040714439)) (lf 3260711)) (node (node (lf 80999653353768227677749252) (lf 9150611967044938924060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 136354475212896) (lf 12819226795) (lf 12819226795)) (node (lf 14967087307) (lf 90169885884436) (lf 14967087307) (lf 14967087307)) (lf 3424613)) (node (node (lf 954848892909928580) (lf 8264961094718503436332) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466222637234) (lf 16442900502) (lf 104466222637234) (lf 104466222637234)) (node (lf 109412288176133265261609002) (lf 6272640672762163413028) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 100064886702120)) (node (node (lf 6375596055) (lf 126450683002932) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 1103503968053215306) (lf 125907571876035) (lf 125907571876035)) (node (lf 1693419988264583256) (lf 118760007204926) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 12214919222))) (node (node (node (lf 7158066364012550996100) (lf 774704901304713244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 1026930672914841672) (lf 102815948431523) (lf 102815948431523)) (node (lf 46734814781461) (lf 101164465209356) (lf 46734814781461) (lf 46734814781461)) (lf 3375413)) (node (node (lf 1302673) (lf 900819985864507432) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 1103486371437723656) (lf 3691421747) (lf 3691421747)) (node (lf 123160269275294) (lf 122055723565076) (lf 123160269275294) (lf 123160269275294)) (lf 3309935)) (node (node (lf 12416376969) (lf 9150539918246993887276) (lf 12416376969) (lf 12416376969)) (node (lf 106115691405495) (lf 1103489671583268896) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040911055) (lf 107763145932836) (lf 16040911055) (lf 16040911055)) (lf 819749699241558060)) (node (node (lf 106113677910173) (lf 7379562420672666271798) (lf 106113677910173) (lf 106113677910173)) (node (lf 98530627489893313900199942) (lf 828743704423596040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941725) (lf 130855440597066) (lf 1941725) (lf 1941725)) (lf 12886007872))) (node (node (node (lf 11074183301) (lf 8412535038512355262492) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 1117009263874195540) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232775720983) (lf 7969732107153134878732) (lf 52232775720983) (lf 52232775720983)) (lf 3408193)) (node (node (lf 2214731785) (lf 13422362664) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 1103489670241091596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 7969849206241004863510) (lf 7181475939) (lf 7181475939)) (lf 3391869)) (node (node (lf 972878684649324680) (lf 1035922479409578028) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691421881) (lf 1103503965503078436) (lf 106115691421881) (lf 106115691421881)) (node (lf 679987) (lf 122056931524646) (lf 679987) (lf 679987)) (lf 1116987274916986924)) (node (node (lf 11208532131) (lf 1008906379203444790) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 7453205256490795139080) (lf 13490512069) (lf 13490512069)) (lf 3326217) (lf 1035944471588290644))) (node (node (node (lf 9740205138888510980100) (lf 954848888681562140) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 15033172054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426865737) (lf 130851279847436) (lf 66526426865737) (lf 66526426865737)) (lf 3391829)) (node (node (lf 1812127763) (lf 15301640232) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1103490770289606676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003074083391570215076) (lf 792723697592205338) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 954848891969896476)) (node (node (lf 121506572181645) (lf 12885426228) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 134703463465030) (lf 13356277955) (lf 13356277955)) (node (lf 958549) (lf 999906881764573252) (lf 958549) (lf 958549)) (lf 1105972)) (node (node (lf 125905692565667) (lf 1008908578226700346) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495254454881517580) (lf 7231916385199915925512) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 3227927) (lf 1106006)))) (node (node (node (node (lf 1335429) (lf 1138794) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 126456722931776) (lf 26940786663461) (lf 26940786663461)) (node (lf 1843401) (lf 130851011411976) (lf 1843401) (lf 1843401)) (lf 3522857)) (node (node (lf 774698310208405636) (lf 10469851164) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (node (lf 14765670602) (lf 7305703368091958116372) (lf 14765670602) (lf 14765670602)) (lf 3359079)) (node (node (lf 10256777044239291965446) (lf 100067101294636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559227) (lf 93466340442138) (lf 12953559227) (lf 12953559227)) (node (lf 893035) (lf 91270471270436) (lf 893035) (lf 893035)) (lf 9060401192)) (node (node (lf 14966595743) (lf 1035951066443415604) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 1103512765085892696) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905775325369) (lf 7969885260326791331908) (lf 136905775325369) (lf 136905775325369)) (lf 954865381221548043))) (node (node (node (lf 4630585349) (lf 8412490002516081475612) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654346) (lf 8486511190180933402696) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12544308434414017740820) (lf 909804095509053452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3506485)) (node (node (lf 1433739) (lf 12214255656) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 1103500665089097736) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401457315872) (lf 6272631657866327261206) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506547)) (node (node (lf 12416458901) (lf 94565114232876) (lf 12416458901) (lf 12416458901)) (node (lf 106115691372703) (lf 1103503965234642976) (lf 106115691372703) (lf 106115691372703)) (node (lf 1958065) (lf 828759099599880230) (lf 1958065) (lf 1958065)) (lf 900814492534374444)) (node (node (lf 10805813393) (lf 109963377180726) (lf 10805813393) (lf 10805813393)) (node (lf 927851487757353094) (lf 8191020976244990836744) (lf 927851487757353094) (lf 927851487757353094)) (lf 3195139) (lf 1008916276754251848))) (node (node (node (lf 1105927) (lf 8486340029205837201436) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 9150593983432754987092) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 828755799320117260) (lf 52232641372183) (lf 52232641372183)) (lf 3547567)) (node (node (lf 10805715085) (lf 116555346772008) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 16442818572) (lf 101717107957911) (lf 101717107957911)) (node (lf 15369789603) (lf 8191246163922941165590) (lf 15369789603) (lf 15369789603)) (lf 3506557)) (node (node (lf 10404098780955983101962) (lf 136350985551916) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691323553) (lf 134702523793446) (lf 106115691323553) (lf 106115691323553)) (node (lf 2007251) (lf 909828291207708714) (lf 2007251) (lf 2007251)) (lf 105557411659787)) (node (node (lf 11476983971) (lf 126456051843126) (lf 11476983971) (lf 11476983971)) (node (lf 13490512009) (lf 7453223270889304653832) (lf 13490512009) (lf 13490512009)) (lf 3293453) (lf 1117009265149542484))) (node (node (node (lf 900799099506311300) (lf 9150539909450900865052) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 15301640278) (lf 7449485359) (lf 7449485359)) (node (lf 12691900403601495457864) (lf 765693303332225044) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3539285)) (node (node (lf 12013723795) (lf 868392) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 1103512760522489876) (lf 12953526455) (lf 12953526455)) (node (lf 13208400242012121219142) (lf 13288128538) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 1026906483658555403)) (node (node (lf 990895282853224588) (lf 1026930672914726964) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13624729795) (lf 134706147819630) (lf 13624729795) (lf 13624729795)) (node (lf 2007253) (lf 13289062470) (lf 2007253) (lf 2007253)) (lf 954863185621057590)) (node (node (lf 125355399856260) (lf 125356808634426) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 882806691161735176) (lf 7449731147) (lf 7449731147)) (lf 3195163) (lf 123154631311456))))) (node (node (node (node (node (lf 155653) (lf 125353654567012) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 954868679890862144) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695943) (lf 7305793433487435923464) (lf 1695943) (lf 1695943)) (lf 3490077)) (node (node (lf 614411) (lf 85769021210652) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1026943867457142880) (lf 7449468967) (lf 7449468967)) (node (lf 14564368585) (lf 972858889278275604) (lf 14564368585) (lf 14564368585)) (lf 3342687)) (node (node (lf 10182981046450943836164) (lf 1008900880973856812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 1103475377260806166) (lf 1531963) (lf 1531963)) (node (lf 131407143297191) (lf 96767761055776) (lf 131407143297191) (lf 131407143297191)) (lf 10470088732)) (node (node (lf 2214846487) (lf 1008922871206674484) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1103500669115629636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7986798679) (lf 15973417070) (lf 7986798679) (lf 7986798679)) (lf 1008906378532012039))) (node (node (node (lf 1597575) (lf 85765396955164) (lf 1597575) (lf 1597575)) (node (lf 1333088032240467976) (lf 8265096218100487585864) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5839167571) (lf 7969660049559096819724) (lf 5839167571) (lf 5839167571)) (lf 3375405)) (node (node (lf 253963) (lf 94565113888808) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 1103463281693196296) (lf 11879702701) (lf 11879702701)) (node (lf 15101305045) (lf 104463537258516) (lf 15101305045) (lf 15101305045)) (lf 3391851)) (node (node (lf 10805764245) (lf 105564659515436) (lf 10805764245) (lf 10805764245)) (node (lf 12684992669) (lf 134704670638106) (lf 12684992669) (lf 12684992669)) (node (lf 1941733) (lf 828759099465662500) (lf 1941733) (lf 1941733)) (lf 9329000488)) (node (node (lf 1318945) (lf 15301640244) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 7231754255613330292744) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007723) (lf 122058944790596) (lf 1007723) (lf 1007723)) (lf 1116994970222805003))) (node (node (node (lf 9463472261) (lf 85767678754844) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 125357748158536) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 7010483400919983849484) (lf 121510330671253) (lf 121510330671253)) (lf 3522871)) (node (node (lf 1433759) (lf 1116994970222805032) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703204) (lf 134699569856524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101321377) (lf 828755799991205910) (lf 15101321377) (lf 15101321377)) (lf 3449251)) (node (node (lf 12416458889) (lf 1008900881645305900) (lf 12416458889) (lf 12416458889)) (node (lf 864796144299262110) (lf 101166076616740) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 974931) (lf 972878685722574886) (lf 974931) (lf 974931)) (lf 1008900880973791243)) (node (node (lf 12953329809) (lf 954863183674900534) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 720650709317664776) (lf 1646665) (lf 1646665)) (lf 3449251) (lf 13422362635))) (node (node (node (lf 1122439) (lf 8486367050803601473564) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 1035944469642133588) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106603593) (lf 7969786150348663422988) (lf 48934106603593) (lf 48934106603593)) (lf 3342663)) (node (node (lf 1187977) (lf 136347495612456) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 1103472078591655956) (lf 135802102669479) (lf 135802102669479)) (node (lf 13134604257418382426148) (lf 765699900402040858) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 85770966990876)) (node (node (lf 18143888187405) (lf 1116992771199516724) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305052832) (lf 1103489672254357546) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1859795) (lf 882806693846089776) (lf 1859795) (lf 1859795)) (lf 5771788299)) (node (node (lf 8338730055520019054755) (lf 109963645616186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972888033719779464) (lf 7305658325498614562824) (lf 972888033719779464) (lf 972888033719779464)) (lf 3293455) (lf 123151745466379)))) (node (node (node (node (lf 548875) (lf 15301640203) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 12885606464) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 7453376393276635529224) (lf 14966972619) (lf 14966972619)) (lf 3244321)) (node (node (lf 1155085) (lf 1008892085552283676) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 126458870415456) (lf 12819243183) (lf 12819243183)) (node (lf 16711885001) (lf 7231844334202947633172) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 14295474325) (lf 11543150636) (lf 14295474325) (lf 14295474325)) (node (lf 11585104749883086422042) (lf 1103490770423824406) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1108012517094375590) (lf 108862389141536) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 94567328481320)) (node (node (lf 4228112411) (lf 14227767348) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 1103503967784779846) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712130743) (lf 108864402407486) (lf 16712130743) (lf 16712130743)) (lf 1035927978913873974))) (node (node (node (lf 1335443) (lf 85769020833820) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 9150539933640156676168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728707) (lf 738667307118837772) (lf 1728707) (lf 1728707)) (lf 3506477)) (node (node (lf 81605370723245044590002182) (lf 123151745187880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 1103473177297993736) (lf 12953460881) (lf 12953460881)) (node (lf 12913153249393488019486) (lf 7969885233938512265236) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3539307)) (node (node (lf 10805764233) (lf 900814490588217388) (lf 10805764233) (lf 10805764233)) (node (lf 35738356211759) (lf 1103475377931894816) (lf 35738356211759) (lf 35738356211759)) (node (lf 61030076833871) (lf 96768029491236) (lf 61030076833871) (lf 61030076833871)) (lf 327691)) (node (node (lf 10625612834976808796176) (lf 16643981364) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 76974940848136) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007277) (lf 122059079008326) (lf 2007277) (lf 2007277)) (lf 954868679756480523))) (node (node (node (lf 10000375941) (lf 1116978477548339228) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 1008922871206690900) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002017000365523092) (lf 6125057699778824273932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3506491)) (node (node (lf 1140957193) (lf 954873077803057192) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1103473177566429196) (lf 1499191) (lf 1499191)) (node (lf 1013431976714764448) (lf 999900282413105174) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3187075)) (node (node (lf 828750302433935496) (lf 1026915280154820652) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 175926223028272) (lf 1103490771363348516) (lf 175926223028272) (lf 175926223028272)) (node (lf 1007667) (lf 108862791794726) (lf 1007667) (lf 1007667)) (lf 94565113888779)) (node (node (lf 2617548835) (lf 12214517814) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 9127018504) (lf 48933166948361) (lf 48933166948361)) (lf 3227913) (lf 1008922874092453972))) (node (node (node (lf 1122313) (lf 900805693153017884) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 1026943867054456918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882121) (lf 108861046964236) (lf 66526426882121) (lf 66526426882121)) (lf 3457357)) (node (node (lf 1204243) (lf 1117015860944044072) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 134702523645972) (lf 135802505322647) (lf 135802505322647)) (node (lf 1099008066820260036) (lf 891800691847462938) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 819740903148535836)) (node (node (lf 1279039888305586188) (lf 102261695397940) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 134702926594110) (lf 4765294659) (lf 4765294659)) (node (lf 2007157) (lf 108863462883376) (lf 2007157) (lf 2007157)) (lf 9329000500)) (node (node (lf 55528894308389) (lf 102261695627322) (lf 55528894308389) (lf 55528894308389)) (node (lf 5033730061) (lf 7453250292487068925960) (lf 5033730061) (lf 5033730061)) (lf 3227925) (lf 9329000534)))) (node (node (node (node (lf 1106053) (lf 136348770959466) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 123158187999296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 8191327221019652587528) (lf 16040845519) (lf 16040845519)) (lf 3309863)) (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (node (lf 122060556353738) (lf 7305658332095684329492) (lf 122060556353738) (lf 122060556353738)) (lf 3457381)) (node (node (lf 10256632915856606773254) (lf 8412535047308448284716) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466222637226) (lf 134700912082970) (lf 104466222637226) (lf 104466222637226)) (node (lf 109412288167125515646877738) (lf 828753601907441700) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 105557411561483)) (node (node (lf 6375858207) (lf 136347495612468) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 16443326538) (lf 125908377182403) (lf 125908377182403)) (node (lf 206716307161204) (lf 8781623061066245931070) (lf 206716307161204) (lf 206716307161204)) (lf 12214255627))) (node (node (node (lf 872488965) (lf 7379472334386467536924) (lf 872488965) (lf 872488965)) (node (lf 102816082649251) (lf 109958277021768) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933972254741) (lf 855760899175301132) (lf 48933972254741) (lf 48933972254741)) (lf 3391797)) (node (node (lf 1433745) (lf 1008906378532012072) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 1103489669972656136) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 7305631311597431685142) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 14563860617) (lf 116559775957036) (lf 14563860617) (lf 14563860617)) (node (lf 106115691405487) (lf 1103490771094913056) (lf 106115691405487) (lf 106115691405487)) (node (lf 16040911023) (lf 108862657576996) (lf 16040911023) (lf 16040911023)) (lf 819749693805658123)) (node (node (lf 12953329823) (lf 900819986804178998) (lf 12953329823) (lf 12953329823)) (node (lf 98531217785703672605851654) (lf 7231790284410349322248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941693) (lf 122060286967896) (lf 1941693) (lf 1941693)) (lf 12885426187))) (node (node (node (lf 13221666949) (lf 819740901202378780) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 14227783764) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48934106488855) (lf 90169349013516) (lf 48934106488855) (lf 48934106488855)) (lf 3440961)) (node (node (lf 3288473609) (lf 116554004594728) (lf 3288473609) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 1103500665357533196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 8191210135125922136086) (lf 7181492323) (lf 7181492323)) (lf 3416479)) (node (node (lf 972878685320429704) (lf 126455380754476) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691421873) (lf 16443015204) (lf 106115691421873) (lf 106115691421873)) (node (lf 111830139851395718072385586) (lf 828759099868315690) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 11543085067)) (node (node (lf 11476967587) (lf 9150593966940080570422) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 87970057289736) (lf 119310502125765) (lf 119310502125765)) (lf 3178765) (lf 116555346771979))) (node (node (node (lf 9740205152082650513412) (lf 8412670146501176623132) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 1035953265466703958) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 7305586274501646270484) (lf 66526963769417) (lf 66526963769417)) (lf 3424597)) (node (node (lf 10134659219) (lf 126450951569448) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1103500665894404116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1099008066820014244) (lf 101166478606362) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 954848892238331932)) (node (node (lf 846764701413179532) (lf 954873077803057204) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624713411) (lf 134704671424600) (lf 13624713411) (lf 13624713411)) (node (lf 958517) (lf 13154844740) (lf 958517) (lf 958517)) (lf 425995)) (node (node (lf 125905692565637) (lf 9150593969139103825978) (lf 125905692565637) (lf 125905692565637)) (node (lf 182526178525196) (lf 7453277314084833198088) (lf 182526178525196) (lf 182526178525196)) (lf 3277079) (lf 704523)))) (node (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 1116998268758081600) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646737) (lf 6272559594774731063308) (lf 1646737) (lf 1646737)) (lf 3162411)) (node (node (lf 774704907479523466) (lf 136349911810076) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1450033) (lf 15435907174) (lf 1450033) (lf 1450033)) (node (lf 14899888330) (lf 7969786154746709934100) (lf 14899888330) (lf 14899888330)) (lf 3408231)) (node (node (lf 10671546515) (lf 8412553061706957799468) (lf 10671546515) (lf 10671546515)) (node (lf 12685107373) (lf 134701583253530) (lf 12685107373) (lf 12685107373)) (node (lf 7315742765) (lf 828755800930730020) (lf 7315742765) (lf 7315742765)) (lf 123154362794024)) (node (node (lf 12819095703) (lf 1117015860944044084) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276696404162) (lf 16443490398) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136905708437720) (lf 8191246189211708604484) (lf 136905708437720) (lf 136905708437720)) (lf 102260353220619))) (node (node (node (lf 1409392645) (lf 774704904928591900) (lf 1409392645) (lf 1409392645)) (node (lf 837764100167843978) (lf 9150593976835685220424) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12544308436063486509076) (lf 972854491231764492) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3522869)) (node (node (lf 1695883) (lf 102260353220648) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 1103503963624030216) (lf 12282388627) (lf 12282388627)) (node (lf 193520556818464) (lf 90170020102166) (lf 193520556818464) (lf 193520556818464)) (lf 3252619)) (node (node (lf 14563942549) (lf 1116987273641639980) (lf 14563942549) (lf 14563942549)) (node (lf 105015911309487) (lf 16442982432) (lf 105015911309487) (lf 105015911309487)) (node (lf 1941681) (lf 7305703377987562766374) (lf 1941681) (lf 1941681)) (lf 954857684640038923)) (node (node (lf 12953329821) (lf 954863182332723254) (lf 12953329821) (lf 12953329821)) (node (lf 8486430125394151096454) (lf 81372987424776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3260675) (lf 1008916274136809483))) (node (node (node (lf 73735) (lf 837755299711893532) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 7010528436916257636364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162439)) (node (node (lf 11879456909) (lf 1117009263874179112) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1103512759985618956) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007331) (lf 108861718052886) (lf 15504007331) (lf 15504007331)) (lf 3539325)) (node (node (lf 1286173) (lf 900819985864507444) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 1103490771497566246) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007219) (lf 12349423658) (lf 2007219) (lf 2007219)) (lf 109960223064116)) (node (node (lf 12013854883) (lf 12214681654) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 7969732104954111623176) (lf 14564270277) (lf 14564270277)) (lf 3162383) (lf 14228185172))) (node (node (node (lf 1138699) (lf 116558702215196) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 15435874390) (lf 3154468903) (lf 3154468903)) (node (lf 123709622493385) (lf 101165002080276) (lf 123709622493385) (lf 123709622493385)) (lf 3424599)) (node (node (lf 14161207443) (lf 16643981352) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 134700240945174) (lf 136902151184567) (lf 136902151184567)) (node (lf 13208400242012121219110) (lf 14496235546) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85769020735499)) (node (node (lf 990895282651824268) (lf 1035937872303685684) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14161600707) (lf 1103490773108179006) (lf 14161600707) (lf 14161600707)) (node (lf 2023543) (lf 13557497930) (lf 2023543) (lf 2023543)) (lf 954863182198259723)) (node (node (lf 1026915284114751620) (lf 126456320278586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 891813890416492552) (lf 6375989319) (lf 6375989319)) (lf 3244315) (lf 1117015862219309152))))) (node (node (node (node (node (lf 286725) (lf 1117018059967332363) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 954868681233039424) (lf 56628540153895) (lf 56628540153895)) (node (lf 1827023) (lf 7453367386077380771848) (lf 1827023) (lf 1827023)) (lf 3522845)) (node (node (lf 1155211) (lf 1116978477548617756) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 9150612004428334268512) (lf 7449600047) (lf 7449600047)) (node (lf 16711885013) (lf 6272613642368306118676) (lf 16711885013) (lf 16711885013)) (lf 3408225)) (node (node (lf 10537312403) (lf 1035922479140732972) (lf 10537312403) (lf 10537312403)) (node (lf 34638576115739) (lf 134702523662358) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108016365720846534) (lf 12349341728) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 10469212171)) (node (node (lf 4228128799) (lf 1026937269984591924) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 16443277380) (lf 1613893) (lf 1613893)) (node (lf 7986798647) (lf 107764890763326) (lf 7986798647) (lf 7986798647)) (lf 1008906381149601846))) (node (node (node (lf 1204363) (lf 85767678656540) (lf 1204363) (lf 1204363)) (node (lf 1333091880732491784) (lf 8412670170690432434248) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1745107) (lf 81373255860236) (lf 1745107) (lf 1745107)) (lf 3391789)) (node (node (lf 385035) (lf 1116987273641295912) (lf 385035) (lf 385035)) (node (lf 106114751766673) (lf 1103464381204840456) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101304989) (lf 7305793440084505690132) (lf 15101304989) (lf 15101304989)) (lf 3441003)) (node (node (lf 10134659209) (lf 7822320301741961707564) (lf 10134659209) (lf 10134659209)) (node (lf 864795044787617948) (lf 2007066) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1941677) (lf 7010555471708161441828) (lf 1941677) (lf 1941677)) (lf 136347495235595)) (node (node (lf 53330676293663) (lf 15435874356) (lf 53330676293663) (lf 53330676293663)) (node (lf 1026937276696404100) (lf 7305541231908302716936) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007675) (lf 111063962566726) (lf 1007675) (lf 1007675)) (lf 12483354682))) (node (node (node (lf 10000343173) (lf 1008892084880834588) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 126457259802696) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 7231844329804901122060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3359035)) (node (node (lf 1695903) (lf 12482723880) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703188) (lf 1103469879031496716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305049) (lf 7231916392896497319958) (lf 15101305049) (lf 15101305049)) (lf 3473785)) (node (node (lf 14563942537) (lf 9150593961442522431532) (lf 14563942537) (lf 14563942537)) (node (lf 864796144030826654) (lf 1103486373316771876) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 974899) (lf 12349390886) (lf 974899) (lf 974899)) (lf 1008900883859898412)) (node (node (lf 15101075617) (lf 9150539923744552026166) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964805) (lf 891787497707880456) (lf 48933166964805) (lf 48933166964805)) (lf 3547567) (lf 116557292945492))) (node (node (node (lf 1237127) (lf 864776897476165660) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 126458065109076) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882133) (lf 96766418878476) (lf 66526426882133) (lf 66526426882133)) (lf 3457353)) (node (node (lf 11879587985) (lf 704552) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 1103473178103300116) (lf 105015642841255) (lf 105015642841255)) (node (lf 13134604253569890156580) (lf 101165807435802) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 85771235426332)) (node (node (lf 1279039888305635348) (lf 12214255668) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 869299194036617376) (lf 1103500667370799146) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859763) (lf 891813893100847152) (lf 1859763) (lf 1859763)) (lf 125351036878859)) (node (node (lf 1351717) (lf 954865382698156090) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 7453232278088559411208) (lf 1663051) (lf 1663051)) (lf 3326223) (lf 123154631229526)))) (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 8486511185782886891584) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 7969885227341442498568) (lf 16040714443) (lf 16040714443)) (lf 3162407)) (node (node (lf 24740957921293) (lf 123155772080156) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040468655) (lf 1117015860944126048) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867454554312) (lf 7305631310497920057364) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3539297)) (node (node (lf 14295408773) (lf 7379517379178834346028) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276715) (lf 1103500666028621846) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108016365720617126) (lf 118757993938976) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 9060122664)) (node (node (lf 6375596059) (lf 123151745466420) (lf 6375596059) (lf 6375596059)) (node (lf 6778691653) (lf 16443293766) (lf 6778691653) (lf 6778691653)) (node (lf 16577781943) (lf 7969903271426765963326) (lf 16577781943) (lf 16577781943)) (lf 100064887128118))) (node (node (node (lf 1597587) (lf 1116978477548240924) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 116561655005256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728659) (lf 747674506507796492) (lf 1728659) (lf 1728659)) (lf 3522861)) (node (node (lf 1187979) (lf 136347495333928) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 1103475376321282056) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101321423) (lf 108861583835156) (lf 15101321423) (lf 15101321423)) (lf 3162479)) (node (node (lf 12416458903) (lf 8412670155297269645356) (lf 12416458903) (lf 12416458903)) (node (lf 34638576148527) (lf 134702523744288) (lf 34638576148527) (lf 34638576148527)) (node (lf 1648378493627121710) (lf 882806693040783396) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 94561490010123)) (node (node (lf 10625756950164884652048) (lf 8264979114614571089974) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 5534689829625983565832) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007261) (lf 130855172161606) (lf 2007261) (lf 2007261)) (lf 105562176667712))) (node (node (node (lf 11074117765) (lf 10469408796) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 1026937269984608340) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834291348) (lf 828752500785184780) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3522875)) (node (node (lf 2214731789) (lf 1008916274136809512) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 134702523580428) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 12349259798) (lf 1859683) (lf 1859683)) (lf 3219847)) (node (node (lf 972865490509791368) (lf 9150611975841031946284) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 175926223028256) (lf 1103492970386636836) (lf 175926223028256) (lf 175926223028256)) (node (lf 811091) (lf 111061815083046) (lf 811091) (lf 811091)) (lf 94567328989228)) (node (node (lf 2885984291) (lf 8412724203990356328502) (lf 2885984291) (lf 2885984291)) (node (lf 1477229061188665412) (lf 7231844327605877866504) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 3260681) (lf 1026937272333533268))) (node (node (node (lf 40134926016521) (lf 8486403079600620503068) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488486540) (lf 123152416637014) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287332425) (lf 111060070252556) (lf 53332287332425) (lf 53332287332425)) (lf 3490125)) (node (node (lf 1543675923) (lf 15033172008) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1103486372243030036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1099008066820260004) (lf 972865486348091418) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 819740903416971292)) (node (node (lf 103914654638221) (lf 12482723892) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 134703329247300) (lf 5033730115) (lf 5033730115)) (node (lf 991349) (lf 118759067680816) (lf 991349) (lf 991349)) (lf 136347495333899)) (node (node (lf 29140078338053) (lf 1116994970223034426) (lf 29140078338053) (lf 29140078338053)) (node (lf 182526178574404) (lf 93467615510536) (lf 182526178574404) (lf 182526178574404)) (lf 3162391) (lf 136348502523990)))) (node (node (node (node (lf 1138821) (lf 1106026) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 1026926275271098432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695945) (lf 118756383326216) (lf 1695945) (lf 1695945)) (lf 3408169)) (node (node (lf 95118293049477) (lf 1035913683316555804) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 1117018059967381604) (lf 12819226791) (lf 12819226791)) (node (lf 14899970258) (lf 7969741118750436147220) (lf 14899970258) (lf 14899970258)) (lf 3506533)) (node (node (lf 10256777031044682629126) (lf 8486322023603420708908) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103366643826858) (lf 134701180551194) (lf 103366643826858) (lf 103366643826858)) (node (lf 1941613) (lf 7305658340891777351716) (lf 1941613) (lf 1941613)) (lf 109960223064104)) (node (node (lf 10805829783) (lf 704564) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 1103512764146368586) (lf 125908377215173) (lf 125908377215173)) (node (lf 1693419988264583256) (lf 122058542137406) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 12214951990))) (node (node (node (lf 1409359877) (lf 7822194192156302082076) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 1117002666804428872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308436063486623812) (lf 882782497342177292) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3424565)) (node (node (lf 1695889) (lf 1035927976698888232) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 1103490769484300296) (lf 3959873587) (lf 3959873587)) (node (lf 53332690018337) (lf 87970996813846) (lf 53332690018337) (lf 53332690018337)) (lf 3359091)) (node (node (lf 14564139159) (lf 1008900880974135340) (lf 14564139159) (lf 14564139159)) (node (lf 106115691405471) (lf 1103492970118201376) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407076245678) (lf 118758262374436) (lf 131407076245678) (lf 131407076245678)) (lf 819749699509993516)) (node (node (lf 15100813471) (lf 8265042165009354391606) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 7305577260705321746440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1810621) (lf 130856380121176) (lf 1810621) (lf 1810621)) (lf 954873081225707592))) (node (node (node (lf 13221798021) (lf 9150404801462079504412) (lf 13221798021) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 8412724220483030745172) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232641470487) (lf 6272640659568023879692) (lf 52232641470487) (lf 52232641470487)) (lf 3506497)) (node (node (lf 3288604689) (lf 1008922871206674472) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 972854493581082636) (lf 105015777091763) (lf 105015777091763)) (node (lf 15504023779) (lf 104463671476246) (lf 15504023779) (lf 15504023779)) (lf 3441021)) (node (node (lf 972878685320413320) (lf 1116987273641803820) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691389105) (lf 11006861348) (lf 106115691389105) (lf 106115691389105)) (node (lf 2023669) (lf 7969786166841337839658) (lf 2023669) (lf 2023669)) (lf 11543863340)) (node (node (lf 12013838499) (lf 123157516910646) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 828752500516749320) (lf 110514274869385) (lf 110514274869385)) (lf 3195149) (lf 116557561544788))) (node (node (node (lf 13490004101) (lf 8486457122796149047324) (lf 13490004101) (lf 13490004101)) (node (lf 3288719399) (lf 125351439925334) (lf 3288719399) (lf 3288719399)) (node (lf 103972048137830297584173128) (lf 7969669061156398088212) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3473749)) (node (node (lf 12013707411) (lf 15435874344) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1103503964429336596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 1507354) (lf 1892455) (lf 1892455)) (lf 85770967367708)) (node (node (lf 990879889489035404) (lf 109956934729780) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161584323) (lf 134705074077790) (lf 14161584323) (lf 14161584323)) (node (lf 2040053) (lf 972886383511928902) (lf 2040053) (lf 2040053)) (lf 864791188308672523)) (node (node (lf 94569074278532) (lf 123157785346106) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 7969786148149640167432) (lf 5302214727) (lf 5302214727)) (lf 3293463) (lf 1035951068658057312)))) (node (node (node (node (lf 1138823) (lf 16643981323) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 12885770304) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843345) (lf 828743704692031500) (lf 1843345) (lf 1843345)) (lf 3195179)) (node (node (lf 774704907278172292) (lf 94561490010152) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605737) (lf 136354877866086) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843421) (lf 96766955749396) (lf 1843421) (lf 1843421)) (lf 3457383)) (node (node (lf 12282159251) (lf 837764095804915756) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 16443179034) (lf 12685107357) (lf 12685107357)) (node (lf 893029) (lf 7010528450110397169700) (lf 893029) (lf 893029)) (lf 125353386082344)) (node (node (lf 14966579351) (lf 15033172020) (lf 14966579351) (lf 14966579351)) (node (lf 954873085387358340) (lf 16443621486) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905708437688) (lf 108864805060676) (lf 136905708437688) (lf 136905708437688)) (lf 1026922976333217803))) (node (node (node (lf 2483200005) (lf 9150359765465805717532) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 123158724870216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311307530437) (lf 9395453964) (lf 119311307530437) (lf 119311307530437)) (lf 3359031)) (node (node (lf 1302663) (lf 1008908577555300392) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 16442785800) (lf 12550824099) (lf 12550824099)) (node (lf 193520556769312) (lf 7305658333195195957270) (lf 193520556769312) (lf 193520556769312)) (lf 3375481)) (node (node (lf 12416360585) (lf 11543429164) (lf 12416360585) (lf 12416360585)) (node (lf 105015911309471) (lf 1103473179177041956) (lf 105015911309471) (lf 105015911309471)) (node (lf 15973843120) (lf 7969786164642314584102) (lf 15973843120) (lf 15973843120)) (lf 954857688331354156)) (node (node (lf 15100813469) (lf 8265096208204882935862) (lf 15100813469) (lf 15100813469)) (node (lf 1035937878814244998) (lf 7305586267904576503816) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3285391) (lf 1026930675263766600))) (node (node (node (lf 188423) (lf 9150422815860589019164) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 1026937270387376212) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 7969759128750899150860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227975)) (node (node (lf 1187981) (lf 14227767336) (lf 1187981) (lf 1187981)) (node (lf 105015777091735) (lf 1103464382010146836) (lf 105015777091735) (lf 105015777091735)) (node (lf 1876069) (lf 118757322850326) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 18143888236565) (lf 100061329932340) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 1103500667102363686) (lf 106115288670369) (lf 106115288670369)) (node (lf 2023651) (lf 7969849217236121141290) (lf 2023651) (lf 2023651)) (lf 109955995041803)) (node (node (lf 15235080355) (lf 136351656640566) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 90169080578056) (lf 13490495625) (lf 13490495625)) (lf 3211535) (lf 14227767307))) (node (node (node (lf 106507) (lf 1008892084881113116) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 868438) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 855765297221812244) (lf 136904298930389) (lf 136904298930389)) (lf 3178841)) (node (node (lf 945853788350218387) (lf 837764092583641132) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16711622839) (lf 1103469879702585366) (lf 16711622839) (lf 16711622839)) (node (lf 13208400238163494748198) (lf 90170691190816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1116978478555529244)) (node (node (lf 8117414157133615890572) (lf 1117002666804314164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235342531) (lf 1103500668712976446) (lf 15235342531) (lf 15235342531)) (node (lf 8121147495) (lf 999917876880851032) (lf 8121147495) (lf 8121147495)) (lf 954863185889493046)) (node (node (lf 125355869642884) (lf 12483117114) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 999900281473581064) (lf 7449731143) (lf 7449731143)) (lf 3375389) (lf 15033491552))))) (node (node (node (node (node (lf 548869) (lf 1117018061242564708) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 116561118134336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1958095) (lf 8191237149027105013768) (lf 1958095) (lf 1958095)) (lf 3178785)) (node (node (lf 1400971) (lf 10469687324) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (node (lf 15101272265) (lf 828750302298767380) (lf 15101272265) (lf 15101272265)) (lf 3440993)) (node (node (lf 14295408787) (lf 94565113954348) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 1103486372377247766) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720846502) (lf 104464342564896) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 10470121500)) (node (node (lf 6375612447) (lf 116555346772020) (lf 6375612447) (lf 6375612447)) (node (lf 5704851525) (lf 1103512763743715396) (lf 5704851525) (lf 5704851525)) (node (lf 7986667575) (lf 7969885257028256448574) (lf 7986667575) (lf 7986667575)) (lf 1008906378532012043))) (node (node (node (lf 1335435) (lf 1008892084880736284) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8486457146985404858440) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 6272568601973985820684) (lf 14295916739) (lf 14295916739)) (lf 3440941)) (node (node (lf 647179) (lf 11543085096) (lf 647179) (lf 647179)) (node (lf 12953460909) (lf 1103469878763061256) (lf 12953460909) (lf 12953460909)) (node (lf 14832803997) (lf 7969876226739257507860) (lf 14832803997) (lf 14832803997)) (lf 3457387)) (node (node (lf 12416376981) (lf 900814489246040108) (lf 12416376981) (lf 12416376981)) (node (lf 1564735) (lf 1103472079396962336) (lf 1564735) (lf 1564735)) (node (lf 15906676909) (lf 7305703376888051138596) (lf 15906676909) (lf 15906676909)) (lf 136348770959400)) (node (node (lf 53330676293661) (lf 136347495776308) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 7453115184498247565320) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007725) (lf 8191327255104513048646) (lf 1007725) (lf 1007725)) (lf 12482723851))) (node (node (node (lf 11074084997) (lf 1026906483658752028) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 13422641224) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834406036) (lf 7305631306099873546252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3391803)) (node (node (lf 1695919) (lf 105560230330408) (lf 1695919) (lf 1695919)) (node (lf 11363716796102272647188) (lf 720652914447876108) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101304993) (lf 891813891356016662) (lf 15101304993) (lf 15101304993)) (lf 3506553)) (node (node (lf 14564139169) (lf 123156845821996) (lf 14564139169) (lf 14564139169)) (node (lf 860289795624386718) (lf 1103489671851704356) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1007715) (lf 104464745218086) (lf 1007715) (lf 1007715)) (lf 1026915279751708683)) (node (node (lf 8265006124671624773776) (lf 116560447045686) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 40136939708425) (lf 909801896485797896) (lf 40136939708425) (lf 40136939708425)) (lf 3178761) (lf 116557561380948))) (node (node (node (lf 1368199) (lf 105563585773596) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 14227947604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287348809) (lf 12349177868) (lf 53332287348809) (lf 53332287348809)) (lf 3490121)) (node (node (lf 1319057) (lf 1026943867054456872) (lf 1319057) (lf 1319057)) (node (lf 105015642841239) (lf 1103475377126588436) (lf 105015642841239) (lf 105015642841239)) (node (lf 107598678076771388835266596) (lf 855771894291628058) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 774704907143184412)) (node (node (lf 1279039888305635340) (lf 102260353220660) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 869298094524989600) (lf 16443064362) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1728691) (lf 972878686393663536) (lf 1728691) (lf 1728691)) (lf 126452897726516)) (node (node (lf 29140078370853) (lf 9150539925943575281722) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198019) (lf 7969741112153366380552) (lf 13893198019) (lf 13893198019)) (lf 3178773) (lf 125351037157387)))) (node (node (node (node (lf 548883) (lf 15435874315) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 1008911876761583680) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972615) (lf 8191246156226359771144) (lf 14966972615) (lf 14966972615)) (lf 3227943)) (node (node (lf 3020136461) (lf 1026906484061798428) (lf 3020136461) (lf 3020136461)) (node (lf 11745452199) (lf 15033253984) (lf 11745452199) (lf 11745452199)) (node (lf 14967087315) (lf 7969714097152671875092) (lf 14967087315) (lf 14967087315)) (lf 3391845)) (node (node (lf 117108525670533) (lf 7822239236948668891180) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844221098) (lf 1103503964563554326) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 61030076604459) (lf 130852622024736) (lf 61030076604459) (lf 61030076604459)) (lf 3489988619)) (node (node (lf 4228112407) (lf 125351037157428) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 1103500669518282826) (lf 117111478853827) (lf 117111478853827)) (node (lf 2039929) (lf 8191327250706466537534) (lf 2039929) (lf 2039929)) (lf 1116992772475125814))) (node (node (node (lf 1597603) (lf 10469310492) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 1008916274136924232) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 765688905285713932) (lf 1744981) (lf 1744981)) (lf 3244337)) (node (node (lf 1187975) (lf 426024) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 134702523547656) (lf 1466419) (lf 1466419)) (node (lf 15101321375) (lf 118757188632596) (lf 15101321375) (lf 15101321375)) (lf 3285391)) (node (node (lf 14563942551) (lf 954857686116761644) (lf 14563942551) (lf 14563942551)) (node (lf 34638576148511) (lf 1103486373048336416) (lf 34638576148511) (lf 34638576148511)) (node (lf 1648378493358686254) (lf 12349374500) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 94567328546860)) (node (node (lf 10805829789) (lf 9150422830154240180278) (lf 10805829789) (lf 10805829789)) (node (lf 56630687948871) (lf 5903624711100845686792) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007229) (lf 118760812511306) (lf 2007229) (lf 2007229)) (lf 1035933476472012864))) (node (node (node (lf 13221601413) (lf 819740899860201500) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 116555346788436) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232775721031) (lf 7010501415318493364236) (lf 52232775721031) (lf 52232775721031)) (lf 3350935)) (node (node (lf 3288473613) (lf 1026930672914726952) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 101164466003980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 7305766419586253045782) (lf 6913040483) (lf 6913040483)) (lf 3375485)) (node (node (lf 972878685320429716) (lf 125355869110316) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926222913568) (lf 1103500666968145956) (lf 175926222913568) (lf 175926222913568)) (node (lf 811059) (lf 118758396592166) (lf 811059) (lf 811059)) (lf 1116987273641295883)) (node (node (lf 2886000675) (lf 8486511180285328752694) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061188648968) (lf 7305631303900850290696) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 3293449) (lf 1026937269984591883))) (node (node (node (lf 9740061023700435124228) (lf 9150485866255372320796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709974640019669132) (lf 1117015860944044118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769429) (lf 118756651761676) (lf 66526963769429) (lf 66526963769429)) (lf 3375445)) (node (node (lf 1812111379) (lf 1117018059967332392) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1103489670777962516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1099004218327990436) (lf 765702099425329178) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 864776894657298443)) (node (node (lf 121506840682637) (lf 1116998268757737524) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 107764488560708) (lf 5033746499) (lf 5033746499)) (node (lf 958565) (lf 12752191550) (lf 958565) (lf 958565)) (lf 136348770959412)) (node (node (lf 55528894341157) (lf 12482953274) (lf 55528894341157) (lf 55528894341157)) (node (lf 182526178574348) (lf 828759097586614280) (lf 182526178574348) (lf 182526178574348)) (lf 3211543) (lf 136348770959446)))) (node (node (node (node (lf 1204357) (lf 868363) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 125357211287616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1843407) (lf 8781623031379431981064) (lf 1843407) (lf 1843407)) (lf 3457321)) (node (node (lf 702640716170477700) (lf 126454307012636) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 15301689444) (lf 16040452263) (lf 16040452263)) (node (lf 14899970250) (lf 91269397528596) (lf 14899970250) (lf 14899970250)) (lf 3539301)) (node (node (lf 10256777044238822162438) (lf 819749697295401004) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104466155454634) (lf 134701314785306) (lf 104466155454634) (lf 104466155454634)) (node (lf 7315742821) (lf 7969741127546529169444) (lf 7315742821) (lf 7315742821)) (lf 116557292929064)) (node (node (lf 12819112095) (lf 1026943867054456884) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 16443441240) (lf 125907571875973) (lf 125907571875973)) (node (lf 206716307144792) (lf 130854635290686) (lf 206716307144792) (lf 206716307144792)) (lf 900822184887795723))) (node (node (node (lf 2483101701) (lf 774704903586414620) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 13422477384) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308436063486623764) (lf 891789696731136012) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3473717)) (node (node (lf 1302667) (lf 100062672109608) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 1103492968507588616) (lf 12550856883) (lf 12550856883)) (node (lf 193520556818520) (lf 6125057705276382412822) (lf 193520556818520) (lf 193520556818520)) (lf 3391859)) (node (node (lf 10805747849) (lf 1026915279752052780) (lf 10805747849) (lf 10805747849)) (node (lf 106115691372719) (lf 1103500666699710496) (lf 106115691372719) (lf 106115691372719)) (node (lf 1958125) (lf 130852890460196) (lf 1958125) (lf 1958125)) (lf 864785690750451723)) (node (node (lf 123708011454623) (lf 8486403093894271664182) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768159698950) (lf 7969660047360073564168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134156258083004) (lf 130856782774366) (lf 134156258083004) (lf 134156258083004)) (lf 109960223178824))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532859376786243596) (lf 1008922871877861460) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 47834326425623) (lf 91268860657676) (lf 47834326425623) (lf 47834326425623)) (lf 3522881)) (node (node (lf 9731940489) (lf 1026937269984591912) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 1103503963892465676) (lf 101717107957927) (lf 101717107957927)) (node (lf 15369789635) (lf 107762206408726) (lf 15369789635) (lf 15369789635)) (lf 3473789)) (node (node (lf 85231410240267290920763402) (lf 11543593004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389089) (lf 1103512761596231716) (lf 106115691389089) (lf 106115691389089)) (node (lf 2007267) (lf 96768432144426) (lf 2007267) (lf 2007267)) (lf 100064886702132)) (node (node (lf 15235063971) (lf 125356540198966) (lf 15235063971) (lf 15235063971)) (node (lf 14564270279) (lf 7305649318299359805448) (lf 14564270279) (lf 14564270279)) (lf 3244301) (lf 1117009263874179083))) (node (node (node (lf 13490069641) (lf 954848890023739420) (lf 13490069641) (lf 13490069641)) (node (lf 4228259887) (lf 1117018059967332438) (lf 4228259887) (lf 4228259887)) (node (lf 12691792317210438565960) (lf 82473304375316) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3490133)) (node (node (lf 14161191059) (lf 136347495776296) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 16442884116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61029808136231) (lf 972886377069330458) (lf 61029808136231) (lf 61029808136231)) (lf 1008892084880637963)) (node (node (lf 990895282853224596) (lf 1008916274136809524) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 15235326147) (lf 2007224) (lf 15235326147) (lf 15235326147)) (node (lf 2007269) (lf 999907981276201030) (lf 2007269) (lf 2007269)) (lf 900819990092513334)) (node (node (lf 125355869642914) (lf 1026922976736215098) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 96766150443016) (lf 6375989323) (lf 6375989323)) (lf 3326231) (lf 123152416636939)))) (node (node (node (node (lf 1204359) (lf 16644137080) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 136352327729216) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159128375440) (lf 7010429357724455305228) (lf 123159128375440) (lf 123159128375440)) (lf 3244331)) (node (node (lf 139275) (lf 837764092583575592) (lf 139275) (lf 139275)) (node (lf 11215908654132681310224) (lf 16643981418) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1810645) (lf 882806691967041556) (lf 1810645) (lf 1810645)) (lf 3539303)) (node (node (lf 12282224791) (lf 102266124582956) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 134702925594650) (lf 12953559213) (lf 12953559213)) (node (lf 7315693613) (lf 7969759141945038684196) (lf 7315693613) (lf 7315693613)) (lf 125351036780555)) (node (node (lf 14966841503) (lf 125351439925300) (lf 14966841503) (lf 14966841503)) (node (lf 1026930679425286276) (lf 630578716367486984) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1121531563521802424) (lf 8191327254005001420868) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 102261695397899))) (node (node (node (lf 4630683653) (lf 94568469331996) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1026930673317609544) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 6272613637970259607564) (lf 121510599237829) (lf 121510599237829)) (lf 3408183)) (node (node (lf 1433735) (lf 1035930175722176552) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 1103512759717183496) (lf 12550824083) (lf 12550824083)) (node (lf 15101321437) (lf 7969741119849947774998) (lf 15101321437) (lf 15101321437)) (lf 3408249)) (node (node (lf 14563844233) (lf 8412724198492798189612) (lf 14563844233) (lf 14563844233)) (node (lf 864796144299327662) (lf 1103475378200330276) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1007735) (lf 96768163708966) (lf 1007735) (lf 1007735)) (lf 94567060389932)) (node (node (lf 106113677893777) (lf 8412670160794827784246) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177416278150) (lf 7969669054559328321544) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3318163) (lf 1035937874518523976))) (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 9150611997831264501844) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777753) (lf 93467883945996) (lf 1777753) (lf 1777753)) (lf 3260743)) (node (node (lf 10805715081) (lf 123151745466408) (lf 10805715081) (lf 10805715081)) (node (lf 135802505339063) (lf 134700106727444) (lf 135802505339063) (lf 135802505339063)) (node (lf 55531981545509) (lf 8781623039076013375510) (lf 55531981545509) (lf 55531981545509)) (lf 116557292929035)) (node (node (lf 18143888236557) (lf 1008906378532012084) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194305118384) (lf 16443031590) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2023635) (lf 111062083518506) (lf 2023635) (lf 2023635)) (lf 116553870114827)) (node (node (lf 12013887651) (lf 7379562422871689527354) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 828753600028393480) (lf 119310502109321) (lf 119310502109321)) (lf 3244303) (lf 14228217940))) (node (node (node (lf 221195) (lf 1026906483659030556) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 16643981398) (lf 7449468971) (lf 7449468971)) (node (lf 15101272277) (lf 882786895388688404) (lf 15101272277) (lf 15101272277)) (lf 3342681)) (node (node (lf 1220629) (lf 900814488306352172) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 1103472078725873686) (lf 16711688377) (lf 16711688377)) (node (lf 131407143526567) (lf 91270202834976) (lf 131407143526567) (lf 131407143526567)) (lf 1116978477548142603)) (node (node (lf 1302559) (lf 13422362676) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 16443228222) (lf 14161633475) (lf 14161633475)) (node (lf 8121147479) (lf 14497022040) (lf 8121147479) (lf 8121147479)) (lf 100064618528822)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 12349145096) (lf 7449862223) (lf 7449862223)) (lf 3391773) (lf 15033171979))))))
set_option maxRecDepth 524288 in
private def p22311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c103422d810208b20acc07f02b10ece03083b2812301f404843b180c20ec21dbc061076d0ed603083b48413017c104411580ba045208bc05d022d046602e81188227017408942c78ae60b1a162c57305890b262b982c8887715c421d44398ae210e221bc571086d0b0e2b982c28b2715b42c943098b4a0c22185c5a50615165e2b68596886b15c421a44e98ade13a2270c56f09c1138e2b784e28cf71b0c33d46418d861902348c6c30d211a9e36986d08cd31b4c33446258da618922ffc6d30bfd17ae35d85ea8d171b2c71946598d961ab232bc6590cad193632c864c8c77196431d462d8cb218b230cc6590c31181632c86048d131a2c34446778d1619da336c68b0cd9199e34586668c071a2c30146a18d661a9a34ec6b30d3919ae359866a8ccb1acc33246938d661a4a2ddc6dd0b751a6636e86a08d071b7434c464f8c9e1a0a33fc64f0cfd16e636685b88b531b6c2d446d58db216a2368c6d10b511ae636b85a88d6b1b542d445538d72154a2ddc6b50aa500462dd80108b7316e40084e5581a2016c72a45e180be178273ac0f11c6301747184e4980ce392271fc5731c7d38060438e009ba301a46e8409d810a0272276c57709d90846033821087d302241f4421580ce0852109c0670425085e0338216847b021c11e4235810e08d211bc087046d372e0438dca8477021c11d44478af2111a1ddc0690775048603281208137021404d44eb8aee13aa279c57709e513be2bb84ee89e315dc278444d8af21132224c579089111162bc8444889715e4225407980c601e22cec5750b39167e2ba859e877b01a41de43bf80d20efa739c5890b35378e1bc8de29bb3011c6ec4e559caa01ba738c2551ca318dc314c6b30c5105d618f826882e705d42da81728317062c02f82cd1ca10f0603483c09cdf06642584e6d81da044a735c02d074539a6016801707ba0e820cac1950191399e01783a29ccb047407e400d88220032731c2930a693986031804700f1397e09882f69cbb03a420180c89c4b03a4358c40501911a060dd83668cbb196c2e345e184f638922efc087050e03222edc2a9019102ae05585e10229001e05585db0bbe1b2c35d85c70cba01c400383b085d30ba41a345e380ce0a24064400d852e0032002c2cd000914be05585e30d021ac42974e5b8992107a719c5db01551ade36986b70aa538a602d821b006e01ba317c2a706c5184e2e5862e8b9f034410e8275000900362818534800b016c2e786810c26081c00680051c51173e02d85cf0bea38ca2fdc5f10bf538ae00880ab1c5616e2716c0871c5939660e9826c8cc7193c33145dd8bba02aa72bce4b069d395671d81aa9ca7016c065809100e2172c2eb4e5181e2044a115c3070455388e0338e229c9f0a2c1a14647853a0d3a310c6d30c8d0ee6034840306e20ee22ecc6210d021762726c0db04c20ab2725c6c10ca5392614482109c8f164c722c5a90d7e1b4c3684e438c6e185e35986169c470a2471146c18d861b02338c6d30ce139062b982b3058938fe15982c29c7b101c064461b8d96186a105c1cf09ee082a307c6bb0c1d38ee30585cb8d76172a322c6dd0c8938e606283469b9b15cc1618e1b0b25026604280988bab1b342ea461d8aa616a46e686b48bcb1b3430e45c18cc602ac2e085e49c6f177c0554e358d761972330c6130d021982719c06f0006044a2dec5bd015517c635d85f08bc317c435d85de8b7b16f42f045ed8d9617b2351c08501ba02622f9c1eb14d516f62de85f30225025e04280968c1b1a8c3064e318312044a717c6cb0c1917e636685f89c5b074c11e465b8d96196a715c6cd0bb90d661ac83428c0f181c0d646af81620ab2308c5f30d5e1842714c11300de389e2f686a38d96171a2f4c6cd0bd107f604381fc8b7f16fc30942398da61a8a0fec291047107de0fb801903f938960e782069c4707441084e2180ce0a540e882129c1301a41b883bc9bab006c367c02f03e9190e0248dd486831b3c2d4433f8682030c19f45c58b8a190a0eece090c89076e0ed81dd0ad132fe1028cbe9c3f121470ec57505fe167a70dc6bf0c671b4c31945c38d82170c329834a9c33039c0e34e178b1615d417e859c9c2b160c1d5845a9c27162c2ba82fd0b3d38362d484bb1c1a1b42708c58b0aea0bec2cf463d8dba18f2707c48b0b35383636986849c17069c1a64e098dba18c26f2c2c50c6b16a46f286349c0f1804339c6c30ce5166e2ba859a9c0b0c4418982bd046d380e36186349c030a3c11b4dff8b2212dc6fec6c10d861a1a6fdc57108c6108c21a4df9802e00b41ce4df783aa074c18a4df586220c5404381d3052208da6f9c31b062937c618f85b69bdf01a41dc4ded8cbe37ae35785f29bd302ec06080309bcf16a43488de58d861b520ebc1d503ae15a26f1c06908120ee26f0c0690b3616241e04ddf882603226eec0af017a071a2d0c5750b41376e06181c69bb3018c0708078898f131c2db4dd7897e16da6eac06301c60f7403c4dd380c6100c1ec83ba9ba3100c1ec83b89b9f16a41a586d10da619426e6c6dd0d9d372e0ec82349b9315b42c984e31b8f1afc347c6d30d1d37161298dc38b5218a435986d69b8315b423985968b2b15b42c085949b7f109c21480309b7b169415a8329061136e62338db89b77081411045918ada16426dcc3ab0799) (ReplayFast.packedGroup 6 0x21c29086d50d4e1a2435f859108d21fac15a8229068233cc6618c591ab20cbc196808d02be3ce41fb84ba8e5f1b9c372846f0e5e19dc217815b0b4a021401280150e7a040408884370a86164460e8f3f0d7d1cf6237856d0b4a1cf4043878d0452356a39ec5950d7e30cc353472f8ada169436386d50b2a3d2a373c6e50e6a3d7439e87550dce16042d28085004a005465c87450e5e044408081c5190e31ec0af8c1c997315b423785910d7e1d3435347558b020c84391874508de164436386891972068c25e46e58dca306c3aa4d11858a338e31d86c90b2132e60428d108e9b14643a64c85810a021c13682670a4e322262dc47b088931562718c4f8d2618da60dc31f010a021c1538ce2903f0ac416246e58dca1ea23b5c085094e042c0bd4723864202147b047118b461e82372cb1905fe207c60d8f5f038a0d5c1ae80b9004e084437287110e461daa388c5a50ada1c447a58757187f079c613c6351c7d1dae0428087011e315461382cd18b51c8e1148723187e079c3b54c3f8f1a16047ae87f90b221dac615c6bf0c6638fa372c23f002a009c0fa80b90422021404386ed0dca1ba40f38c2b19720c1c62782431a4930be26884e298373d7c7a68707183608a440c4c1b810e30bc60d815f02c2321260dcc2f010a021c60d815d187d3d367ae8f4c9ec312940e081789ebf0c840428d1d8376344625081789973347465c82cd1a213d760448f59893e3d627adc43719e30b14677c63b0cf130ae0428087185633bc1218cf09eb3109424c4f57837605e27aac1e70edd39ee00a802703e92c6605b802502410c2e2d2808706162c6473d4f539d5e09ba671c52504d931e635c869309c130be0428087185e338c0b18c789ea31a842734ce784de322600a802703f1310e2d286a698671cbc28d876a868316941a04c1f9866307c6448161188530ce6198ce698fb18ec63e4f4f810a3394618816318f53d36012801502213d2e28d878c9e930acc6f247f98faa11bc3fc4f4783760d827a2cedd0d693d0e77d843498fb1b242c94c3398fa058c6194c1f82ba057c60f4c4982c231227a0c28f03b2084a79ec2891e79232e46b838911953cfe2b986330d4e093c16443418a3608a41a08645061107860ef81e10ad13cf60e882129e771a8c1918096876b13dc1da4f3981e202aa79bc0e51e6b065c0644f33850e08da798c4d1040d3cbe79383149e5b0e341c387bc9e5715b472285949d573aac1d8467f8cfe17420abc18901e2055a794c6890da914b6287852c9e4f021c14880c89e4b0a5410840ab80ba02aa2fdc18902ae17ec08a4f2386620adc1874e8b9d160d9a790c4890b413c7e26784e29e3b108c23084369e37128c2db4f198946111278bc58b0b393c561c283f09de301f428e8ef09e270a441a24f11884a1112787c47d1df13c3634886a49e17148c2db4f098aea3c1e19183a58a4a16da1cdc39b00360e92782c05507493c0e1b9839c9e03166c2ae84ec9dff0ac477ec63b05853bee33b86d49df3127c77bc425088d3bd628b8ec49de719c434784e10a9a10d2778c38d07e13bbe212844a9ddb11bc2c84eeb872a113234cc6b90d4214421bac56309da13ac02a83750739188e34c86229dd319247018e409dcf12a424a4edf88ca3b7c21b4ee583820d82771c4a109293b8615782c49dbf19dc36385909dbb19cc21b4edb8d7e164276cc4d909ae00c276bc4250925176e15185da9dab0c6c2db434d9c960d32769c10b088d3b4608081689d9f11942c84ecd88ca3b0a765c14102ed3b262d4853f0b213b1e159830a9d8b020c0408ebe9d8739142c84ec180fe01f40d381669d7f13442884ebd81060fe43454ebb810a03640644eb9802e07d275bc04f012d3ad602881f89d2b039c74a4eb38332039c35845d3807601740668eb10d6617b42e94eb182c60242757c57703f13ab6252817c9d5719740384e8581223a140d645d984f6073c2ec4ea9830603b4229811508f219fc2fb4ea7809e0262308c40509610df610d85e083170df41bd856880bf0b340c5861100bd3a961bb839c8c1b072c714860d00bd3a8e72882529d4301940cd80c886b70d6c2db4e9f8096026274ec343068a0c74748428d851a0ab20cac06503293a6e29d85b69d330ab474bc0c7083d3a5626181c69d27004c04b4e8981b601347444e91856e0c52747c3230a4a09ba746c33501913a2e145819f1c493a2613080989bbf067c6ef4e8786d60ec2742c5d50c11377e14c8dde8db3103c6f745eb8b9617ac2f886d900e13a0e15983089d031ae433583f09cff100c6f74e7d8ca20d2a73dc645068139e61b88dee9cef00bc1cf4e6d8aea16da2f3c1150bda179a303c68b0c0d37de6fb81f49cbb00840fa4e53809a025a135c043012d099e13585b304cd38ce14c83449bc3036404c46dd809a1b6e06e80968bb302442ec822c8db3040c23181148daf16a432b834c82db05b40b785b686ef0ddc1ba85688da7389c73a4265809a099404c46d182b6025a366c2cf0c7a18c2365c6d50d1212da17ac0e7083d0bb6176856105e9198633083b284570204115420b80c2082a361c07d1ca51aee2ba8de08d67060c73646ad80d239722e7c1830b9d144e02881f480df016c037407380b601ca038c05b00e114462d1851289cf168c28844e58ade1392103c56f09cd055e03f815680bf)) (q (ReplayFast.packedGroup 6 0x18c0a9800907961ef45d68bc3076e130c25f83c3015e01a401180131a1636745c68ba30f5a16dc1ce8f3b021631ac37583511b151bae032806919b6060c06880671a960a0416680050b9e1bac10d8d6b011e34cc12f8730974701940348cdb01a2019c6a582cb0b9e35ac1658069171a019c6a580bf015e0be415685391d36097c6d68d330506183610d860c8e7f0a6c10e8714876f0f0c0348da71aee0f2c61b8d9a80131ef45d68bc317fa33041e184bf00d2018c00483b719720e945d283c517450ede03183a1074a2eaa004c06700c62fa4660806900c60edc60883c307421eb46eb807d09860194031805917822f4c2298183019a1cfc29c8c1905060ff427b80088e7f018c0328bc108a62fdc5e58cc317da090c39f4cc3817e008411b4bcb80c6130c5e980651782114c1918bcb02be1bd21dbc06900c6003e60883c5181100260558009001e0eda660c06318290e9605780131e760e943514cb980d2018c55c8ab5078a2aca623cc7d103d0e8601180130af215dc1d04bfd878601a40318c1317fa303c1e28c07186f2fd460bc0230026110c1ce4bf58272132a5e1c7bd175a018c5e184c102822ff23e6cf2d07121f325e1c7bd175a2f0c1e3806909822fd25e1c7bd175a13045e14bf5828235da5e1c3c308fe2f0c0a08d709787008c009839c977315141624bad975a2ec60348cac975b0f0c06080af175a0f246578cb10982107a5d7c023002611fc1ce4bad80c62ee40328bad17622f0c5fa8baf028e2edc22984c30fc12fd60318bb900ca068c5f1c14d09821ef2004c65f1c6a37ac71b800902292f0e25987bc9743134428b84e2973f1354276467b8cf62fa240acebd0b8d143614080048a1314342ae85088feb35fc3e8c3c91af11efe6b983c71af11ef61e18c588f7301a46bc47b7815e3a4a3dac7b519d6058462347b582c6057461b47af8aee3c2a3d6c0230026148c1cf478b8182008c1f44351817e02f41a883448f0b1afc3bfc63305851de60f58e3e8eef1ddc5d0816117851dde0b1815d173d1d9e18e86408eb7148c2754739863e0a9c1b347218b160bec2ce471d8a4e16da38dc42308691c56034806700c62f8c68a821f1a7506962cc81a48dc3086410d8bf48d0f313c161461d80d2018c60b84f7181906960d28db30c3a0194670461d8fe2114c0348daa8b33030405e84b088bb35446d584f71b6d069622f848b090a1a1c17f859905fa05040a387150dc21e440d2861d0fe1069622e81a48c3b161c03480670e36142c26687db0ee2202440a857108460ac430e46e189ea069410287850ef21c743bf4687817a030425886870b3a16243f886e107562032370c48b0f811a1e0348d768cf708645fb4641894205da30ec5170b46187222dc5b7094e0e721d4c31906c50cae25085b68353087410d8d22834b019c03181a50f7e1fd43e887e90f16108c2c384b70d0a1a1c338867b086a116c1e38be8834b01a403380650e421edc3f086e10efe1eb43b08585056233fc6608d4b192e12dc0d481a501da0ea434380ab0c820cac16747218e421ee43da871d8e3a12da390c06900ce0eac6a5471d88461a1434386330ce219ec21a8e15070a1ddc3ad82b1058607940f581e70f7a1ce4346c52709e511763fa87d10f161ebc3b382b1096e1a14343868d0c6619ec32b82c304320d2c3f484230b0e0b3422e471b80d2019c643471580d2019c38d87190e2a1c5c21184b70d0a1a1c338867b1bf638541c587210e3a321e26a850a98f701a40318bfb043a359262cc0c1015e107a619c5af1ea5309e15b8c1d86360c4258cc36b078a0ec2409c1cb04130a0c10448079a06087467f42e9852a0ba23efc0b5016614d23d4c1db04211e5606b80788e930c6479147398e92385439c478f863216da3c6c4d109c11e262a185451eb51e062a285928efb065c79344318a9a10c410347578b6616c40bc8e9f02ed1d5626a84ea8ea319b434a474589da13ac02a8f028e6b0e441cb80308e4f005c73546e988fe3be2372c04f0139167e2b98c268aa708146a243f78d6a380c1614309890a167a046c7a906120fdc1848723011a1b943a88701011e154c11488128aa702140438c5886133d7404686e90ea2154c40982290a421f642b882b50b4a1b94393873506120a6c6e243098a7a16cc291835f100e0c9c1c684d10612081c34886488e6b08a42d286e5017202dc29c873504aa023c3808321068e0d7a393c08d0ea23d54393473d8492316239ac5711b851cbe04487078942125a379c5890b391bb61b78e2a8dd31b942ce80bb016e02242af84b10935154e2d286e501121cd47a585530f123d743be85710daa19dc3c086e91e3a12a424b84a10dda04043ab46e98b4a3d2c2b886d50cee021423084230dce068c21b80ff02e61bb40ae8f4e8dcf3ca425c4553811a1e3c1fbc6e50112127424c855f068312242cf408d8f2a3d74046430b838a0d9a046c6e7011a1b947af870710321f7c114851b056a0214043830b068231640af81c51a010d0628d856d0b4a1a9c35f85811d9e1f92196c553049f19dc21a424786420cb2046c6e7011a3d747af86e5068216042b685a5010a021c379846f0dd2164435f86330d4e38fc127824718b10d0604286ed065f0c8468e432d894e3d5a046c72f011a3d743be408d96321b9437385810ada1694044808500f6) (q (ReplayFast.packedGroup 6 0x18c02c80210a762f445f28c0517e6060c1b5803f01aa09d41d385f90baa16e40c481cb17d62f642ee8235178e0c0c0ae81568bbb08fc12e8eb1174d14ee13281030956008c1ad8005015e004c1fa853b1e760e940a380ed07860304057806700c6107c260847f0bba2f845f88c0704ea11645e6818301aa02aa327c1f509e1177607f80630eee05cc1c386f08a7712ac01183c3018202bc20f84c508fe14ec2db80630f9a302229dc0630aee1cc455945138af215d424643a58a260f0c06080af00c6107c23f83a50dbe0e1c559451380fa018c5d543a78bde17741d3811486b7008c2558265000a0f0c06080af0a26018c1e18abd0a76051c32780c1015e3a6c1ad8489083d0d6e0318abd06b61edc031823f04c60c0416585d31755193e0318bd2804712ac375802302060f1c2558265028e3422289c4c5083d008e08183c7000a12ac1e180c1015e107c06880ed0046004c25984c108fe144c1ce818301da1b442f8860b035a058c63445138966060c06880af0026144c32786d182da368a289c3a10a25193e2f8860b0da206b22f4c7170dc6040438644ab800a03fc032806309560532261c16302ba30ea255c0050f7a130c25981030bd203b42558103079236ca255c19107f611640b685f70c9e12aa2f4c5e90206114c3f846098abe166a2f4c00501fe0194031814d020600141e180c1015e17a420f45eb869e12f434486548bd302bc03180130986304c22c81bd0dea2f240b080971751144e3d680c1015e004c20f8f3b176216da132c265078603040578e5b00c6001407f806502a105b60c884590229040e081816d0786144a081c103000a03fc1e1802300262ed2048c2490121040e0b6810300d20f0c28984be8a1b0e2c2318d98879b063c286416d82da01a46854265800a03fc0328063029505b60b6818300ca01a40c38cd9000a018c07f8be282db0f0c06080af083e040c00282650c160f340b685cb01a200d4034806700ca17a465e8b5b01da17ac1d28d488bd3034403180ff00ca38a42f3814d074b13141d245e780d2004c0108eaf16950f3600280ff00ca018c2f48ead0bce053422f847f09121bc437a86fd0afe16443628665070e0f322f4c103000a034401a860b0b9601bc30485d500d216cc2d785b50bd23ac411f87b90f6e2e9439f87151c52349a5d2c0131cb91ede05f80af06b60ab22f4c06918d509962598103000a034403482650359179e034800504cb1ed40b6c15b0f6d040e0348063000a019455a8bfb177a03b45d68103181a05b45e78183022a17c430587bd098a179c06682648bcf1314259806300d201945de8183156a06b40b18265874a2e920c4c081039e16e20b6c06900c6040c0a38c0c8207018c03483c30046004c081842f08660e74601410380c601a45e2806300d2179c5d280af0026025c031806900ca2ef40768189022a17bc2f485e7174a117c07f815b020600f45eb814d015e09940318069156a05b22f3c06300d201945de80ed178a06242f38bb2976b3be41ce4bb3807605840814bb18046004c251839c975b1ef40318069156a001407f83c30182008c0098bad098a11fc1ce83a518062e941f483eb18152eb65d6806300ca05325d6c06300d201945de84c30992303c2288c0c8feb158c22547198a721422002c71900c600145ff47cd8a461cc61e187cc800b1c6439880048f7f01940318bc08e63018c0a08bba8e331fd438c873117611c6638c80690f7d2e06291875490271b142cb47f5878e1c6400280690f7e050465447318282001238cc0050dd70f0c5d787bc8b9f18ec164451389923162002c0050786008c00f80130f7a1294251839d0b9e0444289461d8afe16422e7c01f0026044403480630b9e2ed41e58ca48b9f0f241e28bb28a2701a40318bb719560f1c6534009834e12f2002c0050952019428986eb0f7a18741e4800917ea31d2004c0050c3a116400485130dd61ef41e487310b9e1c6464d47318952019c5fa8c948c3b001437587bd095201a4033861d17ea324a30ec0050dd61ef4254806900ca18745fa8c728c3b001400486eb0f7a12a4034861d17ea326230ec513043a001437587bd0952187439847e98b26386c162473180d22fd465546eb8a2601a4004800500ce01943758d751992350c6b384590e33087438c46eb80d2001403380650792331c6a08c7b0c3b114438c451380c62ffc3de80050a26173e2548bf48a27018c5dd400980c600245dd800917620f246574009800a01a428980090fe9144e254806900ca018c2898139099614e42e78c0d177a2f3c22884b50fc1173e03380690a12019403185cf177e2f9c30e84590fd1173e031844f0fc212d45e9451380c62ffa25fcd9d079636a21dbc35117120f2c5c04351878e0f246d0400989520f0c09c84cb18b100161e18bad0f7a2f0c00483b7078e0f241a8800507860f1c1e483510e6236843d685b71796019c01085131a6a34346a780370436034403785c71c5e14e46da84f710250d4660b84bf1b3d00165d687bd178600241db83c90dd62f2c034806700ca1fd46868d4f19ba35b406881830b9e087413a800505960d446c84bcb898604e46be4ba3989e13a2375c3c3078e0f24375873187422e0a375c3c9078e0f0c2db87ad1b410ede5e18069076e36a2289c25f0a250ede3de8bad178600241db84c300ca) (ReplayFast.packedGroup 6 0x48c09c81bb198d335e18e84950ab216da663c2f30689331677f85a8994b0c6415b83310621252e28e8521129530ce0e284ca976b19d420083e9005e0a1e11b82871769267e2b8899e8e6300ac0168730933f241c4cf8521071a023c740464f87020dcc3274bcf88de1e2608087888ceb0c6c652867506260c542b282bd056e33146198bcf0689331605880c507d2006c1b9809704de13ac0fc4cc3834e1b5a65cc29b04d12ec623787898f122ec265bc465131930ce05980c705460fa4136801b012d2f3e15386dd84d21b741364a8187ca168c2b889a3071a2a0233ac675046230cc5e7825909da0e043d64c33986600b43d64c3389aa13b427581f306e637a41f44bf183d63c7a5f6c2f906bd2f3e29e8bcd8802398a540c51d07db1b5433683ec930f18e431d86770b52152421c4675844e0f9433a8a61177e299a34cc5731d8519d64c38573044e329418d83e5179a39b424e867508be39cc34c8bbf14fa118454746998d322a0453a846115052a0628c8bec8d332a042308a728ceb089c34c8bbf11322efc2b98101071a147421d86750cee1a4c36a854717e2081a34cca97044e224c2d185730202146434c4bcd930e15cc1138ca507ca2f345df8bcf153e32e42328471083228ca5e7cbbf113204045e78a9e98073bec21d4bcf8f12164435f8633175e32da5e6c987194a0f945e6849d179d2f365e68573044e300c65c8c2998662a125e6ca9514ea2f344474c03844e300c0808c290b4615cc6614c03911214646014cc38f1214647614cc1871a1c6a4c3c3e5044e261c2b889a9175a268a65ec37908120fa265cc46f08ca29b45d68a6a985330a454f4cb78ce215cc21b8435020232ac1c6888e9957168c653c5190d4d32962508bce9937168c26885171933379c2714c9585621e12649c5791da931ee062834498eb3c344104c738ada15bc4d0434d86520d32634c0050f8106262bf818898b7038c03c4c5985620b1a624ce570b2130ee2348a4c986f145c75f4c3388c229da614c573175a2a6260bc1af0191304e2d28c0f8ae63d22606c6770d29302e1c0837309d530261c284ea9763164435f86330ce22ec2603ccef086d1a6634c86b50a9a3b72602c3271c15300e2d18573175a1a9c34c88910d7e15047764bb98d4e1ad435f8e031772164a5fec4d517e92fee0d3816a97ef3bec21c4bf58b1214125f9c63105852fc647c81eb152d2fb62698698944311a42398a2097d701540fc4be5869e392c2c94bcd88462f325f1c01b03f12f86152827083bb3b1c0ee8e3e97b315fc4ca4bd782023c725e8c0bf00612f360808bcc979f12542ac8ed4979b15fc76f4bcb8cf218ec40f434d869a16525e4c1f309e12f1e70182c4978b15b42b889888d33168c34c43df829e0f7c0a54bc3820210ec67782c8930f26144c38bbf8ade2eb2512ca4d08ce28925dbc07902952ed6149853c97670764147823c946b11b4237846114692eb62d1851717592ec621b8baf8aa20b125d6c4d10d312ea67228596974f16044b2496b8b4a168c4b54ba588de11844c94b0986022dca423c46d08de25f241cc5a3135106262348ec282af069c0ab40d587f60622048c0d5012117762d58c32835b03440d6405f8502017a262c0e50bb912fe28b84c486a30d4425f43b587fa0ed22fdc28b1e6d03c607885fa906300ec758422b84fa08aa105c27f04151b0e01986c29047128c62d435b893e0d6a410c5171e610ba60cd82e89003067c71947e181ba3cea3e6c1991d291ace02e86b28e9b14843a647118b4a1c423cac0430f291f261478dca8f7f1d743db80988f7b0fa4212837308951ee61f4837f09291ede00c801b0e6308dc06383e88de31bc439885150b4615cc041807d0e191eb620083e88eef16cc2d88769892a159c18a47318a2a020c03e80810e62148c40081ef04aa18ac33683ee8ec701fc0408ec68ebb02cc05a8237005e0fa239fc10b08951cc6292874a8e2f07bc12a471583a20842386c6b90cd60fba37ec2b705dd1bc62d885150ed2148c3b28ec50d5219b4041807d07e20e243ae838d0ebe0e1435286c1084a111422f84810eda18743b146e388f61b8a375c1e90e1d1b8e2128f188dbf07a428f8f1e8da30a2410b400b8d1e1852003c02b002e07e2000c0070002002c75545dd86ba071a2eace2700e1170606e809a8a77014408844c5871a3cc2261c4c3189233b2255c4a3088d0e9e2c684d50a090e9618a82591be909ae06b826a874320e41c6883486b7109424a430383b23802132c265060620c40f588388607079c0f4884684cb208441481ef104508d62528f0684130a24109418980fe0184227818d0b822c62081c51d09c102be05787c908d21f12057c46f08ca1f82011c4f7041100160028023020601943df83c919b9001600287bc8123058c0484005804609940818005078606241e382350b6602ba11ac235098a01942db87ad19ad08d603283a1161102be26084c900ca02bc11a818719c108d60328cb4815f13240328cb5078e0f0c11a80af00ca004c79d8baf185108d606885af006a1314259806500ce058c0d68e850c1608fc2e5806f0f6e2e9411a821d043e32da11ac3c7078601945d78cc4831301940318bc1004712ac375802282af3ca425e40238f16008a02cc4c50b6d008e08184ab00460e941ad8265028e001407680bf00ce)))) (q (q (ReplayFast.packedGroup 6 0x1264383842109521b9a386c93314ce262c2b6870c8ebb1d744bb88f715310c0e1818d6491ef1d744ac88f70eba25542b78ee1135607bc2d4862d0c7606ec67689dd0e920cc417c822706ca0a6c12948f78eba269c47b8958934f159c79d48f78eba3b842b789550b5218b418e8315044e33ac4d38a1b1e8623da675c75d12aa33ac79689aa92ab147c28b895499d71d745344a818ade147c0f78a8119d628d26e3c1ef1469204e3498812985f30bc2cb4d438b02350a617cdc7185d30366778438897f303425f4d25894e10947654a2183de34923aeca210aea0c7479d855f0ace0c4418a875d0b393496692890a9e9311846604f4785fe3d1a7a1c1ef053a094a79bc385040d3b2e0858485088d37860f58f369443128418e8f3b0abe159c6d6831500320c0c6f083e7144212c476580b505fa0264179812302f10f9e25083e7092d3cee250831d1dc612645108eb09ab3168c6ac4f398c5a1a5a79bcced189e30ba005c00b04493cce35c84d11ea113ee10284fa9e6310e4606878c9e5b07bc7914f298a32252a64dc56f19353c8e2d185711bce12fa789c2970f513c2e275805503e93c1e3518eb302f11d76250833506ae1e3c3ab80b50eba12c43834f03818a107a77fc3ab1b5125de18e89769df7122c6fa4e4b8e6a13aa367c4ed09d60e7602a86cf07391b9e21b8e4b0dcd3b2e18a8f13062137de0f2838509e5301e0a38eca92ef25dc2918c0709da01546fb4eed816a12c2702c3451c093b862d18a9e9dbf102c1f44dfb870e37ea76ec3850eb53b3e14b82109d9b0ac46f24ec983a63cca763c57f1d993b0e2918b9e9d7f0e1474dc52309e51ee629187b89caf148428c892e920f146429089069bc305dc6f0817a94b30064017839c9477150c33a4a359d3618ec161854b0a8a3b0a511c5190a42250a3c0c781058527062c0857d13810fde0f383f692fb0ac42c082ce92ef159426c8dac908f211c4be899b08da2622423c977108e11cc4b9497792ee11c44c14a21816e395a00ec01d1d591e163c28a3514423afa119ce9f061d078e01081e3046603223c2ca230f0a28ea511ca4b14b211ac5114ec5804e36b251dca3b08c629ba75fca5108ce28aa75ec5810afa2762758c40b09612ea62b68ba89d5b0c4418980871d3d3aae04383129d3f0af415f803085030a043064de58ae6379274dc6c91d913a561b983e89d27146429089569d0b11a42398a369d03146429089549cd70abc1614e5d8a4639b26b2c3311ac9396e0f382c2980f13ac60384f28823142c28384111bdd395e061819f1c09075e0eb81f49c9703fc0d181769c6f079c6764e338ca20d3a0b5c1a70c0a05aa714c4d509dd0fb63a4833107d9389e12482c89c3716044ed4935926a14fc2a58d109c2b372435f854f0efd382e2a286869c0312146fac2ff0b41375e07f84851df1372e2928ed48c0b15cc30086051c0616a42a582c4946711a42398a329b6f0a2429e4db583de07ac452473f894e1cfa6d6c31506220a4411b49358ada24d26d3c57d0afe29ea6d1c56d1d852f960d38be486ff0d6c1bf4d9f893e12525e3c37300a60e7a49ac6990d6a15145e34929925211ac49a4d9b83ce239a64acc95104136660f789468f7b10043de4c938a4a127c6494d718906111a6b5c0ff1df1359e24f842500aa0144225464f8a46193a662c5731989359617c86fc8b87170c2c94d5b8a3e1a9a127c24f0d2935666f3878c9a7718ec69d4d518a3a0e3433a4d4385621adc76d4d41871a3bca69dc545058534762328a709a13089c1374cd98a3a1a9a3bbc08f02d51c360f78c9a874315542ab850486ff0e84533837f0a4a1ddc1d0870d10f5267e2b983f691af079c46b470d933e0e841bf85a30ae614541f28cd9011e1c3266cc5251265267e4c583a186fe14941f2877719b2226429185250a2a2a5c4cf895702020e824cfc839133d33661f285a31a12336468e4d2789161682678ccf1087534761bf85230a4a1ddc4498d0906fe145404785a30ae20f943864d0986fe342468e85250a2a168c2b886b90d2612fc692c1eb114d34762918525129d345600c8e489a1334241bf852512151dde2d883e70eed34261f2837f0a46168c66c89a29a070ac42c285ba987730ec52a4c95989e0b22603c5651be92f2e5e58f1c976b3c745054a2f88461ede603881e8f0b11942388a2e8ceb15c47a1466b863a39b22cacc950b290fbe15887850b210fb618186fc8743023c335437f976a1da41bf887b06fe299c33a87b706fe19d41f283ed0ae60e821f6c5190b4624044c2808f0ade1c321d0c5a30a321b543368933011e0fba1bfcbb50ed20dfc44c86750f6e19d45da876906fe0e842d183e519b2224a1d0c5190ae20f941d083ec9a031a1c25f4cf383de33b615882c299d710cc4104cd9871a14642b886d50d6a2eb4336869107e2091425f476989420c743b4437f8cea1edc33a837f19b2252c08083e512ae023c54b866b8ae207bc1c6898707e20b1c335854b0d71173e2e785a899b30f9441c87b7133d1ee60f28b9e86ff1ee45da85190202168c2b885a90c760dfc2da8ee106290dfe24a837f0f59331e232846f14d52a060f782c88f7319d454087b78f5a193e017801b0c9d0fb62d183ec8e6303a415643e78e621edc3df830301121ee418e8179018e03141f38de9092a05ec70281df0abe) (q (ReplayFast.packedGroup 6 0x2ba26fc4df0f16069440d478b8fe21e2c26f881a901b01a40328d7508b233223c5c58b0b121e4400287c10916203403380651a9232fa26fc77109be1ff43c5849f1da62f3c3ed4ed389523b4a3c5c78b09bd3b4e76987028f17157c254878a89bf137c3fe4ed38abe3b8a763c31d0621008e1fe81cb00452f062538ed287df1ff47c783ef126b11a43f843ef87de1ff47c784df8af637fa22ac101103d0fbe3f883ef08aa1ff47c784690ee215b42bd855d0abe001430e87c10d7e18cc33889350f4a16941598e3f1c821adc0f280ff17821c0c2508f950fb61c6c763838509be202628a84f110113e562258395101214740c449359f1e1ff4234861d0d7e19c400287c109521dc42aa855f1dc61c0c5e08f1d126a1f6c28a8f93893e1e3a5e0c0ff02020b3c3ed43ef8ee21ff47c7857b0fe211a430e86bd0c7a3e4c17c87910e520ac416983ef00ca018c10d8bc09f271fc47c787fd08d2187435f8671000a1f043b8806519923e4624187fd00ca018c3ed8f1d01fe04040a581bb0e050b3e2418ef8856b0ad41674f8f90363bec6344cbf997e1ca23c5c78b09253526034806708b211444068729040a352208ac3950eb5000e00181149f13120c7c445bb8b4a0acc2dd4f8d856a0ca41674f8b8a4a0a9c29e47f58fea13c27c4c3951c653cfe2918f11872a1d52281c5031e95024601d80909d97129c765478d8a2e1e32418c0cd10613a8e2938ea29c67127c7884c738ae631ca1a0c58b05fa0d022dec05d0b79008e27b86610045389e713824d8b4e093479f8e329c4f1a9c35a86511c06389c1a74d5b8ade356a601c57118050a8615282a1019138f60738e3c986711fc6194f7d834e12e25f0c09317c13dee0448498982b0d4460a4e9d823a0bca00ec31d010e02dc05c8e9d0039026606b809897a3135c1c984ea8bf302e45e845c98bf21722280c5010ad13d5e2c6850a9d4713640f884ec9d3314cc11e46a38d46287a197c32f1d2f0c8c25087ae9c0b136468d4c5d81663a5a61fc1051cc92a061378271054608f21cec10b037a05ca197c32f17020e741c98523173e015426a8c3f1d3207d40e8845f150210421cec39d065f38142bb852318ba355419789590a423a8a702c56d0aee148c62e8d551d2627f47228e0484a708a41294c3f865e15dc2918c3f1aaa3a4c4fe8ba91d47287c4ac88fb135627fc7ab829d03ce3a8c7ad4d55863a371a6a9c241069530fe34889fd1d26354c61f89589aa73a4c34889fd175130fe47d89ab13fe15cc61f49fd8b4a168c4fe4d1f810e0c5268dc52309d91cf66a9873d1a35318e0cf831098bb3df42918f7a98a331446aa8c63048a34a2628cc510482092462e4c5198a2090c68f4f878c22125a7c2c0ad01720ab27c1c48d1afd3e0625884969eff193c1f440b5818e02d21cec52307393a6625384a51d32148c7bd839d97020e745cf4f7d865e116a781c0b11e053dee7a187df8fbe14f27bcc7df1e853c2e02a84ea8d5f030c3574e99865e129422dc0e91d310a363ef828c816b02d4156432f88b60cba0eac56503aa3c2a75cc02b1d713dde07681149eeb0a9c1384f73852208f27b8c3210f5d2f162b98bc49edf0bbc09a82f69edb0a541094f6b853214d27b2c2f706013d5e7ab89588d4727fc19489dc88b73dac02686a30a4615dc1918dc70126116c2918f6509e53dae22d8e9a9ed312842168ee31ecf3b7c24c4f6584c23d0a7b1c23f1d261a9a7b0c58d1ea215a2689c6c70d1212f25efc51914cd231645c88c5065223225eac1e703b906a65ef8bd50352344a7afc1e704413d6e0f38e3e9eaf2a7c11489fe9eab20e43534f5185723d4222dc45b009e1a8a5f7c11d02992f7e5ef8bee9ea7100474a4f51857600c27a7c405083d116e22d826101260c8c29185771b8e3d0a7a6cbc108b230427a5c29704253d0e20f84070a793cee25084989e7312c406185349e6f14644fe445b809e116a5efc21f04322f7a797c1af02ed116e19185230aee13b426b845a9e5b1f6c23087f09e0f2ffc6b4821d1a893bf608281af02e53b1608f814c9a7327a471f898a97df34e40d48bee800301840004c17894a39b207bc0f501ee15a20dcc1b9182d3a3660a86c318dd382e2508492935b0acc15889ac951323ac1028a8885db019405e834305d905e604981789c0b369c2c94dc7894a16da6d6c48d029935961998e8c99d7291c2358a7c975b02cc05883449503157c7694a1b882e1074797475785160d12257c5a314cd008634884a5063a00842ad85b70eae12ba4d3cefd0cf11d5e0e0841d0ead12be34884a50ab60c742db82b70ace1a44252831d1dc6126425780891c0a02cc0de875687cf12247394021863a1a442528dad00320c4418a829100423b1478383e68e1b3ce412b47078cee1c6a348c69112ee2a1c4bb8691152e1a444bb87070e1a168c34889770ebb062453c47078a36253a0c4c56d03111a464d386908dcf382c27146918e0e1b9c54786e714361d7428b85a30ade296c4a386b51c061a445404a1b8dce26724a5c51f129520862b78dc69027204c27146e78e0e1b9a343c6871041252e2b781ef0d6a23de3488e0305920b0c07f854f1e6e112a386c75d0e0f109479d46e78eba15b44bb870d08de1b9c4ab894b1b8e26a2373c75d0e1a11bc18e8315044e12842b685a30a2e1ad45d6867307ca) (ReplayFast.packedGroup 6 0x2ec05b84b08ad7145c6f0454f86363ab2281c52707322f221aec38d0f1906be2ad85af0b56021c0428d1f04da0232097c1d10a05045e09782f081cb045c0728b76822f22242ba85590dea1e2c3f640e58ad6045c1ae829b1112068c2ba8579131a03945288d7514060d3c32886530c661b043c040e5911226342b5811706ba0a6c0d185770aea10cc072846f14ee282447181eb069e1944347877f0a9e1392072c8890ad6045c0728d43132e1d843f281af082a17ea4c6c5750af226344c041178ad6050c6cf89970aea2af45888b69006a03b406981169a8722246cd411780e2171c2f68d43022e2dfc1658357060117ee2aa855b0aea17ec1ae85e31ec9367e44485750af20f0c3c24d9b8aea15e43c24d5994be07ac46d4a4d912607ac41748899ab215ac0de8889149a11c4080841910d529366ac856b037a22242bb8579149936662c08c7d19d935f61808b769ab315d42bc89811ab2264a4cbc56b025a2dda4c6cba513191a7e455899703d2240a2b5c56b0d3e15d45d28993131a35662388d13883225d2518cd991b3624fa2b5c69f020215ac41288891a2617ce0f58d7c8ad703fc34f84330b5a15dc2d7857502fa022c2b5846f11c629dc0f587508ad703fc34f84330aee15d46cf85f314621a7c219856b03d614746ac88e08be717cc46f4d9f8b5e16b40be808b1b3e15dc2ba8751146329dc2388a308ea314741f9875109d1367e2bb857514d629bc6bec51d0dcd35de2a782c28d3f1a7c2bb85750af22944526ca4d1aea35da34fc579130117162e2869e9aef1b9c28b8a4e9aeb15dc2bc88d3149a07ac4c04d4d8aee011c0fc81d303ee16bc2d587951bb209b232dc65b0cf929562bb857914aa23540f589828cbb399c0fc44df8cba137a664c51f199135260e084ca91230f445c248738aee15d443988909a87063c7bb48898aea2222689c5771a26263a69fc5171ab134662d681b5033e132a444c9930aea15e45288101110902be2ba8579019202bc3f648738aee15e4439846f1111344e080887e9463106451848278202209a525c3d90f291f162998e3c8ec315e443e898d0202292a37ac5790f8a1bd408087609717114c2288b8a89f7161427d4d118f621b4429e4ce998160fa2672ce431ebd32e61948dbd0696089c65c4ccb812609c2664c1ef0dcd32fe7798eda996708c46f94cb1803239da647c1eb0dcd30b629384ec856b081415a467b985a19ec5ee4c2d985a087410d8d2a985b346410f8d3e977b016c02e80611779246e2bc849f0b6d23f62d885b504d902660218098913f246c47e81eb113d2c660298444934330b44d08b18991b129c2254c8b810e0a4c71e4c838b5e16b40bb4c2d82c62c620aec16302ba30b2640c293047931fe2c282051f190efe20183be989334bc6b482191a8931161c48102986b35346d284f71b613086610816102ba3112610cc3502c633a25e0cbc11841310673f8c31803601e2611cc231906057c6474c0598fe057c6454bc1991a057c6404b199882057461849a182c2339249ac8ef115a07bc452481b83ce07a44d0480d843a315a404c03700e10b8e10b821305c6076a3feccb108b232b21dcc3d107710ece1b783f507651fc6019807083f70154018839303f51f6e02381f903ea102629384ea851f0764147821086f310241bc83c081d303a41ec80788f830dcc76f41758a4a05d23d8c297042d1b9e3d885410dcd1ec670a85928f4b15cc6a141fb80aa07ea3c8c20d03e90e062b1849509320e0476f462f863e18ba3b8c56f1e651ca6292878e8e1713dc6bc47038a3a2a52358c36d008200421acc19706b11726043808504ce1c2a0acc03501de057406881590b9201c2320c19108a23dda30ec3fb163117560718063033e1ac226fc3f506de0ec21f7c4b5030e06b2176c3e101c613047a741a5894239b2060ce41017f33bc78e4005800a1dc205ec3950a4e1d52002c4df07de03040d287f105da051c0a0845f0ffa187435f86710c66001405f80bd00ce01943c887c10e520be424187db179e1c6c38183850ece0d0c3d282f70b4a38fc2b2818903ca07ac404459981a21acc01a85d489bf0b2c1f780c1034a1fc4176845f000a163c3e081410906051c18087fd0c3a1afc33887db1e3a040438183210c810bb622f82ed0c3a1afc33880051f221f02176c2ed0f22187435f86330afe019c032806305621ec46768d1103ca03fc0a581a318920a6c0d4872885db02fc033806509be0bb20d2c1a51035137e15b82f2834b03042458c68818303041f7806500c605340d184df0fe21ff42348d130c3903061f787710b32069406044df8b36206a0d2c7f1034a03fc3fe806700ca042c381859b103615fc688861d055e0ac436487910cae0be417b8c050f6106963fe806900ca11a440d81a50272114422784b5196503062cc87f107de1ff40328063018211a440d8e1f021637740a940c18fe2030405e84b1101a137a2ccc7f10ee203fc1f787fd00ca018c00f80131e5a1f6c0888f1d0cf219dc338863b0d8e1a142cc81530346203425c45998fe2030405e84b1017e39043d2831d0c3a206c70e82fd068a3b8c2b3831089bf01a40328ccb1afa114c6bb43ef8abe24d41f78ecb0ffa3cb426f43ef87de137c22f806500c637740a685990abe007c0098d9f022124d63fe84df126a206a3c5c45f1782))) (q (ReplayFast.packedGroup 6 0x65c591822b16f901ce1b485770af202541d18b8306d60db45c48cbd171d019e358807280271ac429285af00660794137801105520a8c153823f00ce004c56c86c31676057c5924013810e04ec09c81230396065c009815b037a1b0c5698991150a02ba009c5790222004c0ca41cb8aaa156c178828f160a2b345b58b5901960b341404195832e072c79340678d6216bc02d855b05520a8c153823f032a2b0429c807d01961b0c3f88af902b6171c1058ae10f9a2bd41ff8adf031a1a2c142828315da2b940cb835900ce286c0e3420b82be2b7a0cac6b10a4a16bc01981e504de16b42ba82a7047e065418082cb041605f4206811f16762b642e98b10881b14e435885250b5e00cc0f2826f010e155c2aa857905520a8c35685051792103420a85df0bd2086c5af440d8aae1554282857910da2e745c684f716bd082e15385750602021c1518147025a082c3568b11172e2e341fcc45301c9082e2ad8197183a2ecc64e4195959a1b0c0b08b1c81e710341f440338cc203cc12c8bd30aee15e42e6857701e63224330820b05461ac401981950a722b6c1ff83fd15ae179c75941958d6200cc153820b01e6198412c8bd3047e1b0c0ad81950a721f341fc8b9507fe2e421fcc3f907d62e1a019c66115b2032c3308ad90cc203cc12c8bd3032a2e4c1f58b630a722e1c01980710b8e196429641958b5a156476f849481e71984105805b0b5e0aa415182a70a4a08fc1378ac9010e01f406580330d6201c436185c702b614e407987cd16ae2d1c5a883eb07fe2d34200819515fe0644345828505062d1459e819700ce3c9a369c04b022109fe02785770af209fa330c26116a5082e15182a7041603440658b271c9a2b122e6c0550745014e029811084ff0dcc1d1420b85460a9c079820b164e2cc47268259158a2f4c3d683eb1669082e07986b10a72155c2aa82a3054e08fc10585070a0a019c201801f0b9a0f5c13f8b471c9a07447578ad100a21b0c0b18aee84ff05fc02d80390cc2096c1308b3f16ae09fc65e8b4d102a01c2330c06b0cc207447118eaf00a23b12330c23f15921b0c0af8b148b9b100c2bb8def1bc600bc00d81f9168e2d342e6825b07d62b222e6cb570aee15e459f8cbd169a143c51f838d1451082e1058f3d16a5082e07986b10a720a8c1538b531c9a09645e985cd077a2e146118b9d16be2d9c5c682cb06d60ff410584f70cc117360798b5304b20a9c1518e4d17a610541f48b8515b20fac5c940f38aee03cc5f58b5281e715dc2bc80191ccd007e2bb85af055214942ed85df010a339a008c5770aea0aa41538017000e004458580f3003e0c0409c810505961b4c57f8b15164e39d40688deb0b9a1ac43f8809715911b4e2bb85790e4e004400f8b0b020a04e400b82a9161e1b4c5c24b0f81a2032c04b8ac48da70a9c2ba801f06020b2c58580f300222c3c1538575003e0c041658b0b028203cc0088b230d622c343698808961f0f2c40485c70bda017e5888e751649007e58580f300220a9c154805f003e00942ed8d4300d62c3c0a94d43820a072e20b81c680bf2c2c0798b1d0aee001c5a08011005616b42ac82a300be067c24a405f960a15542ad82f116d608445ac821b0396017a585c55b0ab235d45854b8b81a22de66f585cd16db1ac40384b0b9616007c01285db161f15d42bc8415082e1232585cb0b172d02a616580a90142063c3068b7d05b62d72584c57516112c2e00f802505520a8c54280c90ab615646ba4a858aea15e420a84170f0929ce4c880e494ab2bfc2298b4a932315d42bc899114aa1184234898894ab26442ba8d4314a926462bb8575132229542328a8503d623aa4c8c5770aea15e423084691ab1008e2bb8b4116da2de45b98b0516e22d641b5845309ee008c4c881eb14e500461548abd054e0a8c0084af188a6113c587411b88a20392020cb0b17122bc45c580e48023005c03c8577003e009401585570aaa15e429c83d91cd2105428280c9042605fc08d8b850aee001c0758b530aae1554282804118462e745888b8d16be0b2c02e811306d6072c27b8deb101e00426bec57506022aba6bac11b01f9350e232899a993b15542ad811f05ed2f267a08f3d04dd1ac635883c30aee15e41cd8b848d630a9c11f8bc900b60f2c1e38b97171a308c1658b77026a05040a38b1115ee2cec07686b30ba637ac56c825b04c22d9c5a98cbd010207343588b92992f100c08f8def00521ab25e4c3c30aae15542ad85af054e149455e8c230a7235343ca8bc90a0a09bc5c68f41078a2e5c0a4813305e5308e2ba8d7c97a700bc00d85dc97930f0c1548c409783006c73f4bbb82922dda5d5c5770af20e6a296c27f0a5929466978d4504362ffa436ca2710da04044bd480d98ca20345d54807900e2f4a0eac1d503ed282644480c8940732745dd821d192d27be4e389e90652281a4cbc9ef13960ca450548198a4209523f2c4051e0612c23c6c0e10093012403c4761802a009c3b0878c8f97168c40c47c78f8e119423787e48f8f1f1c23487ca8987130c611447b894611ec775498d810a021c7474889817602dc0448f808fdb00a46f747b58b12383a3c6c3191a3d1e2e2b085650a091bb604783f287eb0fd43764781856e347a3bfc087056e37ca3b0c1f50aca13b237ac7b51781194e24e8498873f00a400a839e8bf7) (q (ReplayFast.packedGroup 6 0xaa61c688ca85070fec25a844f0762196c23b42818652280202fc3cb07de38ec02f427f81060fd213ec0ad016e071a137c6b50a8e1382130c38d1e61096e15a85c509f508de7318f6b061d08b628e8519152d03c618f80f0845714645d4421b8a86368a0e4c1eb03920b22105c70d09c5078628b877083b715cc6e741cd8a8e37220e5c32302ed072662784e480d301a46328c530482317a0d6c31906c106561908ee4830b0a9c1af417f84a23944161413f856e046209dc3950892158c3ad41378a4e13c2092c6351c6d046618e8118823f119466041199dc603a479d4113864603c6292891a81d3318c75840d5833e12c2057c5650aba0bba054c2991e6901ce190836280d301a46ab82451a5501a612482431a41019e0ed8212807b038c01e4065847a307411b406389fe140202fc0d100e101760f0823c8087066c090403d87b230c46e940379a2a01e2011ca1913f60ca44ec401f93ae285c19489f88023248c48c8329123d002e008800b00462a9c01b8139028e04b45518ab9154a03942298451156a2aec034801e806f00445578023801615d4153803706022cb401181451611008e1538575006e0c040058b2d02562c140118aeb00c60394229845116e22dd400fc199003d00de0118063001615542ad803d028605240988ae1166e2bf401b80e508a6114417b8b331672067c00f403d80162cb401e814516e500f60118aeb00162cb403180e50256002c59685550ab62c14178845308a2065c5b88b75003f103c00f4033969e2bfc5a583f915c5008e005813d026e2cb2005c2a700160b2c611400b8066002c00885570aaa0a8c1538539007a008c282821702660b84557402387ae008c64b8d7c807b00cc008803d008603a455e404387ae2f0201ec5390066002c00885570aaa156c2d782a9054614942828f3d17923d0410982170032072401e82f10086106403c8abc807b05240a08aa5156a2ef45548aad154600f404080ed0d6617bc2dc836b06de2acc13f8ab680870b6c28983e1155d00ce5bb803300222af2019c033008304f457b4033827a15d4153800b06020b6c170823f006e2c340198b7d00ba03b4359825b04c217bc5b28b4f0bca02040e6827d045a00f42dc83690a721eb45cc850f171d00de153857506020b842ab85550b5e149407285390046141479e8bc90f2a10645398a548047374400d80e88017004411f800b1556008c5ae8b59027a04c45728b0101ca174c2298acb14962d6a011c14916b1002e0088023001600dc09a8aae806f019415380111afa047c00f8a851571002e011812502622bac0d18023054e0494099803702620044151800b16e500de03285ad0996105c0ce801e8017068c2d685af053608fc5398b411c9a09640be8acd16c203340b188310076176443985d70c1e17840058ba0804708fc0118043006e01040a48b050ba604fc0a48aea8083052456640378086008c153823f006e15542ad8b09006604f417940378086190c29c8555006e018c011855b05460a9c542801f016e017c61182f70baa0104578806701ca0334560406795e2039457c8aef15ea2b7c14180d480bf15542ad813d05e6308a021c037004600442aa855b054e08fc6be8aa5156a2a8417981830ba62a8c0a08ab908a604642fb86630a721ac41da8abe806f004455e85550aae0aa429c840307b2141c03c801b077500ce5698b0d0ba62bca011c0230022292c55e40238a7215542ab850b0d6209840088abd0f2a190c01983e1004500ce2d685af0552018c0218795027a105400f8f2f012d004e07685bc802300dc0688b77054e15d4180801105ba0b6c165801304b600cc35888090b8e17b4717805f043617845b3405f960239d458b403796ee0a9c2ba830100220b6c03982cb0026096c019803716562ca410d85e11c5e171c033401180e62cec02f8b77002204d40548b0701a200cc0e6823f0d6220242e3861b04562bea054c03300be0a9c2ba8b77060200440a0823f015e034401982a70aea2ddc18082cb006e2de4359405f854e15d45bb8301002204d40a080730596004c12d8033006e2c0c5738b2b17161aca008c01304b62d9c0098575054e2ddc039803304b60c040788113059608fc0e6805f01a2004202fcb2f15fa017c5894011802615d41538b7700e600cc12d830101e2044c5bf8033039a15d41538b7706020b2c11f8011161a2c8c02fc0a91ce9004601981cd006e08fc0088afb0456187c2e58b6c80230614009806b0aea0a9c5bb8073029a15e400886d302b60c04165813b035a182c2f8805e8277061401982a70aea2ddc18082cb006e12cc4c88b790231044e165812705c22b845738aed15ca034413e860c81e301cc153857516ee0c04165801304b600cc03580ff029a3b1403282e1003e2a1459b8b6516ba034413d860c80e70a9c2ba8b770602004c12d80850aaa156c15482a3025a01cc0da8df306b20bdc20b85e2815f2b7c0e682cb1cea17bc2fa85e50b7e08ac089407396ee15d4153812d028e04e418082cb0026096c019823f00e62bcc5738add13220734057815b15be39d407885f5060e16fc089caed05b60df457240af898a05fc0cb8adf02322bb4054c5ef0bca08aa039cb770aea0a9c096814706020b2c009825b006600dc02d823f14e62d945868081039a03b405481130bde17942dc8073098a) (ReplayFast.packedGroup 6 0xa2413448099012234a56ec4d507322b720a6cea3029a13ca584c2131e9636da582cda713fa3a4c6d14105820a2fba107c58d0a66083c2834b0387aa07e46434b0194b611a45294aff8a3226a257ecedf06fd2bee729826c95f33e2c0ac818495eb13640834af18856126a577c49d0b6d2b162d28ac495d7031429a4ae786b6102c7ac414f829e054c46ac04518b5209e41388d495cb02c47764501863e1402570c579084a15a256fc419082a035256ec57914962aaa56dc41508360322177ce5f05dd234e469846911a92b66292853c95af16cc29e4ad386760cf40644a3f947e1a9a3b8c2690ee209b2568cb19088d062e201818a959b067c06442578a42095a0d6c3310359121e15d8e9c832b0be42438194841b08347ab400582120012565c5a3152d2b162d189f6886f0ce406442c7884604041638436958307946844abf81fe207c4d44abb9372290c2c0809d0a3a0dba520c5b10a7928b65208a2c93c707ac46849df838201ca4d8c1010fd106560e08723032a13ea435c86b10d10a064f189b113c60a044ef49e393c60ca44dc4ab78ade31e255ac1130d2128fe28e8a3e955f08a461b4aad8166376a494c38512a9249e4948469124d286661789a8873b129c1ce810b08fe06f44aa804f143121ae437846510d521b62bf836e8137036c04d46df83d21b7c14e86970c3236ea002c00510d9217e002885e885700142154107800a041a306c0050c1917de00285f682b300140ac4195800a065215cc005057102a600280a88a9f00142a74aab800a3d82554c0051db128260028a0883f700140fd47c5800a1f12553c005191508ce00282328543001415041b9800a06e2552c0051ac9286e0028a1a954700147a84aa1800a3a7a54ac0051d591cd600287348efb00143be45db800a176a542c0051d7529ce0028dde94ab001471240c9800a0322018c0050061292e0028dbe947f146451f47fd83ca326a2a1c7fd18ed086e10d867482070e342df85410a86093c081418183023b6a225c1eb099e0ac46818bf2813b168c523404b813a1b94025844a9483119451b4a2b94560e345204a35863a05ea3b4c0050ed23b8c118842a8747108c1d14a2988460cb2406c49f1ddd201e4038163101928861948d531b7928660bb87e102e528061918268800b31a420c800493f7219c66940a1814201c22dfc51d0b7d27a623f8f18930f168c115497988b2337a4b6c21f17cd06fe4338cd082f306fc0bc478b83ca31d23a8c3890ea117562be85811169142e2b285610ace142c789878a80bb0a4402e42c58baa0b142a5855117ed2556253844c9247037c0a280490899247e29184851e0104ee241813a919f13640e884ec91970acc3198e3f0d6e07942668d1a8d3f28c434f42db85b60e1c4c24241848231323edc07d010630e2104c31b061d07e60e887db1e96011c0fc820903ea149c29e410d8afe0432439c4a3089921b66df844a90cf219c22c84511b0d219e6c484531b1d217e2b4842b885a10aa40ac1bd094a072a215c42b00611f6e32181d1008e07e426a87da9013119423788de8fe3011c0fc47cd9a1e342c27b8cfe8f9314ec02984f086130bf42c583088ee301340fc47278b4a27fa0fec7c903fa0bba38ec42d01f91c5e4da89cf075627222f5c5eb10bd139626781eb09c91c3661585908e170dfc2f04191830e064465a46d3944222bc361c1e903d6242a359cd830e163512358c99508ca262a256c49d095a125a306c5270c1a3a8c39a420b8a3e0a740f4820a8d5b113c2288cce8d1725544a6851b152919860f28e3e8cb70aec73246598646226a31ac56f1a7d187e2b68bb88c3b15f42c9461b911a11bc43d460f8602053a0a6c2bd05e50446088814c8c1b183427543698a3a0da2088c02d003604422fac5f50591183676c81f309e517de7518e4a8beb25b442f810113d117ae2f588668bdf37e402945eb8652215a2f4c101181d179e2da85b3070213c2262c9a910b604044f242c799de0b1a02ec5610ab6159c02e410d8b02272a083c107021a00c20c0c51d1a81056607384c480bf06040ac40398072017a129c51b04a517961908be0806f038401b40cb81961fc20bac2a702e9178e227861c803b00a400e45cb8a4a172a2f0c49f1dad0af606e8eb683c70af40f1432d8ae20cb22efc5731469176628e8f228bab15c44c345cd8a3e1c5a00ec0150039172e18f8f748b8f128466b45c583ee07e40e988fc8a5f036475b435386a616da0c9c1930a5d16fe1c6846f197d0b7616e82708b7b0e146dc45b989063baa210c4210ac63b7421a452d834e17aa15ac585056914161dc85088a03149415382dd1ee913fe2c48bfd190e2e7c14b8714832b0c84745819489f712946a444e38aee1c72262c407015111de2928df0881b15bc267851d1bce31121fcc4a318650fd62bc8f1a87df241c6d143bb840a352a0c2c31f03090ed6503810110cd095e0478dc304ad0ec618e81a485e709c4133831b19010a561478217052a0c3a178c63b175d019e17882f3052a019a1d1c5711e890df62c0836f8ada391a1b6c61504450da60f583078ae61ae42d486930c760c1a1acc51f03de1a3c31983079aee138a170c19d09610b760fb81f90a4a396215cc56505760ae439a875a8487022c121873c8317062c6f742db92f20b361c689728553232c1548387119d))))) (q (q (q (ReplayFast.packedGroup 6 0x26a41588581000a1fa407f811f0b261afc31986c70d121a44334815506fa09bc71b849f1df220342dc845f070a02744608005135216042c986bf0c6633b40f286c50cca047c76188a111d236e4470426f928620ec5e7892f093e16e41a641559242283c4328bcf140a1484047880d070a0fca08fc58102aa164c35f8633000a23044d482b10fd203fc08f826f0aa6223c22a86e914b9154e15885810fd203fc2c986bf0c66332441d84550dd224ba137c26f037b0ac42c087e901fe06f43b3426f8b02164c35f86330c421af431e86c90cae043a08fc8c1000a26a40aa8f2904de1a4408f426f9e5236642c085930d92195c35f86210c6628b4469837c82ab23040aa8a148303164c35f86c10d1e09ba0aac8c1000a248466489a8800b16042c986bf0c660014460858f135236640f28155030216fc22a8e051d860c0446c82150aa6298a2dfc8c1000a05540c089a91b3207942c78e051d8620ac18082150aa622520c0c5810b261afc31989a9103e1a3c360818108aa170a0c0c181111e21dc219851d04dd05560aa85810b261afc31988c11352207c10dc0ff0dd105564c188c1135236640f285810b261afc319858f043616fc0aa845514ae2f947028ec305360c0446c82151891186e3ca827082ab055446080050b02164c35f89a90b7e169c10d85271b320794338888b10ee11bc3d288828b7f086c29385811306164c35f8633118226a440f80ff1b32079400287d50b7e2a3c2c085930d8e1a241a645bf935236640f285810b261b1c34486bd0c7a220c4458469096e3b0c254882b112a31fc385885a82ab086c00288c11306200c2c085930d7e18cc4d486c70d12055430d85bf10ed200e4c188c1135236640f285810b261afc319881f01fe086c29387d50aee001436386890ada2264621834d137a27c21a6c1a706991f56241839509e2158c224434d946612f210dc005118226a42c089830b261afc319811f0a3a086c447845514b9086e46080051306047c28e888f150629d40d38469069a324c4fb411f8b02164c35f863313521b1c344811f0436055622a8a5702aa293a10dc61b0301047e2c085930d821afc31989a9103e03fc36386890d1e0df42a3811f101a3be41c2845f09c20024541415588d2002208fc88f036a09ba04ac54d087100162c085930d7e00144608633157e2052002c11f0a4e00142c089830b261afc460856d0436169c04a8a6d08ca05544d440958a4e16042c986bf0c662afc36486570d8e1a243388621064611bc4d48d9903ca32e43d289eb0fd602523d2c4230f4a1c6a10dc005023e149c2c085930d7e19c4460821b14da119438d8385135236640f284f109420e0210dc5270b02164c35f8671118211bc4d48d991bee086a2dfc5810b261afc3388d99163a086a08fc5810b261afc33880051182047c11685be823f29b408f8a828b7f16042c986c70d121afc338846f0b7e200c53a8f1d01fe062404a8ac4800b23043ea8a670646163c3b580048fab23044c68a57149e2cf44d484690faa16042c986c70d121afc319881f031203fc2d2809513c9263646089a906461dac0858581045a26344d8c45f1df126362c986c70d121a644fe8095151d260e4608a1c8f4b1e941c284cd09e1260620c832e92eb0ac44d84923931a176c66580c890eb1834197487194c2119453c47f58b6a16cc3fa486990d211c4235898090d325d423289728d6f163c0a844ab926638dc46e447b90e221d41d58868889b3b9c7be415188f60c040a84429966626042348982836b0e14406415585621ada0a8c4a308fe11340a889231619054623f84ab02aa054421481b502412c3e58785928a57168c2954b0f8d7e28862b68caa937b127c6e546b78ce2108c38d8b0f0d6d230628c88c086b710947b3835a918316042d1836e821f33b4460810f1c6e26f2460c8a31442230259ec51d14b9170e52e88d9043307ac676410f8b0233b42e1821912f90426087810915510016253832f166218341ca8ea303e6001259cc4bd128528b66798a2c83030604447452b8a361a9a27cc4d30a560ebc27c4b378a4224721bdc3bd06f6111215fc2bf1ae92cb62b98caa8b7715cc2dd410388de040a0bcc31f02f1073629f81cc8fb700b47b4430d80fe1f6a02ec30d00b928d62b98e2684df15bc137425b8b0a096a13fc06104fd098628e826083c7009c0f141e18b4607820e6c5a70399090e14d82428b3f16942cf42339d5608ca516ca2113ed26f6194891c8303060443b43f58a4a0fd23b4cf5915ce0fa225cca2d08d611c4529409589421d9c51a81a3012a12e425487688397042c25381ca937726ec59689bc937711bc23489ba966b07140aa4b3388de32da598c3951d352cb623289c896032c042378d1c892f126424b856718c52bee18f852515f605d2595c31b005a005c54a43a586360e92285c55b0a152c566638c3a91e7168c257846f151d1c7615f871c87ff1464415419387fe064a45ac5a31131228645088f3116a148458a4b2995f609a2592c10119e12c8e1c2821a963b079475f40d981b209b258ccb191e8524ae290851912552c6606e826c8437086c58bc54908692c562d18f2a91a716942d1891c80a33d04469404d809a01440be4b1389aa321c1b8841095bb0e4c56e4b0f899a3022586c64302a917de29385f69617168c47c48d38426) (q (ReplayFast.packedGroup 6 0x100425643ff88d629c213ac31f04e214bc1b341ed85f2026e04d84a11ee200120decb31065d06a62038e62821f148c2bb8dc68137026c76181ed1382043c58789c2821f001408785cb0baa0c7c0d4809b0b1e148c2bb8aef0f09043e04d8ec31c0a08540f681a9037a170446e887b1266043c53241bd813600140de85cb0baa21a20dec09b03da3b0c4e089010a42222a0d4c0050bbe172c13583ff1d86026c0f689c10b221af431e8e05042a261c15388d9037a09d40d4897d028e16f22efc3ff1d86026c0f689c10b221afc319856d0bbe38dc29588d88bbf2cb449745d588363adc74d41ed8baa1194238809b03da26cc20c89ba8bab17540f6878910ad17560f683ff08e211bc4ad841912bd0ffe4d48519113907b61ff81ed15fd0ffe0f6800501363b0c702821507fe2274761858f08de211c42288ab1332106c74d82051d6e172c62b808f12050ffe0f683ff083216042c886bf0ce225fc6fd899487ff11c42328d1283db3b0c7028215000a07b42c085930d7e18cc15887e902020ffc71b857d054e172c135867a8afb146441d41ed813607b42be85810b221afc3388b231d3515f6479837c83db3b0c04d80050afa16042c886bf0c66115435e863d105e225c10281ed12fa20fc0e285bd864e18ba2bec58f08e215f420c886a8afb16044ba41878202187a0aec101181a1152087c20503ce023c625409b9662026c07880048137205443c809b000a15dc2918ec3021e11cc0ae892b0af9057644788350a421872087cec3000a148c40a809b10f215dc45885930d7e043c511857c821f15b444785210fe9026e2b685d50136165c35f8cab122d026e2ea885b013622ec2c085910d8e1a2425b84a9117e0df204dc85b0baa061c2de8879144624ac76186d10b02164435f8633103e026c087851912a220ec102815c8bab216c0c385210bbd07b62c08ce31c6d061e42d8ec30baa164435f8187165a228a0c3cec30baa164435f885b030e2cb445b4187800a21e442d8ec30baa164435f85210c66207c07f8ced03da1b1c34486c50cca19a42918349110620cc4068385112a12f425b83cf0dda061c72a48958b4a22f418c891a90b7241c44e45bd90f2205476185bd114223042bec45f112a231c29f857d10b5231e2c986bf0c66396c2a5836e918321e445085bd000a3b0c2918577106a18762be856d0c3a0dbc35f809d08e61fd2450c8a1121622ec2cb86c70d1212dc25485bd11422ea445fc5a30b4a1c2c48e48bb8b2e1afc43c8b2d128522862de88150bbe2282458c57d0b02273a44ec56d113922862b685bd113b165c7aa86be8feb310c7c989688b7b21e42de8521124e21e42398a228b7b24ac2908519122e165c3638689102a1b143328907000a148444e84bd0346146435e863d1d86160462380ff12a208144be832706c624e42de87f4913b21e45114895912a11cc04e837d1219225648885811ad6311a447c8ff08e6240a2efc1e70bbd205676185d5102a148c447836f0a961fa407f8ef901fe203404e85a50baa164c362866510f200142bb8385087e1e3c45d88bf1b7222f2447cec30baa164c35f856d111e1464451488f8b4e3d8a40ac815111720e41b7488397520df44598473116121e6251800510f20c7c2714879800a21de1fc84051efe3d62432c5650621216e1be89cf08e626da41ac97b08e62662140c99705020eac0114833813a2ea2415c1e71b312056290889c90132c5c3534807886a395a401c519166d172604282750b9101a604380688ff72aa442f45c998a21722034c08500d219ec2e447ef906a20dc6fd88328fab27cc4f3846113d91f4629289228e07146438147c78a4a02cc151829116511e966148a5e8eef202447588e308c2236a1ddc3ab07751b8632b8a2a8d9330846028c248d73150430946b7870e290a347c46310f11a0e0638c7a8707157c2ae838288631ae460186750d2610c2194c9f514260ca44ea466f871226fa32bc389070e297a30ac7ad0935143e6c68d5d0a1e364a309c56f1931170e3e387d90ff611843f7400f801e30522dfc8071405136629184d909e10d361a68d7e853f0a7c39c43f39c423cf41af435b894637c213ac2750dc22f6c10e8d2884eb34f44b68d1680df09d4037429f98362be2037c0d3043a0a7c309806e86a30964764400f86a2003a1a6c7d117fd09be341866e844b031c71c41bd938623641028a6282ab18541124151884a0d6c1b98498821f11cc25e8dfd1b810016087800513b5047e0d38776821f14642b685a30d6a1b040868592800b23044d48d99000a079c2c082b10fd2043c08f882b0202236208fc8c113520ac42c087e901fe055435b811e800b23044d482b10b0200143f480ff021e055408f858f107604040a8892e821f230400289a90b02260c2c986bf0d7a1b2431986210c7a195c0878155118206f44d4415582aa230400289a90b02164c35f86330d92195c35e863d0c42043c4908e37118d05564608005023e26a42c0859305621fa407f86bf0cd218cc67681e50d220554363868904de148428a894310762f3c0d3892f0faa24ac2398b3884df2304002811f135216042c982b10fd203fc35f86690c661a440aa86c70d1209bc71b834d07e62304002811f135216042c986bf0c660ac43f480ff0cd20554363868904de154e71b882a87e7115446c434d9182) (ReplayFast.packedGroup 6 0x153a27cc64f15f9070e18081c30c5d13be0f981f100610c5e43d808f12650b8e5508316849f148c60587ac80c70a5c171806305ae142a0c0c92d11ae26120bac10b022605d2027c055009e2a020bac9b109ba3ca4277824f0b4606040ba8ba8849f26a4647824e89df1b9c50c44d9809a0012262c1e50b3d130e2b985ce8973133c27e44b18d5a27ea0c5c18b001d12b63048448890f3c0c308849a88db31f416443df87be13aa082c5270b1a1d545cf84d5160604142fb4069872a01a4275444d8d92130c1e286f488973d047b6830e858f158c2818a4a81b30364594413b83ce0b1a08ac523022a04ec5e88af4887316345c08ec3162601543c844318afe263a0ebc4250af2359c0eb43ff88da28921fcc8931346040453043f58ade336219cc931020220f2196c1eb19350a1633a854d156d081e2b78206849f26a40f788a2844b12fc19c41ad88c6089208bc2b70662045c0d642258846160c19642078862151c2a4824f040d02be4cd8ba5131102a61c682848127030c575408b805e2f8a026c36509ba01342bc84a701360ed464482a70e520ba404982251f1602a40e5404d89ba01340578290809b0fd41b2809b03ca137419084a503820134280841901161d4455d43f589ba0ed60fb809a86fb315c27b8c6a86e7362c27b8d468213284c503810917690d9628e81b503ca0d921aecac7028e2b3a0dac1b506ba21b41b941b5836a01445654373836a014453c435d80a208b219cc38d08710bc60f48254836b026c17883390a3a09840c080ff03690ce628e884d12e206041c2838912fe0dcc29f8593093e109471986c71046117c344844d13390bc6175851d191e06041c688dc85d714741fc81818ada06042a0853f18f10a464ce810313150a161c48a2684c3187c29f854b0fd1054624f8150848f160c27c414d8a4e05320c9c285032506561538afa831302dc57841878ae6112a049c093048d05e6238878882eb117c49440af867207ac11680af09a22c0440940af951e040c533409b81360fd402880af161623b41168188815f0144057822d191d02be5658a87045a1d7204dc179015e0bac0e084a5063e0a9c0ba87390c5e026c1488347180e346411a4179815e0bac39181c10e7205e431740af85d60ed405783f50be620bc46e88f902020d7413082f10d2d02be1fa82eb030e0e7417583f500a2061c1168acb14c20df405789d7032a290a0bcc4a5063e05e46038aa5080a13ea0c3c051045a224c1da8acb030e29820c4c18911c90fe61c6898a87eb01444d1851d10720dca1dac31f07e90dce5ec836e86bf318c258410f8662043a175c05105d60d7c7948cc9191e229a1b2c1cd0d720dba1afc05105d622bc36181cd1e5215b46f38ba113510bae02882eb129e268c47881e705f234ba181c3030e910ce646e810311d90bae19c805105d50ce61af86c300a20d940e68d5b0d7e0ce21b2c6c3039a3ca41be891886bf01444d189d71056253a19cc59319922e9a185c38d09d10bae45388f1199222ba174c1bb00e50b9e00c821483db058c654412386420caa083cf5d084a2aaa057c471070e07b2028cec300133a6c02880af072e002468d8e050aca15742bb87db094222243fd40af82460022028c0090b1e2602004c009015e2cc46d385930d7e28846754009815e2cc429180511b4e1644363868905d20b9c1c284f109b2135c083800906dd041e3e581068013146450e889900122a3a173cda70b221b1c34482e70d8a19945878a9b148e36e454742e9815e0ba429184f10ac627a2174c0af09460542083c10710190b9e5388a0b0012221a13ac5a314f907b62b681ed0d7e164429f8a3a83db19c440440af83da2c0405741ed815e106425c40af815e3a6a0dec519098902be0de8da717be02ba0e2c51913c906f66d383850b221afc338871b110e1e244ca4109876a25c2057cda30b4620e425787891131026e19082f90d0101a62b181091919014604d81bd00a201a47148395173e1454057833113fa2c045d44069813602bc028806906aa06f419c85231a363a6c7028b090ac6157426b8397090e37a4258861480d3026c0578051066e0ce42918e9b1c0a2c2456d83dd00d102be761809b05f2148c68d8e05161202ba0dec41900a1043e17c818480a3043c1538050823b3d6471983730ed10146028813710ee12e4028410f80a2047408781379d0a0ffc51e411d80a2026c2c7811d0f0a0c84173411d8b1e01443c2809b00a2117c17c82e7038a16cc2da814f023a0e043e485e70c862cd2091c58f065d0146761805081ef03dc3e4405180a20a9c04d8ca51609019e290857c80af194c3e0849480a33b0c2c78057037a026c033805105f2149c18f8269030a09d426c8f7280a3149c18f827100a2157415e8136821f11fc1fc8f590f8238ca033c09b03da0bac58240578b1e0cbc04d80570a4e0c7c13482f91c0a06141988f7280af163c04d81ed05d6381411d8523021e12346d385c10b22314435f86710fde015c2f784c303863d0a02bc57709de158c2b2855d09ae019c08e85e706be0d9c174812b0246172402b803085d70c64198835e80a31d24118852706320cc415b80510dfa0bdc096862e821f148c08784f1093a0e02173c2f90615043e1738321021d0b9e20e80490bde026c2bb82f9038a0d940a5833705ce0bac75280151d42))) (q (ReplayFast.packedGroup 6 0x836148820d05e312246fa420d852211b4378881105223bd435482f10e9e119410687d685e33bd4355862d0a2e1c9403e808105e1119623286ff00fe01f43018ed10ed91196408876d08d2119414884a5064212bc4028ef50d5619343b187a3066a11dc2ad8a1a895f015c14844698e9e20443b6829108d211b602b880488d301f40408ef50c461732232c76d0522070431784650f460a444ef829b064201f4040874f0e4a079c0bf82af062111963b186491c0611943a78f5b0e49119614881c10c5d10de7748762852301fc03e881d0aea37d4148899d091612143f187bb14b61bc409186f71da2381c6fd4291852215d421b86f102461c1221bc3190de2246c3b987dd1bea117c03f807d02023b44300867308763c7424586c885230a443d38df500fe01f43b987050ec6192c30184851da21f72148c57506421bc4195417586ca05d428f8b0110420a4219bc337086d09c672c8270888700c45508cb288631664588425b84b626720d8c5190ff101ce0d880728763103c35d40c183ce07ac518889f018224b215dc1eb05750dbe13880470b890d6e1908f4685f729ec4ec8a65148a108c23187b685eb225c0808a6485a32584080885084c329cc1b14137826e09841688057073a29f43948a7885a3098422f82d10afe21b42a588391ad61fa2168c519026e147402b8a9684c3098423284af05a2147443642d184c2119425782d114ba1464436426194fa0b44358887114a6145c31a843304c10b4602b8137960204564d880ff021604dc17a89a9022a1c8c168411581fe09843f5851d022a29d217ac9b102161ca417a85a3136203fc28c836f04c210c217ac5a3136203fc02881e505a214640ca899485a311a42bf846d13390aee0f3893684b738fc4fa425985621b3440f424b899e08640f58c548393040404ac1eb0592072404a8638829b031c02b814c848f0aec61f420d8af20d6a104c4db0419041e2bc810684070c8c3e841c38a421bb20d6c249049605aa0cac56d05f5031e29180c682f33de452040f381e6149c0ca8179018f2e0476184ff06e2031a0cac9f5133a383c2ae85891a360ca40f28a8b13aa38fc318863d056a23b20bcca8b01e626740bc8301077e1f940ca825914b606b42c18585139106b64fa81c30a4e0efc4d681791d460854101833f04120dcc0d642098b4a15cc266854d1a3613ac46581e5070a18fc71f8209056a18e422f870711bd06b60d6825b11bd06b62d28423035a16ec1c286310cc21a32101c9f5038616942b987830f0e22cc4e4871708c6108c6d58d4b1b52232c1018135029205040a3869b03223d342a18d0b13a2040412385d484b326744d689f5032a03cc0bc8301090a247c2cd81e5067e15ec71f86310c7a2754104c2d1056a219c46f41c38b4a15cc4da88cd146e28e42c282b50c7e18cc4658e3f0846079448f8a5a832b03cc29381950d1a1d6c0f984d7064e0ca40d4831b04650656079899d02f20c041938329063606544328d1a832b0ca418d8385064e149c0f281f30352082411982af0ac20e441c98a5b0d022f0c4d383290e360ec443e41799d4608542938d45000a05e42ce85610aba346c0ca8d6f065208240d4c259035214f20cac33f0d060c6c11b86ce82f32a244e9414d9f16101c17a85e70c5d03ce079829f05fe2a42079cc1b0a4e26740798b811d8607947c585310a6618240a6862f13aa16040bc83351e0627d405e8b010e1905e6476831f0c86138c2c782a71836032456d80dd065e28f44468179088616fa0a6c1b30f8903ce15381c30bce0ba41538f8b029a07cc2038ea31836149c7a181950c1a0a4c01680c901e606cc31785c915e1070e14f858f0bce070a0bcc17914b501a629180688e531ff40da45df86360a8c2ef472383ca06d20aac1eb053a0d640aa4715871214740f58ba304311bf67398523170213fc1e98371018e2e7a37ac31f054e2c62373c63304310df61be8c7087032e341e38b8486eb10941ba4057893a148c02b838109d5015e0a88523093a10641ba805682a310940a889e88da72a945698004858b040416246cf874a14f2364c387146d1b0e291855d0d9d1af678584ec896312c44b146b988a236aa1d4c33507511ab60f28e3f15fd1a0622f859b0f090a1e0e982868ceb1b4c478894f03ce268a332c57d1681194e50f8a91034e226a327c327184d04962b981248c833c7c34b863b0586152c183461f91d62844546894513e615044cd461d860216f63518d6e814302dc2de8030807f00fc743865f0cc637ac2e880a11eed10a63208ded0bc505b6076816c815f10a405742e1880a0b8226fc3c909be032a304c8cf1d9d181e57b85b68bef15cc2d285a90c9a167c0f281db1d060a6c11385b28be7104c7b542c58ae20b122f7c31f1651179e7c584071ed5177e117826c80d301a419740958cee02522eac0d10c0d173e4958e448963215408089c4837f12c40df40c5818a08d420f45c9880a2b322dec5630aca03f22d9c52514010ce619c89088b1707dc5a9857d926a15f440d8db5121115f6477881b129910460f2805085f716a469d836e822f162c17d81171c21031e26a858908221c5406382971bde2ff22a7c2051c6e0a746724549838606122a0c29d04a514be2c6857715ba0adc752425383ce094c7288f5a8a07113c22c8cdc8a03121473944fb83e6) (q (ReplayFast.packedGroup 6 0x218441288371086153c44041d38e6214f206dce8901b63a9c27941ab87de1c344018ba8832720ec3c4892e820f064c3dc80bd020e028c35f86331c7e17d205ec0bd0872041c05186bf0c66135402881e51c7e06ac2bb858d03e20b1c735856883571c443d081370455064e2c7832f017b13540d58409070a041c02881f1032602f405186bf0c66079416182af0aa2152c71f85770b1a19c42b686a7026e10d40e2877f10bd06ae0d5810701461afc319805103ca0b0c2a285510a9619c409b8b81070a201c34c41ab81461afc319805103ca041c16480ff1e2216c42dc410789aa06ac2918bd10d7a041a0d5c0a30d8215b40d5851510721ad20d5c0a30d7e19c44ca86b113161c6c1c28754832b11cc52d419383e601420c8c1f7036905fe0ca853f0a96373207bc57701ed05b66fc8a590581004e0298dac8003000400940fb8002064a075c0011c55032e26a8d1b09aa03ec7ab8d7902da0f0c27a81f917fe101c5c08e951af60ecc33185d101d602140658c6681d703ec6bc83c309ea05b42038b811d2a35ec1d9865f1bd60e5c1c884d5041215dc39a80eb155503ee26a80fa82db13541d380fb87a21d6a075c2cb01d603ec6668e3119e9059e2fc8212828b0e3404a413f882639ba095c31903aa0c3a091c68301a9043e1c482cc8207147c18340bf8f2a0dba055c1ef040d029e25f8f48814b081437381eb06d9027e39e8243048a348a048c0e300021e5463380791cc201240228d2f1ae632840538d81014a35e41fd809f0bae182c05f8d7f0266051466681911a0a26840768459019a024441881ab015635a411f834904e60ab205fc36b08660f142148283199a04ac68240a580f2006c0528dee814f01e400d80a70db235e2053ce610f2a012403c80450206029c6508d731a5e02fc22f8433078a2554468897303ce07ac492868d1485040e6508c6702c233d2053c079003610140538def1af1029e0248d731cc2029c05fc2ed1afd029e22f83c50b4206d443740a5809235cc3ca8c6708020fac6bd409f9c6a17c42f18d7f026605b4666408384e21fc2040cbe9182213dc60c407f817e0b2203ec0ff098501ee2b885a8800301ec04080a50d7e19a400082230fa5000603d851d010601f43348f15084a27a403d8081000201fc1a480050fee040c04f87d30b2e1afc2ff86211d821bec212813f014d020603d800101023bd204fc137000101ee40b800100f6020635286c1014501ee04f880f1016000403f8349000a1354761820f00f6020c0408e2d049e357a03dc52309aa1af45c08ec30aee000403f8349000a163403d808301020adc1bb885f15fa074c6af409f8106020426985190a2101fe0b3800100fe1f0c3b9872b1b821ffc02b810f03d6027c40b410f8002059c087857f0fcd043e2c9800080ff1ecc000807f0596013404d8123101501fe3d98001013607943c9812303ee043c03f80810ee607743d34123810601f42bb841b0a46048c729824f18d9059e3d986bf02ce189403e808102fe03c410687650e8e3ca42368254841b08e4312807d01023bd43a585cd0a3e1bac12a417f8c4217fc0bf820d05a61e643b1875e85a719a4111c0831de108360008ca5009905fe000807b00fe020c03e80810eca05fc3e78ed10df21284378878f1586171c2ad8b211636102c76387bf0da609742f2417f8eca1d8c3ce416782ce05fc10682230002014402b852305a6097437a42d38aee148c3c7830d04a312441bf42238002014403f807d0836394c61e420d80020a9c2c7807b05d20cbc105c333066a2b6a0bfc0010a4613e40bf828700a105fe04180811abd05a6198874906320d445f641678f4e1afc3108464814f26a43b1879e814b0004051c1370b2d027e5d08f0d1de90006000820d0e2600041068759086e1dd40b4873700fa020471b81e70c6e18a440c400182d2059c396816902ce1c24105816902ce00043a18ec10c0219cc40e809f0e660c2439d8bd70e81027e0b48167041600043a18ec10c02380c40e8ced08aa08640f2873b123e1d1a000c16702d2207404f80a70146029402b8747068212243998e7305621c24407821903d608142c284cf0c6e18c434986170d3a18f45f884e5044613f416985a7078e000422b818682cf1cac105807f00fa05fc0b386030caa191a0bfc17f03ce082c0d3899d02fe079c0f480570ec905fe14e8437041601fc03e808104a2189c3158e030c063b043b98ed102fe0b243c3821b0ef511b60f3871e82ff0ac403e8081053a079c0bf41698ee605a43d3831b041a1ecc105846d0ffe3b0423b86010fba19cc0808f1d0fe511b60b487a706362074378846c88ef1bc448d420b84161c120b4c20b02d21c1221bce17103905a640e816908ee1ffc78780ff086d11de03f807d0fba119432586031da21dca0b4c1691d8217f4322846482d32074105820d00fe01f437787590ec6192c3018ed102d2375c3d5446d893a39b2105c20b103911a63ed88748417082c234869108d21d4c3d3807f01021dcc5ea872a886f10dc3b94469864614940d244658ec61dca148c19f1411082e2528f09041a106424482910eb21cb403e80570eca39cc40784cf04161c3a148c48905221bc460b4291863a0e743a982910f321e5c3cd84631ce60c743cb879b00fe203c1df83ab19ed0a4603f808103ba07bc0f380570e3d) (ReplayFast.packedGroup 6 0x27405186bf0c661a9c28c8017135208344f040b19492028c35f84dd0ada027451f40ad81461afc2b686a70b4e168c0bf89a8814311c40ca409f8292024204bc4631dfd02060c385a70495016e39e809f04823182027cdd50ed1008e70b80811df61bf4027802300ae148c02d40818312008a02dc6110186024c0e94023804638040278efb05fe1b0c2ce40239c2e015c027805b08b6148c37e8d1100b6013c35787571f0a02d42458e0f01b6093c780855d03ca375475c86bd09d60a3414386bb02420f7404480a1132e008c22e8c35012e0204227897881433c046ea82e2810313dc6a7837d0102140c26f409799b63a4c04b88af1616331445c40979b52114413a893d139604944ca4089837e29ec03fc3731b2d016e70b86fd00b601fc707824f0abe124a03fc5230a7a101c02b807e80b7016c02b852302f1016e707824f0abe126a029c1bf11c9013e29380530ac60074027405380b6149c276805304be385c29e840700ae031c03fcc5d0a69016e02984090b6a0f6c2cd855f049e1262029c52700a6016c707824f0abe007424d405b80ae0dd43a2848680a7149c48d4049802e15b405180510d82079402486b502fe25aa024c58f004a015c02881e5002e00b42b68053017a04546d380490e1a3cda024c0a3027e1afa012c14d002e00b47518527004a012416389ab13fe304c2cf80ff03ca30b427983990cb62aa2024c0170091014e4fe80a300a21afc0f286330d4e2bfc71f81bd059101264d589fd13fe053444d85e914d1009601280bb015a08ca012c049005202ec1e08ea3004a00540b38057002609f405c80b7005a007400b8053081215942ae805b07c60d0c177405b817202dc1a18f6e80a702240428025010e0e542e1805307b6353c6d48c6f1ac233ec6d98d0d1b5e32bc066803b04f6073c0c680ef04fd0126016801d002e3a8c02b85270aee13545c08ec3020e163435e838503ca016c7ab850716260f541e9853119d201fc0248567093501fe2938f11078613541078057047e056c03f80850b863a3203fc1b90209016e00985271d46005c00e802d00b60b5c03f872f08d101fe00b802d020e015c76181e517020e1429384d50d7a163475185770093217c57085c30091016e26a86bd0b1a083c0838ec3170213d402b857701962c4c0fc805b1ade0b941a180b710bd016e5ff805b1b02292447d806d01f6360c0068d791ea60f242f08f82809f1854605849a805b004c00b8301000a0cfc2de401d802e3a8c00e80c3047a067c0ce80b1016e025c01684a90026015c29380a11cba069448d8491091e013c59481e503e60a6c07a80930312183407e80ff1c2e383c24580f30aba10241c280f701f20b2431c86330cee194408489ef00fe265a084c34b021103e64fe89a9022218fc34284bb01f211844cb8242822318cc69c8571194d03e650381a7108103de25b86850c6619c4164843b135227bc28740f58aee13542c4885e8143005c751801d0186067c0ce802d0952004c29380f5000a04dc083821305ee157427681e500ae028207ac01d016e11a400980171d46030c11e819f033a025c016852701ea084c30e82f70aba13b40f289ff135605342cf40f59d46149c2bb84d517021af442f82bd0772163413682110e31028605186bf0d8e18cc34484b704b5013e0ce80b11d46149c61684f31502135c0278eb702e2028204bc5270b6a03d461684f30ac6025a07ac0570a4e097c29e840501ea135479c40f58b6a10247a9849901ea07cc751842a81eb015c2fd402d805a15942b385b50812025e7a9849880931dbc3ec8bc30e0100b602b85fb005a015c57285270aca10242b0809701ea0124170805702a6052c22080f7034a123207ac5650a4e183407a80f907bd025e2b08013012e383c15c8300812f15942048561002e012404b82fd0b3612140b640978a4e159435e801300ae11a418082d915462f44088402d8332007602b8610802f007418d80570a4e2b940d485fb0c1a005c01687db012e2a542ef85c8835300740c4c0570fc90076009852703e213b4204801d031206a458985610b1216341808005074a23ec3218f06835307c429384ed063608bc0d48312845f004c117801d175a1a0c119c057083d08be0f882b71be6149c0d484ec83130c6c7518189042a0adc22541898a4e1af4204831b1d460624792828f061e08cc1b8850a8313149c35e84091d461dfc297401d83e210241c885270d7a13b41bf831b1d46004c00e84fb03121f1c56d8781068900760f8852709da0c6c20483910d7a004c00e8aa10c1a0c5412e822f1dfa2b6a115c22b134907c62b1818586fe126a0a6c519153d04fe2b689fd194e26a2088c48d022101765948c810032025c13840438f2a172a009c2a7063e306c2938e97027e1f1c009860d08362b6c7518f8b085a2ca419a8e990309004e29380570dea0a7c17c813f06ae3e2c2938e9701e2015c0a6805d1d86172c0c287950ac610b427880430025017609f8f8b063e03c460d80570a4e07cc0f8842b030a135474c85310e8a01741af849a830b04fc2f9849b08023daa09fc62f1836015c0c2860d049e3e2c216813f093506160c282f9029a149c15380570a923d0a121ca7b12ce22a415a895c847304dc5d4422b85ea0bea081c1ef0205088e6ca84b51a0d08362088e3e84131afc05141dd909e)))) (q (q (ReplayFast.packedGroup 6 0x2741c480bd00da01ac05d84dd053634bc698867b073632c421e84410016324469b827907fa051c09a847f19fa32ec62e818304220b2c00040c5813a02f41e481eb1a6902f604e81eb071234cc05dc3b91a6102e6417815d0846239205bc3870cdd018e1c4809c8017002c03140af80160312050c00b0315026e005832a810b002c11a407780163552032c00b1da90166005805880bf002c3d440478016131a020c00b0b6d00fe4d582b313fd00b671188cf051e08440fa80b30bdd0026020858f013a015c00480a1065e00b401f89a910722ea428d8046807f02842cb86bf0c6600fc45a8ba900be214c2a9819280bf146c41f404d935214ac485403f8f1200fa023c58f005a242a01fc6bf0ada011c01f898a808f270c295890e807f1afc31984aa80130104023805700123b0c5c08e7b1d7207ec0e885050a623a5420f8ae50bc100260208047001200fc2ae81d6807f0104291804700120014026828717a20ef40f28ebd00ae02742758f43053600fc09589fd035611cc4fa899d11da251c1298a8e807f002c1aa8353007e10fc6bf404d85561f7a023c0410b1e00b201fc041013a117c01f834c808300141da8041009a0274023805f036a079403284731b322732032c1b503ca01342ca89d680bf011c020804d13ae02745438dc10d8e1a2435f863308e6160404d81e5097a1c3462c81a313f203fc3b340558376072a023c00b063e14945774041809a268a01fc05101c63982019c38908320272017c38b0139009e0058dca801b069c706400b816e002c0068b770b5616bc09e8149026216b43038b971622046c5cd400b801a2ddc2d585af004e15dc0fb80471d5e04f400582710262035c644814303f200fc2aa855b14e60bdc0204027807e00341f0802f007e009c00685770aea15e45cb803307aa2d4c5c284331ab22622019c02f172e039407f803f16ee003409880330832264201fc00d001616bc2d580550c3600fa02acd4d001900fe0068795001a2ddc09e8149007e027401385ad0b5e15d42bc817d00aa017c0328b2715922d3c0b1868f01c9019601385770aea15f202fc00b15c62ba41248c2480ab02742ba857912620ce45798463127500fe5bb81430019009e5bb800d02860154013802f01fe00fc0208b77001a01dc09885550ab629cc17b81f9190606d2020c00d00ee2ddc0988149001616bc2ba860f035e098201fc02f013a00fc5bb800d02922e5a01fc46b01c900be5bb80410019009e5bb800d004e00bc0a48579001a04f45808af2805f00bc2d685af01fe05da017cb77005e00fc2bc857706ca0fe201fc5ad0b5e16ac303402f827a0032013cb77001a16b40a484ca801b156c2d7805f0622021420c8027080a00bc00585550c2239bc0ce836305ee00fc0068ab080bf009c56f8084801b021420c8027080a00341e184a90016156c2d7861106be39bc06a819d06c600fc5bd8b07165e2c7c032805f16fa2bb40a080bc80cb15e42bb857508a6039407780af09b2147460987d4807f15dc2ba80b8805f002c2d5853d010a106420d8027080a16b42ad8297017600bc0ec8064805f002c2d785ab005e09a45a985770ce9003655e800b16d216b4013840f010a106c20c800b0b5614f405d803f001902ee14c8290801b02ec063800b0b56003429e40c796be034c58883cd16fd02ee013819d010a10643084085810a02ec0664085818e0214066c0c7013a15dc2ba857917562acc09b8656818f031c55c80270982144a063c0bb0b5a15646f18498817702742bb857907360edc01385750982123201cc4f71539009e01385770af20e6c0138abd170a15e42bb809d078e002c2d580390a7a2e34154803f843a087c5af812f16a500e60058b68804f2ddc55e802717360f6c1eb83c3026a05042d685af0b562e345c28b110c0e0fec22c803e804f00e45cb841907c6009c0638b52816f002c2d5853c8073224401c8b9b083215dc2ba8579172e2c4422880ef071a294a01ccb9b157a2ddc20c803916ee04b459d403991222e5c2d685af0af216ac25a803914b6267408081270c0d023616889be805f002c2bb85af0b560744017408781ce1df2042c403013a39e404240558b5a15647bd402f8ee207da013c0550aee15e432e400b8a72002c05b809d004e2af4070878d00f22e1400d83bd171a0f145dd8b96804f002c05b83a1157a0384620400b810e009c05b85770aae155473f83bf080600bc00585390a0e0a247248731076a0332043c0b7013a15dc2bc839b070102161e58b84804f16bc2ad8d1f010a005404380270bba3e1404682f9002a021c01380850bba3e142bb8c89013602ea077cb150f49031e2bb85750af202bc3bb899103d62c5453b40b7816e0f0c2d685af0b5603bc1658b77018e05240a38141026a2af459d84310c0d03be20c8579021a15dc26c8b150b221afc31980ef133a27344738e37001624fa077c579021a15dc26c8b150b5a15647738dfe819b16bc17c80bb054a0a8419b81b306c1032e1c68206816f002c05b40c7826e2e5a05ec5770ab616bc2ba8b6b16ea318c05c40bb8aee15d40fb866481731a8c26c801e816f15dc2ba858a816b129433540b1884a046204ec0b1013a0bf404e8f170161027605880231486291c28b897f13720ac404e89e3133d02c652480b10ada02742e780a2816329240588a430ada) (q (ReplayFast.packedGroup 6 0x307c443888d10f6226444980c5014d00de00a83e10b4204c40a1859b00ea1064321855f027a112470b8e73067e08fc01180370092019c01c8323183e221c43d884d105e224c44b885708460202024c525002a01d413587e1034900de00a83e10b4204c40a1813d07b2105420c8e170a4a190c14d8539006e09ac13181a4806f166c2af84490a4a39cc688833f047e008c01c83e9006e16d424c40398652265c4f7801f08c2368465780d3009100de2928173183e01fc01c40159c2e190c01180e300f239843ca8019002a006c0228dd100ba0a8c29c809f095a00dc284833f01c6168402a8143026236446c28ca30866362c284808914aa02bc04e844d08f5017629282f30a79016642788251086029443f4055813a265c14089ef0a1a007a027c005099e05c4309403990b2212443180391cf9010e4ce89f50d3e167a020c2b3056203f2007c013063601040078e91062a048c2b381848083005c02780410536014419380130b4631cc6e7811480830144113800f0636005c00281e1177e14a41f28a41092e3e1a007c5250636003c0098041067a066c180841900b2053a020c525063601dc3e38013068a0adc50d400f801e010400981a3064e005c0028c73025e01440b185170dad003e007804105360c9c00b8005002601440b1851703b60452020c00f032e004c72740398c4218cc71f8ac11d05003e0078013067e010c16a82df00ba00e40a180730a4a039c20c841709921df404e8b2915ae02841cf8158801f010c18d800f010a321409c817b02b22902007c087067601040218085063632140398197150a01540a1814715b6100c04e839b001d021e009830100850216020819700263862039c05700bb065c009805c80cf149416e4043832e004c021805d81ce071c1918c8502b22b62021c04301be106420b80871cc2011e13385b304d5010e2928419082e132429e809d02b21fb41a640418a4a0c6c02340138a4a0c7c009808518360a9c7c586dd082e107414980c9036e0ea402e401381e2004c020816d000a0a9c292805100ce13447c586f51e8614a411380dd09ce1e2c2e5401d863e004c292801d008501067c580b1063e0a9c29284151ed618bc0208e6301b1010618f804100e605bc55388fc816300e4292841b1f1614cc60d841501920a9c18f805d03660ea2006c051004a001428b8c730b461ad4006899d084a127c47b81eb025500360128c7300a2168c002851700aa0d2405880a3013a003423386ca816312a438540a389060472006ca0b027e0034051405580aa014401280050a2e02c455a811500aa059c07c85f7022102c607c8051004a001428b80b10b4600fc4cf81eb024902c615b80b0804b009419180f28137069c04d4005800a2a6201cc005007100fe002803e804b00140124187800a12c20bfc0050c3d05f6002833882f300143294175800a2a720b8c0050af905b600286e082d700143934169800a1a2a0b3c0050d45058e0028ee082b700147404153800a3aa20a6c00508e9052e0028478828300144f6413f800a29ba09bc005132504d6002882c825f00144b7412d800a2622095c00511d5049600288fa823700144984119800a256208ac005143d044600289fe821b001453f4109800a2a42083c00513b904160028a6881fb00144d740fb800a279a07cc005135503de002885c81eb001446140ef800a226a06ac0051149031e002884a815b001445640a3800a2212041c00511b5019e00280130e0501460028a9e809f0014381404d800a015c1c68a988093031c66e401d8f2a3764041400983020404132400581aa001400980d5003a012470d8051026e07944d4870d02fe002440140498b463a4c11c4009800a007406a8523001201443b08287041604aa00ec01d01aa001400980a30d7e18cc2b6805103ca05a471f89fd10061a9a00ec00501aa004c05186bf0ada0132002c0d5015a001402780a30d7e18cc024801c809f001405680ef01aa005c027890714462ec40808066809f035400b80ad009e395a002c0ef01aa001400b8690800b03542c780ad01461afc319800501ea0c8c07980510d5a071207ac74d00d2395a002c0d5015a028c35f8633000a007602888030cc2241a002c0d501de02b400e858f065e001405186bf0ce218cc306805103ca096c2378421048d007621780a30d7e19c40d8874d0842007477140f38ed601a2056c0d500a2079405640ef80ae0352027c0d500a2013c0248f5d084a1f6c39f839309dd03963d686111c15013e06a804f00a1035606a89a3026e035453c857f0b221afc5968a9681c32a5c4a789f9142e15044d140d581461afc06a81e501c1035606a81b500170c8c00540e1839a0fd206ac36501c2035428b895681ab08242b680d513fa1a9a070c20902ea0d641ce82ea81af0e141c486e30139035601084dd0321034e165838d13dd033628e830a818f34342e98c6e818b293442640bd88c6027205dc35d15a9026e0368a3502d500e60ad803880db09345fd86010c06380c32a82c9035a0d3a01cc6590017149404d4001813a07ac1c4800116920da2000c09d03d614741c484e90d2a199c00083cf08be1a5c31d84dd073635ac164400189ba07ac04e83890a3a13a405d80bd0d2e1a4c36283c90b2e03140008619044207fc6988d2b0736121429c8d370a1200e2000c0c503d6) (ReplayFast.packedGroup 6 0x3dc4028800502e23402026c059007e004c00a804d021a041478e84610cf20e8c31d854b01f2046472d8124809b01240844043807e004c02681f700d203e402681e5178a0054021803f002601342918319050e075418a406981f201340f2803f0026005419081f70a4625dc0b581bb06ce036c03e8172809b03e4092804d03ce00fc033c013023101360268b43002a0164261404d80920054030859f02210126028804d024a015c024803f00a6019c09b8423044a0012033c057007e014c0a28004809b049402b8049007e014c002812d00a2325420c816c808705ac2d4863b00ed00fe07c8043009a00fc0828015178a169436a8677021a1c6c2308108809b013425080690221013601f8015020a0b140774043820a03e402b803f002a013431d80430b4a01ea026c057000a01343bc8124809b015c01f801500870444162806701dd00fe08a810501f201342508069002a00fc2928385071a001427984c5022100fe02684a100d2005401f8079000a00bc20c8015008501e6250806900ae05fa034c31d00f100fe259806102d60e14034803f133d01a60f28e9b02e1013600a8069020a013408480f90232016403f84c30136079c09a407f8a96043409280ef08c204ea026c04d020901a6082800d02d62f1407c801500fe1ad4339808100d23c740a04081802a020407c407f801a2f1407c801500fe020602c8c1280ff05ac00a806913ea1ad402b8e03000a0b240f580f480f31ebc03340779c7e01a4164405d80ba167a00bcf5b03ce39c2007c3e5093100360088115001a003a008c49d004d003e0848011001e005c00280510a2e058c03b80f88023045400780ef002e0014028851702c615bc008407780b23b34083405980b2041203ac0050c6a0142039c1fd03be08ea038c0ad12960352035c0bd145101a607b810101f5019e03080f9000a019c0f780510bb20e74082406780c2003c0288057000a05c42ec839d02350186348800f8942005c002831d001e0c4c18882270ace014424c83e5177d016607c810101dd014e20c821b00b20bc402b8013000a05c40be81f70a3e0e6c0b684e91a5a1a5434b82f90cda18ec0c38ced00a50176096811b03ce020a02cc0ff03821294190817680a7070c0634049800a07ac07c4047893e111a022c3c300e100ee1e1814c80730f0c0a5403787920272018c3ab013900a6233809c8037008c03440158a320142008c64f1985000601c8029002a004400d8a0b0002385c01188e5127a29e436f89ca8023038c2d08131002200c401b83ab013a106401d85fb14e600f66c8845319a900ee2818ce108a636ca01bc0110062385c2d08131003600e401e8d8b1b52336c40086b88063008c3218e17007200f43d885a1027a166c2af8449006e01140988539000202640248047075a0ebc0308503006235b466e8d4f195e31bc13b818f040203b401d80cf01d500c6229803119c1011e2af84491b3a36a46358cad08660c5a022c419013a0eac1dd80b71b3900de2d0813d0c86166c2af84490a6e006c70b8023118a00dc20c80b50552015201bc5a1027a190c2cd855f08920004011867511f223b447880a711b900c604986108023006c01c803d0002385c01480450b3616842b08059083210540088131006200dc472804708ba18441af86af15ad011e2818046806f1b4456b829480630cfc462807f042e030c30880528023000404c859b0abe190c20c84150786038c2d0813d0892006c01c803d1c2e008c02481f700ea050c098805d0022008c0fb85611a3e0d7c14a855d0abe1c7403381e3006e00c2033c6af1482125202ec59b0abe16d41928ad70d5e18441bf84928093168409e814302e5004619f801119aa328c6c58d911b0a341c21981528023007c008832913de265c0f4804880b3038c70b8039005201142d0813d0c86166c2af8449003600f400080790f2a050c00c82150f9a0df40b9809d062e025c0ee838703d9015646e88b9017222ba022c03d01c60f840a4807905ce1aca01cce7302921bca014c8f50002385c321802301c600a420c809d00f23984244804510e600e454980a903d234c201cc915120a1c544a4402994f600043218023005202741f08e0f1a4e157c09e84490072147433a8a8b14ca1184065404988c234d2014c01b0002008c071806b0786398401481490072012423386751a6901264ce894102aa283201cc023152500a61e18090803700546fa400180020a7c0a48df48003000400ac3e1013d000607185a1027a190c2cd855f0892385c2928e73007a0054013831b004601ac0a181310052027403c8e610f2a02fc00d829b0a7200e47a78f0301ca01245058a7b04ea0164000852d081a0ffa000c99d11be00045354049813a39cc688822b08ba0eac023ccdb08a236a201cc09d182e113401c805914f500e604e887b012e225a014ce170b4239cc2cd8561027a190c2af80150636347c01e80270a4a106420a807506be00a401c82370a7a1d5c15f84428073166c739803d0c8600de1bf838280530c6c2b08d1f061e2cac1188251070600c200ac01507c21684321859b1c2e149473983d9082a0cfc0118143026200dc014808b070600e4023853d0342176a023c539179a011a01cc01507b2190c1f0859b006e0e0c2d0813d0abe112401181310286106470b833f047e1244784826b0072))) (q (ReplayFast.packedGroup 6 0x40138674800b000c002803f004a011a002c0050bc20de400d805307c60e3c3d6401b800a178424f87bd0006006c01f8444803700345e3400595ce000c24f849906f22b9420f80531d2a0f8a001c55f007e015a000c0170066028c01f805700aa00d400084b300a21f94001806100ce00a46d4400384463642000c00100c6000c00d804d0946132c00280570abe015456880671a160e7436d805b18d6057c67c401b8002106403140038002018c0268030800300b4000803d00a20efc538804d0dd223546008d91006e362a000c051007a014c24f842f00ae157c6b884450002006c1ee8d9119aa3004683803b01a2060c33e80390bda000a01ec0510086014c24f803d00023bda01ec053093e015c2af844507a200f2021c051007e127c02b855f00aa111c01a8042807b00f46c540439b16000401e4005809a0ee400284271e3100ce01f803180363be2000c1270001009609e8000803704e40004015880e100c00d8508801f00bc35b4001802e003c02280250002003c00a8133025200fc00680231942017c250805d03ee294200cc51f01550006012800f008a008c00c800d0002002c0fb400180ca00045288c5d042d0066007803f001a0194012806d0032008c034802b001e117c01882b100862f2c019806a8087010c53c4031933a26944ca89a3040a16140188f1d04de12e200cc06d004a03fc00c802300bf3514007805f00560234017809f1ae63c14528405f840a08aa00cc065042e0854059805f00322eda036c045001d01ae4e68a2f14d501a6015802312ca010c4eb4007800e0382033c007050100161d8800480cb3c840024063800e0ca2030c007132d017e0038aac80bb3c24002405b800e17aa00fc007003d0166707800480af166c00240558b120012029c48100090146003833e809f001c50b404d88fa0012025c7b50009011624580048073011433f8038809334d45ee80371a6500fe242800480470014011882f0092349446e4023800a012446e84851ad6001c464803f11da22bc01188a7034e01b4302811e8047012446e8023022620ba011c007000a23e401188f10a2e1494585804911ba22bc2b9803f11da232424f8cc300ca0c24462404991ca00fc476842308c200345858d5111e100fe5858419001a23c428e88af007e01241ce88dc8093001400688f100c622bc47c84d1068222e415888e50b0e01aa020c489000900fe002803f11ba0e342448e1300a900fe0028309117211f46b5881f1d9a18dc2a3869301ae138201ac49f1c120dea016c501000900ae0028017138e262c46e802314c215ac533401d87ce001200bce170009002628e8640800f001417f800711ca001c00b88dd000a00240038efb005a00ac011801c805700d4003802d005619e431d8455105d00260028035000e005c178802b1bea117c0208008806b001c45c872100090076002802b1bea117c01f4009945e296a003c005004600b4003829f0092001401582f1002e079c34f82bb030200245e580c1022e244a004c02b002e0022003c0051df6009401680170692012c02681f7000e3c1418f801d054e14ec64f8bf907e6358c01a806f1a890136002802b03d63bec0258017073634b2025c0051df6018a024c29f03ee34ba021c02f01290106029802d0056005c413403f8e362f5c0178828806700bc678402d800a0bc4016872106b60c840dd836705160a7c3488f03068d00b677d80048057001477d80050046005c4c5802b002e0e6c4d1800505fe2dbc6fa845f0a3a0a12015c017021e0b6a012c6f30009006e002821700be158c5fa40179c02001200ac217042a030c01581208003000400240139ce60012007c5a1000900360118005801a00140128012801b005408a800500ae004c24f8425001a012c00a800f01f2056c08c810d021205e407785730052023c05d8156801f004c7c48004801b004c24f84251ef6006c002c013007e127c212800509061112002c013002a005c08c800d008203bc02180050ade14740b586d50c0605e401f800f02ca03fc167400f8066001428e804101de010c00a856f002e0464006816b0daa19b40888013093e10941c2800f02f21b5c0b083051bca03e2007c00f07e1005e0208015008605e40778013047e023c01680170dca0d745638acf02723be2016c23f008203bc002851d0ade1b54336802d0385010e20c803e8083004c01f848302163be2019c015022900b60778119011e05c400a8115000a15bc1c2803302f2005c12b829d0249005e009849f084a012c1ae8444802b004c0a88013002a005c01683191eb232f41bf850b01d100b600b802d18e6010c033816b01f201041fb8124802f00b400980f102e2005c00a804300ce1634024829b060601440b58c7304ae371411480f680930054016801301e207dc00b80670b1a0be42e0805b07da01ca00bc01301e200b40b88005094e0144030804300ce012407c81111eb60acc11486370d0e005c35083eb155d01260b58013084a01c201fc00500c601d2016c0150a46004c0788ec31e7e10e41978b8109aa1af40168b130a0a157c2988e95007d010e00980f102b500fe24f8498802b0054009852317a21da200ac01301e205d40b48163002603c40274013807e00540098049009a018407c804300ba03ea021c0f900920134030803f0086004c17c80410942) (q (ReplayFast.packedGroup 4 0x2a2a000c00b0002001c006800900962a4a000c0070012000400b804500262762000c00700960024002801b0002000a005c00508be1184009800914f50006000800b12a60e3400c4007801a003c00f801500221a4400380228023007400840158022004c020800f0022007c565801b002e275c62e8f03002a080c0f2822d1989005602a8014803f003c005800f003e006c0118103065a255a00fc02113f9004600480010036002400b8a9313b2008c10c81eb0c6e1a4c066400f801e0012000c00114c9003e007801b0022008a007c0010056005c44989d7001e002400d82b102ba2c94211845f002629ea008c02f03920cb444c4009801a0044004889300160092008c0010056006c0808023004a0024006801713ae16141028259003e009c0088a86804f0004015800d02022f2c53c4025802e008c004801b001a253c027854f13ad002600d802303d60022010c00b0041006e011801b001a268a00dc0010036137401381f7004a19d448589a50a3e133c5aa8612804f10640008525004a267400b80451a22262c4b28995134a08142308d4e804b015402c8001003726a40878634800b00040154003800229ec17a8bca800300b40028419000a0034374804d00063c640008cb11d69000600286e9004a01340018f190772012400284a3001a) (ReplayFast.packedGroup 0 0x70096002400080070832))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22311 : (runProg 6 (evenMask 217) (s22311,get4 s22311 0) p22311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h52 h63 h64 h76 h77 h84 h90 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s22311 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4679 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z921,(R (R Z5597 u63 63) u127 127),Z921,Z921⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6854 u52 52) u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3454⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5024 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5838,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2282,(R Z7061 u77 77),Z2282,Z2282⟩,Z3756⟩,⟨⟨Z459,(R Z5198 u90 90),Z459,Z459⟩,⟨(R (R Z1442 u84 84) u90 90),Z6182,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2657,(R Z7424 u28 28),Z2657,Z2657⟩,Z4116⟩,⟨⟨(R u7 Z707 7),(R (R Z5373 u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6602,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3022 57),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4904 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5663 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2083,Z6894,Z2083,Z2083⟩,Z3524⟩,⟨⟨(R u7 Z304 7),(R Z5068 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,Z5954,Z1210,Z1210⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3801⟩,⟨⟨(R Z545 u107 107),(R Z5243 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1542 126),(R Z6270 u77 77),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z7510 u52 52) u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z754 u77 77),(R Z5406 u90 90),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1762,Z6716,Z1762,Z1762⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7813 u52 52) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4942 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z5696,Z1077,Z1077⟩,⟨Z2177,(R Z6936 u28 28),Z2177,Z2177⟩,Z3575⟩,⟨⟨(R u71 Z329 71),(R (R Z5111 u84 84) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1282 u90 90),Z6030,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u104 Z2485 104),(R (R Z7225 u52 52) u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3860⟩,⟨⟨(R u76 Z588 76),Z5293,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1602 u127 127),(R Z6362 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2939 57),(R Z7590 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4219 u107 107)⟩,⟨⟨Z800,Z5468,Z800,Z800⟩,⟨(R Z1817 u107 107),(R (R Z6762 u52 52) u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3328,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z5778 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2243,(R Z6982 u28 28),Z2243,Z2243⟩,Z3649⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,Z6110,Z1375,Z1375⟩,⟨(R Z2581 u52 52),(R (R Z7290 u52 52) u116 116),(R Z2581 u52 52),(R Z2581 u52 52)⟩,(R Z3939 u107 107)⟩,⟨⟨Z657,(R Z5321 u90 90),Z657,Z657⟩,⟨(R Z1655 u128 128),(R Z6454 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2957 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z5528 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1862 104),Z6810,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z3386,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4690 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z5623 u107 107),Z940,Z940⟩,⟨(R u71 Z2016 71),(R (R Z6861 u52 52) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3470⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5036,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5845,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2287 76),Z7073,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3762⟩,⟨⟨Z473,(R Z5206 u90 90),Z473,Z473⟩,⟨(R Z1469 u30 30),Z6202,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2662 u116 116),(R (R Z7466 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5380 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1724 38),Z6638,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z3046 121),Z7779,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4915 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R Z5668 u117 117),Z1032,Z1032⟩,⟨(R u121 Z2119 121),Z6909,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3531⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1224 120),Z5974,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2401,(R (R Z7150 u52 52) u116 116),Z2401,Z2401⟩,Z3808⟩,⟨⟨(R u76 Z576 76),Z5251,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1554,Z6298,Z1554,Z1554⟩,⟨Z2825,Z7518,Z2825,Z2825⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨Z778,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z778,Z778⟩,⟨Z1771,Z6727,Z1771,Z1771⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7828 u52 52) u116 116),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4947 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z5707 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2186,Z6942,Z2186,Z2186⟩,Z3593⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6046,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u104 Z2498 104),(R Z7253 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3864⟩,⟨⟨(R u76 Z592 76),Z5298,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1606,Z6371,Z1606,Z1606⟩,⟨(R u57 Z2943 57),Z7614,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4234⟩,⟨⟨Z811,(R Z5474 u107 107),Z811,Z811⟩,⟨Z1827,(R Z6775 u77 77),Z1827,Z1827⟩,Z3352,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1124,(R (R Z5788 u63 63) u127 127),Z1124,Z1124⟩,⟨Z2248,(R (R Z7014 u52 52) u116 116),Z2248,Z2248⟩,Z3672⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5174 u84 84) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1384,Z6126,Z1384,Z1384⟩,⟨(R Z2586 u52 52),(R Z7299 u77 77),(R Z2586 u52 52),(R Z2586 u52 52)⟩,(R Z4060 u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5333 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R (R Z6526 u52 52) u116 116),Z1659,Z1659⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z877,(R (R Z5550 u63 63) u127 127),Z877,Z877⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z6816 u52 52) u116 116),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3413,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4715 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z5636,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z6867 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3503⟩,⟨⟨Z268,Z5045,Z268,Z268⟩,⟨(R u71 Z1169 71),(R (R Z5852 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u109 Z2323 109),(R (R Z7093 u52 52) u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3778⟩,⟨⟨(R Z491 u90 90),Z5215,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1496 u77 77) u125 125),(R (R Z6226 u52 52) u116 116),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨Z2741,Z7489,Z2741,Z2741⟩,(R Z4132 u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z5385 u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,Z6662,Z1741,Z1741⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7792 u52 52) u116 116),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4921 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1054,(R Z5674 u107 107),Z1054,Z1054⟩,⟨Z2145,(R (R Z6922 u28 28) u77 77),Z2145,Z2145⟩,Z3563⟩,⟨⟨(R u71 Z320 71),(R Z5090 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z5994,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7170 u52 52) u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3824⟩,⟨⟨(R u76 Z580 76),Z5275,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1580,Z6318,Z1580,Z1580⟩,⟨(R u120 Z2857 120),(R (R Z7544 u52 52) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4194⟩,⟨⟨Z787,Z5431,Z787,Z787⟩,⟨Z1787,(R Z6738 u28 28),Z1787,Z1787⟩,⟨(R u126 Z3207 126),(R (R Z7842 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4960,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R Z5759 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2196,Z6955,Z2196,Z2196⟩,Z3615⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),Z6070,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),Z7261,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3874⟩,⟨⟨(R u76 Z596 76),(R Z5303 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1633,Z6390,Z1633,Z1633⟩,⟨(R u57 Z2947 57),(R (R Z7630 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4248⟩,⟨⟨(R u65 Z840 65),(R Z5490 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1845 104),Z6787,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3359,Z4570⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5012 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1128,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1128,Z1128⟩,⟨Z2256,(R (R Z7036 u52 52) u116 116),Z2256,Z2256⟩,Z3708⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z6142,Z1390,Z1390⟩,⟨Z2611,(R Z7309 u77 77),Z2611,Z2611⟩,Z4082⟩,⟨⟨Z696,(R (R (R Z5351 u63 63) u90 90) u127 127),Z696,Z696⟩,⟨(R u65 Z1689 65),(R Z6542 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7745 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨Z897,(R Z5568 u117 117),Z897,Z897⟩,⟨(R (R u38 Z1949 38) u46 46),Z6831,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,Z3425,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R (R Z5646 u63 63) u127 127),Z971,Z971⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z6883 u52 52) u116 116),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3515⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),(R (R Z5862 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),Z7121,(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,Z3784⟩,⟨⟨(R Z518 u12 12),(R (R Z5221 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1530 126),(R Z6245 u77 77),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z7499 u52 52) u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z5398 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z6698,Z1758,Z1758⟩,⟨Z3107,Z7799,Z3107,Z3107⟩,Z4383⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4931,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1073 u117 117),Z5688,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2161 u46 46),(R Z6926 u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3569⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z6014,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7203,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3840⟩,⟨⟨(R u76 Z584 76),(R (R Z5281 u107 107) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1585,Z6338,Z1585,Z1585⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7578 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4206⟩,⟨⟨(R u76 Z795 76),(R (R Z5453 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1813 u107 107),Z6745,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3319,Z4486⟩⟩,⟨⟨⟨Z88,Z4974,Z88,Z88⟩,⟨Z1103,Z5772,Z1103,Z1103⟩,⟨Z2207,(R Z6972 u28 28),Z2207,Z2207⟩,Z3620⟩,⟨⟨(R u71 Z362 71),(R (R Z5153 u84 84) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,(R (R Z6094 u52 52) u116 116),Z1370,Z1370⟩,⟨(R u121 Z2542 121),Z7275,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3878⟩,⟨⟨(R Z621 u45 45),(R (R Z5312 u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1640,(R Z6410 u28 28),Z1640,Z1640⟩,⟨(R u121 Z2952 121),(R Z7646 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R Z5502 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1851 104),Z6800,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3378,Z4584⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5019,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2266 u12 12),(R Z7056 u77 77),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3715⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1426 76),Z6166,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2634 u52 52),(R (R (R Z7381 u52 52) u77 77) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4099⟩,⟨⟨(R Z702 u77 77),(R Z5357 u90 90),(R Z702 u77 77),(R Z702 u77 77)⟩,⟨(R u65 Z1698 65),(R Z6566 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4330⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5576 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6840 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3443,(R Z4660 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4680 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,(R Z5608 u107 107),Z924,Z924⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6856,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3456⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5025 u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5839 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2283 76),(R Z7064 u77 77),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3757⟩,⟨⟨(R Z462 u12 12),(R Z5201 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1447,Z6186,Z1447,Z1447⟩,⟨Z2658,(R (R Z7442 u52 52) u116 116),Z2658,Z2658⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z5375 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6614,Z1706,Z1706⟩,⟨(R u57 Z3032 57),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4341⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4905 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5665,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),Z6897,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3527⟩,⟨⟨(R u7 Z308 7),(R (R Z5069 u84 84) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),Z5958,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 Z2386 126),(R (R Z7143 u52 52) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3803⟩,⟨⟨(R u76 Z573 76),(R (R Z5246 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1546 126),(R Z6278 u77 77),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7512 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z758,(R (R (R Z5407 u63 63) u90 90) u127 127),Z758,Z758⟩,⟨(R Z1763 u102 102),Z6723,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7815 u52 52) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4943 u90 90) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R (R Z5697 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2180,Z6937,Z2180,Z2180⟩,Z3579⟩,⟨⟨(R u71 Z330 71),(R Z5113 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6038 u77 77),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u104 Z2489 104),(R Z7228 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3861⟩,⟨⟨(R u76 Z589 76),(R Z5294 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1603 u127 127),(R Z6363 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2940 57),(R Z7593 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4227⟩,⟨⟨(R u76 Z801 76),(R Z5469 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1818,(R Z6764 u77 77),Z1818,Z1818⟩,Z3333,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,(R Z5779 u117 117),Z1116,Z1116⟩,⟨Z2244,Z6988,Z2244,Z2244⟩,Z3651⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5163 u84 84) u107 107),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1376,Z6114,Z1376,Z1376⟩,⟨(R Z2582 u52 52),(R Z7295 u77 77),(R Z2582 u52 52),(R Z2582 u52 52)⟩,(R Z4050 u84 84)⟩,⟨⟨Z663,(R Z5325 u90 90),Z663,Z663⟩,⟨(R Z1656 u128 128),Z6462,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2961 121),(R Z7689 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z859,(R (R Z5531 u63 63) u127 127),Z859,Z859⟩,⟨(R Z1868 u116 116),Z6811,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3388,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4691 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R (R Z5624 u63 63) u107 107) u127 127),Z943,Z943⟩,⟨(R u71 Z2018 71),Z6863,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3471⟩,⟨⟨Z247,(R Z5038 u117 117),Z247,Z247⟩,⟨(R u71 Z1163 71),(R (R Z5846 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2288 76),Z7074,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3763⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1472 u30 30),Z6206,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2663 u116 116),(R (R Z7472 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z6642,Z1726,Z1726⟩,⟨(R u121 Z3048 121),(R (R Z7780 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4917 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z5670,Z1044,Z1044⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6918 u77 77),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3533⟩,⟨⟨(R u7 Z317 7),(R (R Z5081 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),Z5978,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2426 u63 63),Z7154,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3809⟩,⟨⟨(R u76 Z577 76),(R Z5254 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1558,Z6302,Z1558,Z1558⟩,⟨Z2837,(R (R Z7520 u52 52) u116 116),Z2837,Z2837⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,(R (R Z6729 u52 52) u116 116),Z1773,Z1773⟩,⟨(R u126 Z3204 126),(R (R Z7830 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4431⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4950 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1089,(R Z5754 u107 107),Z1089,Z1089⟩,⟨Z2187,Z6946,Z2187,Z2187⟩,Z3595⟩,⟨⟨(R u7 Z335 7),(R Z5128 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z6050,Z1341,Z1341⟩,⟨(R Z2503 u128 128),(R Z7254 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3866⟩,⟨⟨(R u76 Z593 76),(R Z5299 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6374,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2944 57),(R (R Z7616 u52 52) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,(R (R (R Z6777 u52 52) u77 77) u116 116),Z1833,Z1833⟩,Z3353,Z4564⟩⟩,⟨⟨⟨Z141,(R Z4993 u107 107),Z141,Z141⟩,⟨Z1125,(R Z5796 u107 107),Z1125,Z1125⟩,⟨Z2250,(R (R Z7020 u52 52) u116 116),Z2250,Z2250⟩,Z3675⟩,⟨⟨Z387,(R Z5176 u84 84),Z387,Z387⟩,⟨Z1386,(R Z6130 u28 28),Z1386,Z1386⟩,⟨(R Z2607 u116 116),(R Z7300 u77 77),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4062⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5336 u90 90) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z6534 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2965,(R (R Z7716 u52 52) u116 116),Z2965,Z2965⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z879,(R (R Z5555 u107 107) u117 117),Z879,Z879⟩,⟨(R u38 Z1931 38),Z6823,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3415,(R (R Z4608 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4716 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z5637 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z6878,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3505⟩,⟨⟨Z287,(R (R Z5046 u63 63) u127 127),Z287,Z287⟩,⟨(R u71 Z1171 71),(R (R Z5856 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7100,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3780⟩,⟨⟨(R Z514 u12 12),Z5216,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1497 u77 77) u125 125),(R Z6234 u77 77),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨Z2744,(R Z7491 u28 28),Z2744,Z2744⟩,(R Z4139 u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R Z5388 u90 90) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R (R Z6666 u52 52) u116 116),Z1746,Z1746⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7793,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4925,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1060,(R (R Z5676 u107 107) u117 117),Z1060,Z1060⟩,⟨Z2151,(R Z6923 u77 77),Z2151,Z2151⟩,Z3564⟩,⟨⟨(R u71 Z321 71),(R Z5095 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),Z5998,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,Z7195,Z2454,Z2454⟩,Z3830⟩,⟨⟨(R u76 Z581 76),(R (R Z5276 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1581,Z6322,Z1581,Z1581⟩,⟨(R u120 Z2858 120),(R (R Z7550 u52 52) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4195⟩,⟨⟨(R u76 Z790 76),(R Z5445 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1788,Z6740,Z1788,Z1788⟩,⟨(R u126 Z3208 126),(R (R Z7849 u52 52) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4962 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2198,(R (R Z6957 u52 52) u116 116),Z2198,Z2198⟩,Z3616⟩,⟨⟨(R u7 Z340 7),(R (R Z5148 u84 84) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),Z6086,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),Z7262,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3875⟩,⟨⟨(R u76 Z597 76),(R (R Z5306 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1634,(R (R Z6394 u52 52) u116 116),Z1634,Z1634⟩,⟨(R u57 Z2948 57),(R Z7633 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),Z5492,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,(R (R Z6791 u52 52) u116 116),Z1846,Z1846⟩,Z3372,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5015,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1129,(R Z5802 u107 107),Z1129,Z1129⟩,⟨Z2259,Z7046,Z2259,Z2259⟩,Z3710⟩,⟨⟨(R u65 Z415 65),(R (R Z5183 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z6154,Z1391,Z1391⟩,⟨(R Z2612 u116 116),(R (R Z7333 u28 28) u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4084⟩,⟨⟨(R Z699 u77 77),(R Z5353 u90 90),(R Z699 u77 77),(R Z699 u77 77)⟩,⟨(R u65 Z1692 65),(R Z6554 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨Z909,Z5570,Z909,Z909⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6833,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,Z3427,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4730 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,(R Z5648 u117 117),Z973,Z973⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6889,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3517⟩,⟨⟨(R Z297 u102 102),(R (R Z5056 u63 63) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1182,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1182,Z1182⟩,⟨(R (R u109 (R Z2347 u77 77) 109) u125 125),Z7124,(R (R u109 (R Z2347 u77 77) 109) u125 125),(R (R u109 (R Z2347 u77 77) 109) u125 125)⟩,Z3786⟩,⟨⟨(R u76 Z520 76),Z5229,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1535 126),(R Z6246 u77 77),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2781 62),(R Z7502 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z5401 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u102 102),(R (R Z6702 u52 52) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7800,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4933 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u117 117),Z5691,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2162 u46 46),(R Z6928 u77 77),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3570⟩,⟨⟨(R u71 Z326 71),(R (R Z5106 u84 84) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z6018,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z7213 u52 52) u116 116),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3854⟩,⟨⟨(R u76 Z585 76),(R Z5283 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1590,(R (R Z6342 u52 52) u116 116),Z1590,Z1590⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7581,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4215⟩,⟨⟨(R u76 Z796 76),(R Z5464 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1814,(R (R Z6746 u52 52) u116 116),Z1814,Z1814⟩,Z3323,Z4487⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4975 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5773 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2210,Z6973,Z2210,Z2210⟩,Z3642⟩,⟨⟨(R u71 Z363 71),(R Z5155 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,Z6098,Z1372,Z1372⟩,⟨(R u121 Z2548 121),(R (R Z7276 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3879⟩,⟨⟨Z652,(R Z5315 u90 90),Z652,Z652⟩,⟨Z1643,Z6422,Z1643,Z1643⟩,⟨(R u121 Z2953 121),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1855 104),Z6802,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z3382,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R Z5020 u63 63) u127 127),Z194,Z194⟩,⟨(R u7 Z1141 7),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2279,(R (R Z7058 u28 28) u77 77),Z2279,Z2279⟩,Z3719⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,(R Z6170 u77 77),Z1427,Z1427⟩,⟨(R Z2635 u52 52),(R (R (R Z7393 u52 52) u77 77) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4107 u117 117)⟩,⟨⟨(R Z703 u77 77),(R Z5358 u90 90),(R Z703 u77 77),(R Z703 u77 77)⟩,⟨(R u65 Z1700 65),Z6574,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z3018,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3018,Z3018⟩,Z4331⟩,⟨⟨(R Z915 u90 90),(R (R Z5580 u63 63) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),(R Z6841 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3445,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4687,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R Z5613 u117 117),Z926,Z926⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6857,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3458⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5027 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z5841,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2284 76),Z7070,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3759⟩,⟨⟨(R u76 Z467 76),(R Z5203 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1459,(R Z6194 u28 28),Z1459,Z1459⟩,⟨(R Z2660 u116 116),(R (R (R Z7451 u28 28) u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z5376 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R (R Z6622 u52 52) u116 116),Z1712,Z1712⟩,⟨(R u57 Z3033 57),(R (R Z7774 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4912 u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5666,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z6899 u52 52) u116 116),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3528⟩,⟨⟨(R u7 Z309 7),(R Z5071 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1222,Z5962,Z1222,Z1222⟩,⟨(R u126 Z2390 126),Z7145,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3805⟩,⟨⟨(R u76 Z574 76),Z5248,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1547 u90 90),(R (R (R Z6286 u52 52) u77 77) u116 116),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7513,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4183 u84 84)⟩,⟨⟨Z768,(R (R (R Z5411 u63 63) u90 90) u127 127),Z768,Z768⟩,⟨(R Z1764 u102 102),Z6724,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7821 u52 52) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4945 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5701 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2183,Z6938,Z2183,Z2183⟩,Z3589⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6042,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u104 Z2491 104),Z7240,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3862⟩,⟨⟨(R u76 Z590 76),Z5296,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1604 u127 127),Z6366,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2941 57),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4228⟩,⟨⟨(R u76 Z803 76),Z5471,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1820,(R Z6772 u77 77),Z1820,Z1820⟩,Z3339,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R (R Z5782 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2245,(R (R Z6990 u52 52) u116 116),Z2245,Z2245⟩,Z3656⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,Z6118,Z1378,Z1378⟩,⟨(R Z2584 u52 52),(R (R Z7297 u28 28) u77 77),(R Z2584 u52 52),(R Z2584 u52 52)⟩,(R Z4052 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1657 u128 128),Z6478,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2962 121),(R Z7690 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4291 u90 90)⟩,⟨⟨Z864,(R Z5547 u117 117),Z864,Z864⟩,⟨Z1871,Z6812,Z1871,Z1871⟩,Z3390,(R Z4596 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4706 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z5633,Z958,Z958⟩,⟨(R u71 Z2019 71),Z6865,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3498⟩,⟨⟨Z261,(R (R Z5041 u63 63) u127 127),Z261,Z261⟩,⟨(R u71 Z1165 71),(R Z5848 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2289 u107 107),Z7075,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3764⟩,⟨⟨(R u76 Z481 76),Z5210,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1484,Z6218,Z1484,Z1484⟩,⟨(R Z2664 u116 116),(R (R Z7484 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5383 u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1729 38),(R (R Z6646 u52 52) u116 116),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z3059 121),Z7783,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4919 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5671 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6919 u77 77),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3534⟩,⟨⟨(R u71 Z318 71),(R (R Z5086 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5982,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u109 Z2429 109),(R (R Z7156 u52 52) u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3818⟩,⟨⟨(R u76 Z578 76),Z5271,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1564,(R Z6310 u28 28),Z1564,Z1564⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7523 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z780 u12 12),Z5424,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1779,Z6731,Z1779,Z1779⟩,⟨(R u126 Z3205 126),(R (R Z7832 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1092,(R Z5755 u107 107),Z1092,Z1092⟩,⟨Z2188,(R Z6949 u28 28),Z2188,Z2188⟩,Z3596⟩,⟨⟨(R u7 Z336 7),(R Z5131 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R Z6062 u28 28),Z1358,Z1358⟩,⟨Z2507,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2507,Z2507⟩,Z3868⟩,⟨⟨(R u76 Z594 76),Z5301,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6378,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2945 57),(R (R Z7621 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u1 Z817 1),Z5488,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6785,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,Z3355,Z4566⟩⟩,⟨⟨⟨Z160,Z4997,Z160,Z160⟩,⟨Z1126,(R (R Z5798 u107 107) u117 117),Z1126,Z1126⟩,⟨Z2253,(R (R Z7025 u52 52) u116 116),Z2253,Z2253⟩,Z3677⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,Z6134,Z1388,Z1388⟩,⟨(R Z2608 u116 116),(R Z7303 u77 77),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4064⟩,⟨⟨Z692,(R (R (R Z5339 u63 63) u90 90) u127 127),Z692,Z692⟩,⟨(R u1 Z1666 1),(R Z6538 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7728 u52 52) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4307 u90 90)⟩,⟨⟨Z881,(R Z5557 u107 107),Z881,Z881⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R Z6827 u52 52) u116 116),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,Z3422,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z5639 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z6879 u52 52) u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3509⟩,⟨⟨Z290,(R Z5047 u117 117),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z5858 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u109 (R Z2344 u77 77) 109) u125 125),Z7103,(R (R u109 (R Z2344 u77 77) 109) u125 125),(R (R u109 (R Z2344 u77 77) 109) u125 125)⟩,Z3782⟩,⟨⟨(R Z515 u12 12),Z5217,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1498 u77 77) u125 125),(R Z6238 u77 77),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2772,Z7494,Z2772,Z2772⟩,(R Z4142 u84 84)⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,Z6670,Z1752,Z1752⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7794 u52 52) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4927,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z5678 u107 107),Z1070,Z1070⟩,⟨(R Z2157 u46 46),(R Z6924 u77 77),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3566⟩,⟨⟨(R u71 Z322 71),(R Z5097 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z6002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2461,(R (R Z7200 u52 52) u116 116),Z2461,Z2461⟩,Z3833⟩,⟨⟨(R u76 Z582 76),(R Z5278 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1582,Z6326,Z1582,Z1582⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7562 u52 52) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4196⟩,⟨⟨(R u76 Z791 76),Z5447,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1790,Z6741,Z1790,Z1790⟩,⟨(R u126 Z3209 126),(R (R Z7851 u52 52) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4964,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),Z5768,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2202,Z6959,Z2202,Z2202⟩,Z3618⟩,⟨⟨(R u7 Z342 7),(R Z5150 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,Z6087,Z1368,Z1368⟩,⟨(R u121 Z2535 121),(R (R Z7263 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3876⟩,⟨⟨(R u76 Z598 76),(R Z5308 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1637,(R (R Z6395 u52 52) u116 116),Z1637,Z1637⟩,⟨(R u121 Z2949 121),Z7639,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5493 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R Z6796 u28 28),Z1848,Z1848⟩,Z3373,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5016,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1135 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2263,Z7049,Z2263,Z2263⟩,Z3712⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,Z6158,Z1392,Z1392⟩,⟨Z2613,(R (R (R (R Z7360 u28 28) u52 52) u77 77) u116 116),Z2613,Z2613⟩,(R Z4086 u107 107)⟩,⟨⟨(R Z700 u77 77),(R (R Z5354 u90 90) u107 107),(R Z700 u77 77),(R Z700 u77 77)⟩,⟨(R u65 Z1694 65),(R Z6558 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7750 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4319⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5571 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6835,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3428,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4731 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z976,(R (R (R Z5649 u63 63) u117 117) u127 127),Z976,Z976⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6891 u28 28),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3519⟩,⟨⟨(R Z298 u102 102),(R (R Z5057 u84 84) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1193,(R (R Z5868 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z7126 u52 52) u116 116),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3789⟩,⟨⟨(R u76 Z522 76),(R Z5231 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1536 126),(R (R Z6254 u28 28) u77 77),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7503,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u102 102),(R (R Z6710 u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7801 u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4399⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4935,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1075 u117 117),(R (R Z5692 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2164,(R (R (R Z6930 u52 52) u77 77) u116 116),Z2164,Z2164⟩,Z3572⟩,⟨⟨(R u71 Z327 71),(R Z5108 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R (R Z6022 u52 52) u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7220,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3858⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1591,Z6350,Z1591,Z1591⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7584,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4216⟩,⟨⟨(R u76 Z797 76),Z5466,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1815 u107 107),Z6757,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3324,Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4977,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5775 u117 117),Z1108,Z1108⟩,⟨Z2212,Z6978,Z2212,Z2212⟩,Z3645⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1373,Z6102,Z1373,Z1373⟩,⟨Z2560,(R (R Z7288 u52 52) u116 116),Z2560,Z2560⟩,Z3881⟩,⟨⟨Z653,(R (R Z5318 u90 90) u107 107),Z653,Z653⟩,⟨Z1649,Z6434,Z1649,Z1649⟩,⟨(R u121 Z2955 121),Z7656,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4267 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5508 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1857 104),(R (R Z6804 u52 52) u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3384,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5022 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,(R Z7059 u77 77),Z2280,Z2280⟩,Z3725⟩,⟨⟨(R Z436 u77 77),(R Z5194 u90 90),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u76 Z1430 76),Z6174,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2637 u52 52),(R (R Z7409 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4114⟩,⟨⟨Z704,(R Z5361 u90 90),Z704,Z704⟩,⟨(R u65 Z1701 65),Z6586,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3020 57),(R Z7763 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4332⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z6845 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3451,(R (R Z4670 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4688,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R (R Z5616 u63 63) u127 127),Z938,Z938⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6860,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3469⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5842 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2286 76),(R Z7072 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3760⟩,⟨⟨(R u76 Z470 76),(R (R Z5204 u90 90) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1461,Z6198,Z1461,Z1461⟩,⟨(R Z2661 u116 116),(R (R Z7459 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),(R (R Z5378 u90 90) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1723 38),Z6626,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z3034 57),Z7778,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4914 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5667,Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z6905,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3530⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1223 120),Z5970,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2393 126),Z7148,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3806⟩,⟨⟨(R u76 Z575 76),(R Z5249 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1553,Z6294,Z1553,Z1553⟩,⟨(R u126 Z2816 126),Z7515,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4184 u84 84)⟩,⟨⟨Z774,(R (R Z5413 u90 90) u117 117),Z774,Z774⟩,⟨Z1770,Z6725,Z1770,Z1770⟩,⟨(R u62 Z3181 62),Z7827,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4946 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1083,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1083,Z1083⟩,⟨Z2185,Z6939,Z2185,Z2185⟩,Z3591⟩,⟨⟨(R u71 Z332 71),(R (R Z5123 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1312 u28 28),Z6043,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u104 Z2495 104),(R Z7250 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3863⟩,⟨⟨(R u76 Z591 76),(R (R Z5297 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1605 u127 127),Z6370,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2942 57),(R (R Z7603 u52 52) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4231⟩,⟨⟨Z808,(R (R Z5472 u63 63) u127 127),Z808,Z808⟩,⟨Z1822,(R Z6773 u77 77),Z1822,Z1822⟩,Z3351,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4990 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1123,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1123,Z1123⟩,⟨Z2247,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2247,Z2247⟩,Z3658⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5172 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1379,Z6122,Z1379,Z1379⟩,⟨Z2585,(R Z7298 u77 77),Z2585,Z2585⟩,Z4056⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5331 u90 90) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1658 u128 128),(R (R Z6486 u52 52) u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2963 121),(R Z7693 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4294 u90 90)⟩,⟨⟨Z875,Z5549,Z875,Z875⟩,⟨(R u109 Z1908 109),Z6814,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z3412,(R Z4599 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4707 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z961,(R Z5634 u117 117),Z961,Z961⟩,⟨(R u71 Z2021 71),Z6866,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3501⟩,⟨⟨(R u38 Z267 38),(R Z5043 u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1167 71),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u109 Z2322 109),Z7078,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3776⟩,⟨⟨Z484,Z5212,Z484,Z484⟩,⟨(R Z1495 u125 125),Z6222,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2735,(R (R Z7488 u52 52) u116 116),Z2735,Z2735⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R Z5384 u90 90) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,Z6658,Z1740,Z1740⟩,⟨Z3071,Z7791,Z3071,Z3071⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,(R Z5673 u107 107),Z1051,Z1051⟩,⟨Z2136,(R Z6920 u77 77),Z2136,Z2136⟩,Z3547⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z5990 u28 28),Z1235,Z1235⟩,⟨(R u109 Z2431 109),(R (R Z7168 u52 52) u116 116),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3823⟩,⟨⟨(R u76 Z579 76),(R Z5273 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1565,Z6314,Z1565,Z1565⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R (R Z7529 u28 28) u52 52) u116 116),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u76 Z785 76),Z5429,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1782,Z6733,Z1782,Z1782⟩,⟨(R u126 Z3206 126),(R (R Z7838 u52 52) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4957 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R (R Z5757 u107 107) u117 117),Z1095,Z1095⟩,⟨Z2194,Z6950,Z2194,Z2194⟩,Z3613⟩,⟨⟨(R u7 Z337 7),(R Z5132 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R Z6063 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),Z7258,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3873⟩,⟨⟨(R u76 Z595 76),(R (R Z5302 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6386,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2946 57),(R (R Z7628 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4247⟩,⟨⟨(R u1 Z823 1),Z5489,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6786,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,Z3357,Z4567⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5000,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1127,(R Z5800 u107 107),Z1127,Z1127⟩,⟨Z2254,(R (R Z7032 u52 52) u116 116),Z2254,Z2254⟩,Z3707⟩,⟨⟨(R u1 Z392 1),(R Z5181 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,Z6138,Z1389,Z1389⟩,⟨(R Z2610 u116 116),(R Z7308 u77 77),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4071⟩,⟨⟨Z693,(R Z5350 u90 90),Z693,Z693⟩,⟨(R u1 Z1672 1),(R Z6539 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4308 u90 90)⟩,⟨⟨Z882,(R (R (R Z5558 u63 63) u107 107) u127 127),Z882,Z882⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6829 u28 28),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,Z3424,(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R Z5642 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6880,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3512⟩,⟨⟨(R Z295 u102 102),(R (R Z5050 u63 63) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u109 (R Z2345 u77 77) 109) u125 125),(R (R Z7105 u52 52) u116 116),(R (R u109 (R Z2345 u77 77) 109) u125 125),(R (R u109 (R Z2345 u77 77) 109) u125 125)⟩,Z3783⟩,⟨⟨(R Z517 u12 12),(R Z5218 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1499 u77 77) u125 125),(R Z6242 u77 77),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u62 Z2777 62),Z7497,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5397 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,(R (R Z6694 u52 52) u116 116),Z1754,Z1754⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7796 u52 52) u116 116),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4375⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4928 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2159 u46 46),(R Z6925 u77 77),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3568⟩,⟨⟨(R u71 Z324 71),(R (R Z5098 u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),Z6006,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7202,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R u76 Z583 76),(R Z5279 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1584,Z6334,Z1584,Z1584⟩,⟨(R u120 (R u104 Z2907 104) 120),(R (R Z7566 u52 52) u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,Z4203⟩,⟨⟨Z794,Z5449,Z794,Z794⟩,⟨Z1791,Z6744,Z1791,Z1791⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z7852 u52 52) u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨Z87,(R (R Z4965 u63 63) u127 127),Z87,Z87⟩,⟨(R Z1102 u30 30),(R Z5770 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2204,(R (R Z6969 u52 52) u116 116),Z2204,Z2204⟩,Z3619⟩,⟨⟨(R u71 Z361 71),(R Z5151 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z6090,Z1369,Z1369⟩,⟨(R u121 Z2541 121),(R (R Z7270 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3877⟩,⟨⟨Z620,(R (R (R Z5309 u63 63) u117 117) u127 127),Z620,Z620⟩,⟨Z1638,Z6398,Z1638,Z1638⟩,⟨(R u121 Z2951 121),(R (R Z7641 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4256 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5498 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1849 104),Z6799,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z3375,Z4583⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5017 u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1137 7),(R Z5805 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2264 u12 12),(R (R Z7051 u52 52) u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3713⟩,⟨⟨(R u65 Z422 65),(R (R Z5188 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z6162 u52 52) u116 116),Z1393,Z1393⟩,⟨Z2632,(R Z7379 u77 77),Z2632,Z2632⟩,Z4095⟩,⟨⟨(R Z701 u77 77),(R Z5356 u90 90),(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R u65 Z1695 65),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7751 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4322⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5573 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z6837 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3430,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4732 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R (R Z5652 u63 63) u127 127),Z982,Z982⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6892,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,Z3521⟩,⟨⟨(R u7 Z302 7),(R Z5059 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7129 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3792⟩,⟨⟨(R u76 Z525 76),(R (R Z5234 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1541 126),(R Z6258 u77 77),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2790 62),Z7508,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R Z5404 u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u102 102),(R Z6715 u77 77),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z3120 u128 128),Z7812,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4936 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R Z5694 u117 117),Z1076,Z1076⟩,⟨Z2173,Z6934,Z2173,Z2173⟩,Z3574⟩,⟨⟨(R u71 Z328 71),(R Z5110 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z6026,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2482 104),Z7223,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3859⟩,⟨⟨(R u76 Z587 76),Z5292,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1601 u127 127),Z6354,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2938 57),(R (R Z7586 u52 52) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4218 u107 107)⟩,⟨⟨Z798,Z5467,Z798,Z798⟩,⟨(R Z1816 u107 107),Z6760,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3326,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4978 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,Z5777,Z1113,Z1113⟩,⟨Z2242,(R (R Z6980 u52 52) u116 116),Z2242,Z2242⟩,Z3647⟩,⟨⟨(R u71 Z365 71),(R (R Z5158 u84 84) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1374,(R Z6106 u77 77),Z1374,Z1374⟩,⟨Z2570,Z7289,Z2570,Z2570⟩,Z3935⟩,⟨⟨Z654,(R Z5320 u90 90),Z654,Z654⟩,⟨(R Z1654 u128 128),(R (R Z6442 u52 52) u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2956 121),(R (R Z7676 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4275 u90 90)⟩,⟨⟨(R u65 Z854 65),Z5509,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R Z6808 u28 28),Z1859,Z1859⟩,Z3385,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2281 76),(R Z7060 u77 77),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3732⟩,⟨⟨Z440,(R Z5196 u90 90),Z440,Z440⟩,⟨(R u76 Z1439 76),Z6178,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2652,(R (R Z7421 u52 52) u116 116),Z2652,Z2652⟩,Z4115⟩,⟨⟨Z705,(R (R (R Z5362 u63 63) u90 90) u127 127),Z705,Z705⟩,⟨(R u65 Z1703 65),(R (R Z6594 u52 52) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3021 57),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4334 u107 107)⟩,⟨⟨Z917,(R (R Z5586 u63 63) u127 127),Z917,Z917⟩,⟨(R u7 Z1997 7),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3452,(R (R Z4671 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22311 ok22311)
