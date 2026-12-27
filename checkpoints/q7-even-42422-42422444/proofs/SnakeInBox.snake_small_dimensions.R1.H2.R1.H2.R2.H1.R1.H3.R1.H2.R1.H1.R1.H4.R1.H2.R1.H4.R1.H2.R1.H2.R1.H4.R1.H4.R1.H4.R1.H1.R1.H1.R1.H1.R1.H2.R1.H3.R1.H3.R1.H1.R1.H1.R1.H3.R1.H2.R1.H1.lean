import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900803497686532120) (lf 87971265708058) (lf 57349)) (node (lf 22542605918217) (lf 981894675969933352) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 1008922871206674496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753462198448) (lf 1103490771497566246) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 352267) (lf 125353654517818) (lf 101166210547750) (lf 352267)) (node (lf 12819226795) (lf 1026915279751970860) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400518164) (lf 8265123246295321624660) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 208914994790492) (lf 1130525565414785092) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 3556941843) (lf 1117018061242564708) (lf 999910174930747466) (lf 3556941843)) (node (lf 4362592311) (lf 981901273039798324) (lf 4362592311) (lf 4362592311)) (node (lf 6510338139) (lf 1130517864806744072) (lf 6510338139) (lf 6510338139)) (node (lf 3162407) (lf 6494001586253917896712) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 954846691000483864) (lf 12819112095) (lf 12819112095)) (node (lf 127007486189767) (lf 8486511180285328752694) (lf 127007486189767) (lf 127007486189767)) (node (lf 56631493189671) (lf 1103489671180615706) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 828752500785184780) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 9329000488) (lf 90170691616804) (lf 1335435)) (node (lf 783720904639398026) (lf 1117009263874179112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 1117018059967332416) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 1130512369530224682) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 119856096297024) (lf 855785096081817648) (lf 647185)) (node (lf 1466419) (lf 8486529189186280128556) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 9150593986731289870426) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986864223) (lf 138002265997386) (lf 7986864223) (lf 7986864223))) (node (node (lf 1253523) (lf 7379472332187444281368) (lf 1253523) (lf 1253523)) (node (lf 21475369008) (lf 1117018059967332404) (lf 21475369008) (lf 21475369008)) (node (lf 1585320401457348688) (lf 1103475376589717516) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 101164197281800) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 981879282806915112) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 954873077803057210) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108012517094375590) (lf 12349341813) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3514795) (lf 891789697939456012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 9328754740) (lf 891820489096872004) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 819749693805723692) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502259728) (lf 8265123239698251857992) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958565) (lf 1130525564072607792) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 126450682920971) (lf 107764488273988) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1116992771199516724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905995) (lf 137997837049864) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 1130534363252768862) (lf 3326211) (lf 3326211))) (node (node (lf 10805780617) (lf 819738700165857304) (lf 10805780617) (lf 10805780617)) (node (lf 14161633475) (lf 954863182198341686) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 137998105247756) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 936823495189987336) (lf 3277119) (lf 3277119))) (node (node (lf 29139809902627) (lf 136347495333928) (lf 29139809902627) (lf 29139809902627)) (node (lf 936859236700815496) (lf 1035944469373550650) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030211084331) (lf 16845635688) (lf 61030211084331) (lf 61030211084331)) (node (lf 3285391) (lf 87970863054868) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926082057) (lf 900819985864507403) (lf 792723701350400036) (lf 40134926082057)) (node (lf 1433647) (lf 94565114003500) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 1035944469373550668) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 16845832296) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 1035947767908483083) (lf 7453367415764194721854) (lf 14027202705)) (node (lf 16644513974) (lf 125351036977204) (lf 16644513974) (lf 16644513974)) (node (lf 1810525) (lf 1103472077786349576) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 7305604282303086018568) (lf 3211535) (lf 3211535))) (node (node (lf 981871590588432522) (lf 83569997774872) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907571875973) (lf 981884780365316150) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 1103489670777962516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162443) (lf 7674512144379207122956) (lf 3162443) (lf 3162443))) (node (node (lf 1026915284114751620) (lf 123151745237032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 1117019159478976570) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941733) (lf 1130514568150859812) (lf 1941733) (lf 1941733)) (node (lf 3375485) (lf 882786896731209748) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548869) (lf 83572212711448) (lf 7010528444612839030810) (lf 548869)) (node (lf 57727112241161) (lf 109958276907048) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 1117009263874179136) (lf 5436465227) (lf 5436465227)) (node (lf 140753327751344) (lf 137999850078246) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1400971) (lf 7114014731) (lf 855775195645329446) (lf 1400971)) (node (lf 16040583343) (lf 8265096202707324796972) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364884) (lf 9150566961834990714964) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056381) (lf 1130534361507938372) (lf 2056381) (lf 2056381))) (node (node (lf 3556941829) (lf 136348770959466) (lf 3556941829) (lf 3556941829)) (node (lf 4228341807) (lf 116555346772020) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 134699302060040) (lf 6376087631) (lf 6376087631)) (node (lf 3326247) (lf 747672311913824264) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 8486511163792654336024) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278210) (lf 1035927976967716918) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 108203214782563847118798918) (lf 1130517866014703642) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359067) (lf 828753600296828940) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 94561892663303) (lf 96767761383472) (lf 1597603)) (node (lf 1417261) (lf 119853881704488) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 981894675969966152) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 138000118513706) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 126453166161984) (lf 891809489148756016) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 9150620983040286703660) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 1035947768177016922) (lf 66526963769417) (lf 66526963769417)) (node (lf 210014640652382) (lf 138002266128458) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1302675) (lf 83566776451096) (lf 1302675) (lf 1302675)) (node (lf 5570601027) (lf 100059853570102) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212065) (lf 134702523580428) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473717) (lf 855758701897170952) (lf 3473717) (lf 3473717))) (node (node (lf 3422904355) (lf 94565113888808) (lf 3422904355) (lf 3422904355)) (node (lf 48933166948361) (lf 109958276907066) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 138001461280830) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 76972793987084) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 125353654517812) (lf 108862389420102) (lf 10000375941)) (node (lf 95119232770189) (lf 954857684640104492) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206729) (lf 8412724213885960978504) (lf 15101206729) (lf 15101206729)) (node (lf 2007269) (lf 134702926594110) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 136347495530507) (lf 108864000032838) (lf 3288473609)) (node (lf 12416639155) (lf 116553870164020) (lf 12416639155) (lf 12416639155)) (node (lf 12765570287955625001034) (lf 138001460928574) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3383707) (lf 720652915320127496) (lf 3383707) (lf 3383707))) (node (node (lf 101715631349909) (lf 83567179153432) (lf 101715631349909) (lf 101715631349909)) (node (lf 46734412161093) (lf 1035927976698970166) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 137998105378828) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 1071931485487693832) (lf 3440961) (lf 3440961))) (node (node (lf 55528357437477) (lf 100060658843688) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 1026940568519524410) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 1130494776941264932) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 828753600833699860) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605869319544422404) (lf 981884783653765174) (lf 891802892078989348) (lf 79791760605869319544422404)) (node (lf 7449485359) (lf 981879282807078956) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 1026940568519524428) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466164312) (lf 1130514569895690302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422773267) (lf 1117012563684425818) (lf 891820484265033796) (lf 3422773267)) (node (lf 16644513944) (lf 954873077803057204) (lf 16644513944) (lf 16644513944)) (node (lf 761947) (lf 1130496974085505032) (lf 761947) (lf 761947)) (node (lf 3326223) (lf 891800696276959240) (lf 3326223) (lf 3326223))) (node (node (lf 1812111373) (lf 8265042148516679974936) (lf 1812111373) (lf 1812111373)) (node (lf 1026930679425286276) (lf 100062672289846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1099008066820260036) (lf 134700107366420) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457357) (lf 8781316788803793485836) (lf 3457357) (lf 3457357))) (node (node (lf 88859811084653856798556166) (lf 136347495383080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 981894675969933376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960551) (lf 1103503965503078436) (lf 7449960551) (lf 7449960551)) (node (lf 3473789) (lf 7674755343157132083220) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 9328607272) (lf 101165405241370) (lf 548883)) (node (lf 57727649128457) (lf 125351037075496) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 119853881704512) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 1103512761730449446) (lf 974931) (lf 974931))) (node (node (lf 5167751181) (lf 136348770959418) (lf 891813892698193962) (lf 5167751181)) (node (lf 35737416605713) (lf 8412697176895033917484) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827027) (lf 8486529211176512684116) (lf 1827027) (lf 1827027)) (node (lf 2105533) (lf 138001997561926) (lf 2105533) (lf 2105533))) (node (node (lf 117108257235077) (lf 900803493189976088) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819284142) (lf 119853881704500) (lf 12819284142) (lf 12819284142)) (node (lf 15101321423) (lf 1130484879725854732) (lf 15101321423) (lf 15101321423)) (node (lf 3309867) (lf 828759097586614280) (lf 3309867) (lf 3309867))) (node (node (lf 123705863954585) (lf 9150620972045170425880) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259987013) (lf 116553870213178) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 1130534358689366042) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539291) (lf 882806691430170636) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 1026915282369413164) (lf 111063023747146) (lf 1409359877)) (node (lf 24741897609229) (lf 123152416636968) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 109958276939848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056403) (lf 101166881873968) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 981894679258415176) (lf 909831590682116158) (lf 1695889)) (node (lf 100067571941522) (lf 900819985864507444) (lf 100067571941522) (lf 100067571941522)) (node (lf 12691792317210304249880) (lf 1026943867457142880) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105593) (lf 1130525566220091472) (lf 2105593) (lf 2105593))) (node (node (lf 1253401) (lf 954846689523826712) (lf 1253401) (lf 1253401)) (node (lf 6644392003) (lf 981884780365168694) (lf 6644392003) (lf 6644392003)) (node (lf 141302345375905) (lf 1103489670241091596) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408183) (lf 882780299661443080) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 109955995041832) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 123151745384506) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273269289) (lf 134703731703882) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539303) (lf 7453178241490100633620) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221666949) (lf 136347495333895) (lf 6494001601647080685604) (lf 13221666949)) (node (lf 103915728511117) (lf 1116987273641361452) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 1026930673317609544) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 138001998348358) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1026937272601968724) (lf 111063023288394) (lf 10805715085)) (node (lf 135802102669479) (lf 126450682773556) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350219) (lf 138003608412254) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 720657313366704136) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1008889885857628184) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 7822320307239519846454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1035953273856082082) (lf 1130488178797658132) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 6124985642184786214924) (lf 3195205) (lf 3195205))) (node (node (lf 55528894275589) (lf 1035927976698888232) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829040083011) (lf 1026943867054456890) (lf 58829040083011) (lf 58829040083011)) (node (lf 13355938164155175485482) (lf 1130500274499485732) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408249) (lf 909828289731313684) (lf 3408249) (lf 3408249)))) (node (node (node (lf 83572548509828) (lf 9328656442) (lf 828759099599880230) (lf 83572548509828)) (node (lf 4228243495) (lf 900814488574951468) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 123152416637004) (lf 48933972369429) (lf 48933972369429)) (node (lf 140754200477940) (lf 138001460822078) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013707411) (lf 123154631311456) (lf 909835982286176326) (lf 12013707411)) (node (lf 1414164371814629418) (lf 109958276907060) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6241820749) (lf 138001058430984) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 6272631650169745866760) (lf 3195163) (lf 3195163))) (node (node (lf 1279072873453092876) (lf 9150485864056349065240) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1630279) (lf 8412670160794827784246) (lf 1630279) (lf 1630279)) (node (lf 1099008066820014244) (lf 137999447965722) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244369) (lf 765699906978791436) (lf 3244369) (lf 3244369))) (node (node (lf 127005875298467) (lf 119852807749672) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1117002666804314176) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 1103512761596231716) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 936830093333495828) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 119856096297000) (lf 855768597501820954) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 981901273039798312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 123152416636992) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 138001058709546) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 9328754752) (lf 8781505956480817807402) (lf 774698310208405636)) (node (lf 11215908654132681310224) (lf 8412724198492798189612) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 2023623) (lf 1117009263874359380) (lf 2023623) (lf 2023623)) (node (lf 1941725) (lf 1103512763877933126) (lf 1941725) (lf 1941725))) (node (node (lf 954846693886673028) (lf 1026904284635398168) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015575691422) (lf 123152416636980) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708908190) (lf 137999447851020) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 855785093397463048) (lf 3457325) (lf 3457325))) (node (node (lf 123156108132504) (lf 94561892663336) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535120453641) (lf 126450682822714) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 134701584220202) (lf 135805189808295) (lf 135805189808295)) (node (lf 3318163) (lf 101164465717260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 100064886702132) (lf 12349341800) (lf 2483134469)) (node (lf 59926403915789) (lf 1117018059967332392) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 8412670170690432434248) (lf 53331750363153) (lf 53331750363153)) (node (lf 1728691) (lf 1130514568956166192) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 1117002668079775816) (lf 1071961177267748926) (lf 1433759)) (node (lf 1387172460461588500) (lf 1008906378532012084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 1035953265735155812) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 16442523736) (lf 3195139) (lf 3195139))) (node (node (lf 1261056275853246472) (lf 1035911484024455192) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15235326147) (lf 100062672142390) (lf 15235326147) (lf 15235326147)) (node (lf 9445746397716005126304) (lf 1130514566540247052) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440955) (lf 891787498916200456) (lf 3440955) (lf 3440955))) (node (node (lf 15235080355) (lf 123151745187880) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 136347495530554) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 16442982488) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441003) (lf 101165808386068) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 100064886734902) (lf 6494019616045590200356) (lf 581639)) (node (lf 8707655931444491223180) (lf 8412535047308448284716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 1117002666804592712) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 138002669437008) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 116557561544788) (lf 12348883032) (lf 11879456905)) (node (lf 12819292327) (lf 5100798004) (lf 12819292327) (lf 12819292327)) (node (lf 9224371956933029675162) (lf 1103463281693196296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 666607518621007880) (lf 3195149) (lf 3195149))) (node (node (lf 6107389979) (lf 1116976278525132824) (lf 6107389979) (lf 6107389979)) (node (lf 125907571876035) (lf 8486403093894271664182) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930162274341) (lf 1130496974890811412) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227975) (lf 7010429357724455305228) (lf 3227975) (lf 3227975))) (node (node (lf 94569074278532) (lf 109955995090984) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 1035953265466703930) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742765) (lf 1103489671851704356) (lf 7315742765) (lf 7315742765)) (node (lf 3506553) (lf 7453340371076686266388) (lf 3506553) (lf 3506553)))) (node (node (node (lf 109961364504713) (lf 116557561364538) (lf 882806693175001126) (lf 109961364504713)) (node (lf 11879702695) (lf 900814490588217388) (lf 11879702695) (lf 11879702695)) (node (lf 51132995510293) (lf 1117018059967332428) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056411) (lf 1130514570298343492) (lf 2056411) (lf 2056411))) (node (node (lf 1728659) (lf 1035953267949748324) (lf 108858631192646) (lf 1728659)) (node (lf 1548460) (lf 123151745384500) (lf 1548460) (lf 1548460)) (node (lf 14832853205) (lf 1103490769484300296) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 7305649318299359805448) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 8043735262827291246616) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106405347334) (lf 8265123229802647207990) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616103) (lf 1130500273828397082) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 909815095054909452) (lf 3391829) (lf 3391829))) (node (node (lf 126456052375714) (lf 7114063912) (lf 126456052375714) (lf 126456052375714)) (node (lf 51132727140365) (lf 125351037075520) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040730801) (lf 1130500274633703462) (lf 16040730801) (lf 16040730801)) (node (lf 3539327) (lf 101165808435226) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 90117) (lf 954846693215076376) (lf 999887088542007322) (lf 90117)) (node (lf 57727112241189) (lf 1008916274136809512) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939107644646129676) (lf 1026937269984591936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857723101360) (lf 1130512369261789222) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 614411) (lf 126450682773515) (lf 999900283486847014) (lf 614411)) (node (lf 16040452267) (lf 1035922479140929580) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 8412697198885266473044) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105595) (lf 134703328591940) (lf 2105595) (lf 2105595))) (node (node (lf 3556974613) (lf 126453166194790) (lf 114356189331536) (lf 3556974613)) (node (lf 4362592303) (lf 1008922871206674484) (lf 4362592303) (lf 4362592303)) (node (lf 53332690034719) (lf 134699301928968) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 828753600028393480) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 9150539907251877609496) (lf 14966595743) (lf 14966595743)) (node (lf 15503794375) (lf 1008906379203444790) (lf 15503794375) (lf 15503794375)) (node (lf 65428391780391) (lf 1130511268944838682) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178841) (lf 7010501415318493364236) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 136347495235591) (lf 101166211137574) (lf 1597579)) (node (lf 95669055742090) (lf 1008926169741606952) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040730831) (lf 1117019159478976576) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 1103492970789290026) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 123151745286155) (lf 101166881636400) (lf 385055)) (node (lf 3691421747) (lf 1026915280154820652) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 8486529214475047567450) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986864191) (lf 1103503968053215306) (lf 7986864191) (lf 7986864191))) (node (node (lf 12282224793) (lf 7822194189957278826520) (lf 12282224793) (lf 12282224793)) (node (lf 1597507) (lf 126450951569460) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 1130496974353940492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375413) (lf 101164197412872) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 1008900880973791272) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 981894675969933370) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720617126) (lf 16443179168) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539297) (lf 909804096448970764) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000343173) (lf 116557561364532) (lf 107762877661252) (lf 10000343173)) (node (lf 97318390292645) (lf 94562295382060) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 8412697192288196706376) (lf 123709085573321) (lf 123709085573321)) (node (lf 958549) (lf 138000521297968) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 126453166161996) (lf 107764488405060) (lf 1140957193)) (node (lf 1396180759832092722) (lf 4295442484) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 52232909905947) (lf 137998105485324) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 134706147213416) (lf 3350935) (lf 3350935))) (node (node (lf 12416458905) (lf 7822239225953552613400) (lf 12416458905) (lf 12416458905)) (node (lf 15235375299) (lf 981884780365217846) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 1103503963892465676) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 936823496263729160) (lf 3350935) (lf 3350935))) (node (node (lf 29140078338083) (lf 100059450884136) (lf 29140078338083) (lf 29140078338083)) (node (lf 110514207752328) (lf 116555346772026) (lf 110514207752328) (lf 110514207752328)) (node (lf 59930564976683) (lf 134706147623022) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342703) (lf 999887088139354132) (lf 3342703) (lf 3342703)))) (node (node (node (lf 79790579942186610048679940) (lf 100060658843655) (lf 855785095276511268) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 1116987273641410604) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 116555346772044) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 138004682702958) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1035947770391609434) (lf 909831584239665214) (lf 1204243)) (node (lf 136351858475160) (lf 7114063924) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510321755) (lf 1130493675550572552) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 693629116385280008) (lf 3244303) (lf 3244303))) (node (node (lf 119857371897994) (lf 1116976278525181976) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377182341) (lf 1008906378532192310) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 1103492969312894996) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195211) (lf 666609716570521612) (lf 3195211) (lf 3195211))) (node (node (lf 125355869642884) (lf 125351036928040) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263322349706) (lf 136347495776314) (lf 113263322349706) (lf 113263322349706)) (node (lf 1941677) (lf 1103496268921569316) (lf 1941677) (lf 1941677)) (node (lf 3391869) (lf 882786897804951572) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286727) (lf 1116976279800709144) (lf 855785094605422618) (lf 286727)) (node (lf 26940786647049) (lf 1117002666804314152) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 1008926169741606976) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 1130525563401519142) (lf 974965) (lf 974965))) (node (node (lf 1663115) (lf 9329000506) (lf 1071947978162110502) (lf 1663115)) (node (lf 8781505959783715651750) (lf 8412670155297269645356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098995421161226388) (lf 8412724220483030745172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105589) (lf 1130514570432561222) (lf 2105589) (lf 2105589))) (node (node (lf 5704425477) (lf 774702701744554008) (lf 5704425477) (lf 5704425477)) (node (lf 4228341791) (lf 1117009263874179124) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 137997836943368) (lf 6376087583) (lf 6376087583)) (node (lf 3162411) (lf 8781397851398063046664) (lf 3162411) (lf 3162411))) (node (node (lf 1564831) (lf 9150593950447406153752) (lf 1564831) (lf 1564831)) (node (lf 1646665) (lf 1116992771199942710) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 137999044771866) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 828755799320117260) (lf 3391835) (lf 3391835)))) (node (node (node (lf 873787397950750852) (lf 94567328596012) (lf 104465953980478) (lf 873787397950750852)) (node (lf 26941055131685) (lf 1117012562409111592) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 1008916274136842312) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 1130525563669954602) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 9329000512) (lf 909823887658270768) (lf 1187979)) (node (lf 3959873587) (lf 1116987273641803820) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 9150621008329054142554) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014640652350) (lf 1103512764146368586) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1499283) (lf 83567179104280) (lf 1499283) (lf 1499283)) (node (lf 5033746499) (lf 900819985864540214) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 138001058463756) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506485) (lf 855758702970912776) (lf 3506485) (lf 3506485))) (node (node (lf 6644129827) (lf 1116987273641295912) (lf 6644129827) (lf 6644129827)) (node (lf 57729259970569) (lf 1117002666804314170) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 134703329050692) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506533) (lf 720660612706942996) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 126450682724363) (lf 111061412544586) (lf 11074117765)) (node (lf 103915460059277) (lf 1008900880973856812) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085524113) (lf 8486511190180933402696) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007253) (lf 138001461477438) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 136348770959436) (lf 1071965575314260038) (lf 5435957257)) (node (lf 105015777091751) (lf 119852807700532) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 138001997799494) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178761) (lf 828739306377019400) (lf 3178761) (lf 3178761))) (node (node (lf 101715094446217) (lf 83567984459800) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530505183301) (lf 100062672191542) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 1103512759985618956) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 5682263784414951669772) (lf 3506497) (lf 3506497))) (node (node (lf 29139809902597) (lf 954863182198259752) (lf 29139809902597) (lf 29139809902597)) (node (lf 50033081294923) (lf 1035947767908483130) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355938164705535475786) (lf 1103475378200330276) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424627) (lf 828759098391920660) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760605869320014209030) (lf 100064887128118) (lf 909817290588504100) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 1026915279751872556) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1035947767908483148) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 1130517868430622782) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570256915) (lf 1026943869671735392) (lf 936856480538820676) (lf 5570256915)) (node (lf 34638576115739) (lf 1008916274136809524) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 1103478674856214536) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 87970057748488) (lf 3408153) (lf 3408153))) (node (node (lf 6241345549) (lf 8412616101106624823320) (lf 6241345549) (lf 6241345549)) (node (lf 8412670170696942895236) (lf 1116992771199696950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260004) (lf 137998642249748) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490125) (lf 6051225687487578062860) (lf 3490125) (lf 3490125))) (node (node (lf 88859811120682653817520134) (lf 109955995140136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 1008916274136809536) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960527) (lf 1130525563267301412) (lf 7449960527) (lf 7449960527)) (node (lf 3506557) (lf 909808494495481876) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 9328656424) (lf 101165405372442) (lf 548899)) (node (lf 1400875) (lf 126450682921000) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1117012562409111616) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 1130534359494672422) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 109955995140107) (lf 101166479114282) (lf 81000834017446539126980612)) (node (lf 35737416572945) (lf 8486484153190006341676) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728711) (lf 1026937270387376212) (lf 1728711) (lf 1728711)) (node (lf 2007277) (lf 1130525565549002822) (lf 2007277) (lf 2007277))) (node (node (lf 83572884127876) (lf 83567984312344) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819284126) (lf 1117012562409111604) (lf 12819284126) (lf 12819284126)) (node (lf 15101321375) (lf 1130488178260787212) (lf 15101321375) (lf 15101321375)) (node (lf 3326251) (lf 7010555456314998652936) (lf 3326251) (lf 3326251))) (node (node (lf 123705863905425) (lf 1116976278525526040) (lf 123705863905425) (lf 123705863905425)) (node (lf 40136939708425) (lf 119852807749690) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 134701181567012) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211615) (lf 891813890684928012) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483101701) (lf 94565113888779) (lf 114361558630480) (lf 2483101701)) (node (lf 26941055082509) (lf 1117015860944044072) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1117002666804346952) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 138001058758704) (lf 2056371) (lf 2056371))) (node (node (lf 1302667) (lf 1008916277022687304) (lf 936853188446388286) (lf 1302667)) (node (lf 1387172460461703204) (lf 100060658843700) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691900407449987481624) (lf 9150612004428334268512) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17249018081) (lf 138002668781648) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945329673) (lf 981868287690702872) (lf 48929945329673) (lf 48929945329673)) (node (lf 13356277955) (lf 1008906378532044854) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564942032) (lf 1103490769752735756) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 882780300735184904) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 5100699688) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 125351037075514) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 138002266587210) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309929) (lf 693635712381304852) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221798021) (lf 136347495333899) (lf 828753601907441700) (lf 13221798021)) (node (lf 103915460010125) (lf 7379517379178834346028) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 9150611991234194735176) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 134703731900490) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 1035944469373550603) (lf 114361558040656) (lf 11879456909)) (node (lf 16577405111) (lf 7114014772) (lf 16577405111) (lf 16577405111)) (node (lf 122610245066955) (lf 138004682154094) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 6124985639985762959368) (lf 3293449) (lf 3293449))) (node (node (lf 3959676955) (lf 1026904284635545624) (lf 3959676955) (lf 3959676955)) (node (lf 97926681079912863791333380) (lf 8043681236124437119030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 134700913033236) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 6272559594774731063308) (lf 3260741) (lf 3260741))) (node (node (lf 88255274378863047984037892) (lf 100062672109608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 1035951066443415610) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941613) (lf 134702523777060) (lf 1941613) (lf 1941613)) (node (lf 3424633) (lf 936849887495585812) (lf 3424633) (lf 3424633)))) (node (node (node (lf 900803498022609028) (lf 109960491499578) (lf 7010555472807673069606) (lf 900803498022609028)) (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076869) (lf 1117015860944044108) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284664) (lf 1130534361105285182) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161191059) (lf 1117015860944044043) (lf 909835983359918150) (lf 14161191059)) (node (lf 1414164371814629402) (lf 1117002666804314164) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 761941) (lf 1130507969201946632) (lf 761941) (lf 761941)) (node (lf 3277083) (lf 6493992579054663139336) (lf 3277083) (lf 3277083))) (node (node (lf 156136825323532) (lf 954846689524023320) (lf 156136825323532) (lf 156136825323532)) (node (lf 12027628456416746422278) (lf 8486457137089800208438) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892455) (lf 1130493676758532122) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 101165808320524) (lf 3342673) (lf 3342673))) (node (node (lf 127005875364007) (lf 123151745286184) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 116553870311488) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 1130534359360454692) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408255) (lf 81370840498196) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 125353654517800) (lf 936833391868379162) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1008922871206674472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1117015860944044096) (lf 7449862223) (lf 7449862223)) (node (lf 13651122103079349665842) (lf 1130507971483648042) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 94567664820362) (lf 116553870213127) (lf 891806190613872682) (lf 94567664820362)) (node (lf 11879702701) (lf 8486511174787770613804) (lf 11879702701) (lf 11879702701)) (node (lf 135254830104774) (lf 8412724223781565628506) (lf 135254830104774) (lf 135254830104774)) (node (lf 1941693) (lf 1130534361642156102) (lf 1941693) (lf 1941693))) (node (node (lf 116558232961156) (lf 1035911484024356888) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028272) (lf 1117015860944044084) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 1103472078054785036) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 882806691161735176) (lf 3522861) (lf 3522861))) (node (node (lf 123156108132496) (lf 94562295316520) (lf 123156108132496) (lf 123156108132496)) (node (lf 57730333745223) (lf 7114063930) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846534) (lf 138000119103530) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408225) (lf 101164465848332) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 9328607284) (lf 130854233047150) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 126450951569448) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 101553310987325458780586000) (lf 8486457146985404858440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056518695862450) (lf 1130517867491098672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695903) (lf 116557561364556) (lf 891820490707484740) (lf 1695903)) (node (lf 1499191) (lf 1026920777309929524) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 9150621013826612281444) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227907) (lf 16845176920) (lf 3227907) (lf 3227907))) (node (node (lf 10805780629) (lf 83569997676568) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 1116992771199549494) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564843680) (lf 1103496267310956556) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473723) (lf 8191246156226359771144) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 125351036878888) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 981901273039798330) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 134705073881182) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457387) (lf 855771900063236116) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 100059853537291) (lf 7453250307880231714852) (lf 1122313)) (node (lf 8707709976289488486540) (lf 900814488306401324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12470404363979179180050) (lf 981901273039798348) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 16712130791) (lf 16443179096) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 130854232637528) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 116553870213172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1130488177992351752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 720660611901636616) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 900803493190172696) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 900819988146356278) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 134702523645972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 7231790286609372577804) (lf 3260743) (lf 3260743))) (node (node (lf 125355869642914) (lf 5100748840) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 125351439925306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 1103490771363348516) (lf 7315693645) (lf 7315693645)) (node (lf 3539321) (lf 855765298966937620) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138699) (lf 119856096297018) (lf 891813892429758502) (lf 1138699)) (node (lf 12819243183) (lf 954857684640301100) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632900) (lf 126450951569484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958573) (lf 1103496271069052996) (lf 958573) (lf 958573))) (node (node (lf 12013756563) (lf 125351439925259) (lf 936859779073704010) (lf 12013756563)) (node (lf 1564735) (lf 125351037075508) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130512367248523272) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 738665112659066888) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 8265096191712208519192) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 8486484158687564480566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427989127207) (lf 134702523695130) (lf 65427989127207) (lf 65427989127207)) (node (lf 3424597) (lf 87970326183948) (lf 3424597) (lf 3424597))) (node (node (lf 126456052433063) (lf 136347495432232) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928820162573) (lf 7114162240) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906513073) (lf 134702523793446) (lf 15906513073) (lf 15906513073)) (node (lf 9328607239) (lf 855771900465889306) (lf 9328607239) (lf 9328607239)))))) (node (node (node (node (node (lf 155653) (lf 1008889888743620632) (lf 87971265839130) (lf 155653)) (node (lf 26940786663433) (lf 1026930672914726952) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 1035944469373550656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153052362329948336) (lf 1130514568285077542) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1155211) (lf 126453166161978) (lf 101166210678822) (lf 1155211)) (node (lf 12819226791) (lf 94565114150956) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 8486484175180238897236) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 138001863475268) (lf 2056429) (lf 2056429))) (node (node (lf 5704458261) (lf 1117019159478976523) (lf 1071971067906162768) (lf 5704458261)) (node (lf 4362592287) (lf 1026937269984591924) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 137997836812296) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 7010510420318724866056) (lf 3227943) (lf 3227943))) (node (node (lf 1302683) (lf 9150566928849641881624) (lf 1302683) (lf 1302683)) (node (lf 15503777987) (lf 9150593966940080570422) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 1130512368456482842) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211609) (lf 7453223273088327909388) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1335443) (lf 136348770959400) (lf 93469226500138) (lf 1335443)) (node (lf 94569476931722) (lf 1026940568519524392) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893198023) (lf 136347495776320) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 1130514568553513002) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 125351036977163) (lf 101166881767472) (lf 647199)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 1026940568922259546) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986733119) (lf 1130525565817438282) (lf 7986733119) (lf 7986733119))) (node (node (lf 1302681) (lf 8264916047727113371672) (lf 1302681) (lf 1302681)) (node (lf 4765294659) (lf 1117019159478976564) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098192) (lf 1103478675124649996) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391797) (lf 1071957875511640072) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 1026915279751708712) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 1008916274136809530) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 16845832352) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 909804097522712588) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 119856096297012) (lf 107762877792324) (lf 11074084997)) (node (lf 97318390292621) (lf 900814488306352172) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448521) (lf 8486484168583169130568) (lf 14027448521) (lf 14027448521)) (node (lf 958517) (lf 1130534360165761072) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 7114162187) (lf 1071964475802632260) (lf 3288473613)) (node (lf 1396180759362289702) (lf 109955995090996) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52232909840411) (lf 137999716098084) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 138004682096744) (lf 3449251) (lf 3449251))) (node (node (lf 12416393353) (lf 8264961083723387158552) (lf 12416393353) (lf 12416393353)) (node (lf 8338874188302428700867) (lf 1008906378532094006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 1130525561656688652) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 74773770731528) (lf 3375425) (lf 3375425))) (node (node (lf 55528894275619) (lf 100059853537320) (lf 55528894275619) (lf 55528894275619)) (node (lf 114362699792520) (lf 1117009263874179130) (lf 114362699792520) (lf 114362699792520)) (node (lf 61030076801099) (lf 138004682506350) (lf 61030076801099) (lf 61030076801099)) (node (lf 3482023) (lf 87970863185940) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760533807327459983364) (lf 100060658843659) (lf 101166076461092) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 94563100786732) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 1117009263874179148) (lf 1794259) (lf 1794259)) (node (lf 2023607) (lf 1130511271360757822) (lf 2023607) (lf 2023607))) (node (node (lf 1812111379) (lf 119853881704459) (lf 999903577189843006) (lf 1812111379)) (node (lf 136351858475160) (lf 136347495432244) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869909) (lf 1103473177297993736) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 101165808287752) (lf 3260687) (lf 3260687))) (node (node (lf 119857170497674) (lf 900803493458673688) (lf 119857170497674) (lf 119857170497674)) (node (lf 1026937276696404162) (lf 1026920777310109750) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 125909316706469) (lf 1103496267847827476) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 8191020978444014092300) (lf 3244363) (lf 3244363))) (node (node (lf 56628540153895) (lf 126450682773544) (lf 56628540153895) (lf 56628540153895)) (node (lf 119860593516682) (lf 109956263641152) (lf 119860593516682) (lf 119860593516682)) (node (lf 15906676909) (lf 1130517866685792292) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 891794095985967124) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286731) (lf 94567328481320) (lf 891813891624452122) (lf 286731)) (node (lf 57727649128485) (lf 116553870311464) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 1026940568519524416) (lf 6376005711) (lf 6376005711)) (node (lf 958515) (lf 134701315325990) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 136347495383047) (lf 855785095679164458) (lf 1155085)) (node (lf 1450033) (lf 954857686116761644) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 8486511196778003169364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105581) (lf 1130517868967493702) (lf 2105581) (lf 2105581))) (node (node (lf 5704687637) (lf 83566373699608) (lf 5704687637) (lf 5704687637)) (node (lf 96111964126363120197550110) (lf 1008926169741606964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756454942) (lf 1130534357481406472) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 828755799051681800) (lf 3195179) (lf 3195179))) (node (node (lf 1826975) (lf 8486529178191163850776) (lf 1826975) (lf 1826975)) (node (lf 44535120453701) (lf 109955995140154) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 1130525562596212762) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440987) (lf 7453250294686092181516) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 94562295316491) (lf 107764488863812) (lf 1089541)) (node (lf 26941055131661) (lf 1026943867054456872) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 1026930672914759752) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 138000118644778) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 136348770959424) (lf 882809992917844030) (lf 1302673)) (node (lf 12282388643) (lf 100059450884148) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 1117012562409242714) (lf 66526963769369) (lf 66526963769369)) (node (lf 210014640521278) (lf 1130534361910591562) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1499295) (lf 900803493190074392) (lf 1499295) (lf 1499295)) (node (lf 5570617411) (lf 100060658876470) (lf 5570617411) (lf 5570617411)) (node (lf 123710025113761) (lf 1103486371706159116) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522869) (lf 7305793433487435923464) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 100059182432296) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 116553870311482) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 138001863934020) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539301) (lf 828747003763834900) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 126453166161972) (lf 114359947427920) (lf 13221601413)) (node (lf 103915728511141) (lf 1026915279751774252) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399313) (lf 9150593976835685220424) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 134703329247300) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 981901276328181844) (lf 936859785516154954) (lf 5436219409)) (node (lf 12819308727) (lf 123151745237044) (lf 12819308727) (lf 12819308727)) (node (lf 12765570287955624935450) (lf 138002266234954) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211529) (lf 7305541231908302716936) (lf 3211529) (lf 3211529))) (node (node (lf 101715631349897) (lf 954846689523875864) (lf 101715631349897) (lf 101715631349897)) (node (lf 55531042054213) (lf 1116992771199598646) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 1130534357749841932) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 720657313635139596) (lf 3522881) (lf 3522881))) (node (node (lf 55528894308389) (lf 1008906378532012072) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829174317131) (lf 119853881704506) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355938164705535475754) (lf 1130496975964553252) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3252619) (lf 792714904183635988) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187370117) (lf 1116992772475125814) (lf 1071946878650482724) (lf 110511187370117)) (node (lf 4228243499) (lf 94565114052652) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1117012562409111628) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 138001460691006) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220755) (lf 1035951066443415563) (lf 936856481612562500) (lf 1220755)) (node (lf 34638576050203) (lf 1026930672914726964) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 1130500272620437512) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 87970057879560) (lf 3424537) (lf 3424537))) (node (node (lf 156136825372692) (lf 8486403077401597247512) (lf 156136825372692) (lf 156136825372692)) (node (lf 1026937276495052932) (lf 8043735279319965663286) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099004218327990436) (lf 1103512760522489876) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 7010456379322219577356) (lf 3178833) (lf 3178833))) (node (node (lf 88859811120685952419553286) (lf 5100797992) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132727140427) (lf 1026930672914726976) (lf 51132727140427) (lf 51132727140427)) (node (lf 13503516619794991923246) (lf 134701181108260) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539325) (lf 909808495569223700) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328754728) (lf 7231979445490303877146) (lf 77978150488493595035746308)) (node (lf 58826892337187) (lf 7114162216) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731147) (lf 1026943867054456896) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1103478677137915946) (lf 811091) (lf 811091))) (node (node (lf 774698310208405636) (lf 109960491499584) (lf 7674701312056231444522) (lf 774698310208405636)) (node (lf 91880723694654925561987088) (lf 981879283881033772) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1827015) (lf 9150611997831264501844) (lf 1827015) (lf 1827015)) (node (lf 2007261) (lf 134703462809670) (lf 2007261) (lf 2007261))) (node (node (lf 954846693886673028) (lf 954846689523728408) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819218590) (lf 1026943867054456884) (lf 12819218590) (lf 12819218590)) (node (lf 14967070927) (lf 87970326421516) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 7305703361494888349704) (lf 3391789) (lf 3391789))) (node (node (lf 88521290481808) (lf 94561490010152) (lf 88521290481808) (lf 88521290481808)) (node (lf 48933703852103) (lf 123151745286202) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941351) (lf 137999716450340) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277151) (lf 909828289194442764) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 94567328989228) (lf 12349341784) (lf 4630585349)) (node (lf 59926672416805) (lf 1035953265466703912) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 8043735289215570313288) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859795) (lf 1130507971886301232) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 1035937872303685643) (lf 104465953390654) (lf 1433739)) (node (lf 1387172460461703188) (lf 954863182198259764) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691900403601361141784) (lf 9150621011627589025888) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2105569) (lf 1130534362313244752) (lf 2105569) (lf 2105569))) (node (node (lf 153937533673492) (lf 1008889885857579032) (lf 153937533673492) (lf 153937533673492)) (node (lf 13624713411) (lf 1026920777309962294) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 1130512367516958732) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359035) (lf 7453376393276635529224) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 116553870114856) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 126450682921018) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738601) (lf 134704134357072) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342697) (lf 747685509006147604) (lf 3342697) (lf 3342697)))) (node (node (node (lf 73735) (lf 136348770959412) (lf 747687705076613156) (lf 73735)) (node (lf 6936768500368374268044) (lf 819749695282135084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 1035937872572366920) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 138002266783818) (lf 974951) (lf 974951))) (node (node (lf 14026940557) (lf 1035944471856726100) (lf 114361558171728) (lf 14026940557)) (node (lf 12819292339) (lf 136347495383092) (lf 12819292339) (lf 12819292339)) (node (lf 122610245001371) (lf 1103458883646619656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 828743704423596040) (lf 3326217) (lf 3326217))) (node (node (lf 6107160603) (lf 1035911484024504344) (lf 6107160603) (lf 6107160603)) (node (lf 97926681115941660810297348) (lf 8265042165009354391606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971941) (lf 137999447916564) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162439) (lf 6493920523659648335884) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565667) (lf 1116992771199516712) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 123152416636986) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742821) (lf 1103486373316771876) (lf 7315742821) (lf 7315742821)) (node (lf 3449251) (lf 101165002588180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109960827576452) (lf 5100748807) (lf 792724800862027814) (lf 109960827576452)) (node (lf 7449600047) (lf 8412616112101741101100) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076821) (lf 1035953265466703948) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905708437688) (lf 1103490773510832196) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269907) (lf 1117015862219309152) (lf 936857580050448454) (lf 1269907)) (node (lf 1414164371814563866) (lf 116553870311476) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 761933) (lf 1103489669972656136) (lf 761933) (lf 761933)) (node (lf 3375389) (lf 828752500516749320) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 981868287690899480) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 954863183674900534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273482279) (lf 1130494776270176282) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342675) (lf 855771899526365196) (lf 3342675) (lf 3342675))) (node (node (lf 100067236438178) (lf 125351036977192) (lf 100067236438178) (lf 100067236438178)) (node (lf 59928551710733) (lf 119852807848000) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960177) (lf 1130496976098770982) (lf 16040960177) (lf 16040960177)) (node (lf 3441023) (lf 747685509408800794) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 126450682626059) (lf 84669375381530) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 1026937269984591912) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 1035953265466703936) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 1103489672254357546) (lf 2023669) (lf 2023669))) (node (node (lf 94567463469188) (lf 116553870213131) (lf 909820589123387434) (lf 94567463469188)) (node (lf 11879686289) (lf 1008900881645305900) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 8486511200076538052698) (lf 53332287332425) (lf 53332287332425)) (node (lf 1810621) (lf 1103496271471706186) (lf 1810621) (lf 1810621))) (node (node (lf 116558434312324) (lf 1116976278524985368) (lf 116558434312324) (lf 116558434312324)) (node (lf 21475369022) (lf 1035953265466703924) (lf 21475369022) (lf 21475369022)) (node (lf 53332690018385) (lf 1130493675819008012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 891813890416492552) (lf 3178801) (lf 3178801))) (node (node (lf 1008894837821472912) (lf 94563100622888) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933166964745) (lf 136347495432250) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846502) (lf 134701986873392) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440993) (lf 7453340366678639755276) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 4295393291) (lf 909831589071503422) (lf 2483200005)) (node (lf 11068532859376786292748) (lf 1117019159478976552) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396576851988690042896) (lf 954873079279550536) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 134701986283568) (lf 2007157) (lf 2007157))) (node (node (lf 1695919) (lf 119856096297036) (lf 909834889216999492) (lf 1695919)) (node (lf 34638307680295) (lf 1035927976698888244) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 1117018059967381604) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 138004682096728) (lf 3252619) (lf 3252619))) (node (node (lf 10268876937) (lf 1116976278525083672) (lf 10268876937) (lf 10268876937)) (node (lf 14161600707) (lf 900819985864589366) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214430625952) (lf 1130517865075179532) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3506491) (lf 891787499989942280) (lf 3506491) (lf 3506491))) (node (node (lf 15235113123) (lf 126450682724392) (lf 15235113123) (lf 15235113123)) (node (lf 114362699792580) (lf 1008922871206674490) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282196222757367775272) (lf 138003608764510) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539307) (lf 891800697082265620) (lf 3539307) (lf 3539307)))) (node (node (node (lf 22541666230281) (lf 100064886784054) (lf 828759099465662500) (lf 22541666230281)) (node (lf 8707709974640019669132) (lf 94563100737580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1745107) (lf 1008922871206674508) (lf 1745107) (lf 1745107)) (node (lf 2040055) (lf 138003608961118) (lf 2040055) (lf 2040055))) (node (node (lf 11879587985) (lf 1008926172627337306) (lf 122058139566174) (lf 11879587985)) (node (lf 136901614297241) (lf 119852807749684) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224362949183415074970) (lf 134700912934920) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 6051225685288554807304) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 954846689523925016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377215173) (lf 9150485880549023481910) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 1103486372243030036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293511) (lf 7305577262904345001996) (lf 3293511) (lf 3293511))) (node (node (lf 1026915284114751620) (lf 116553870164008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 1117018059967332410) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693613) (lf 1130512369127571492) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106507) (lf 123154631229498) (lf 909828290939273254) (lf 106507)) (node (lf 16040468655) (lf 981879282807177260) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632852) (lf 1117019159478976588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958557) (lf 134703328460868) (lf 958557) (lf 958557))) (node (node (lf 14161240211) (lf 125353654567012) (lf 936859780147445834) (lf 14161240211)) (node (lf 35738356244535) (lf 7114162228) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1130514566271811592) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8781388844198808289288) (lf 3522845) (lf 3522845))) (node (node (lf 10805829787) (lf 8412670144302153367576) (lf 10805829787) (lf 10805829787)) (node (lf 13490512067) (lf 9150566945342316298294) (lf 13490512067) (lf 13490512067)) (node (lf 57731273252903) (lf 138001058578458) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 999887087602483212) (lf 3473749) (lf 3473749))) (node (node (lf 1035927981531652258) (lf 109956263641128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551661581) (lf 136347495530560) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248690353) (lf 138001058676774) (lf 17248690353) (lf 17248690353)) (node (lf 9328656391) (lf 891800697484918810) (lf 9328656391) (lf 9328656391)))))) (node (node (node (node (node (lf 286725) (lf 1035911486507892760) (lf 828753601236353050) (lf 286725)) (node (lf 57727649128487) (lf 1035937872303685672) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 116555346772032) (lf 1695823) (lf 1695823)) (node (lf 140753461969072) (lf 1130517866820010022) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1269899) (lf 7114014727) (lf 1071957877524906022) (lf 1269899)) (node (lf 16040452263) (lf 1116987273641558060) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364932) (lf 981901274113589332) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056413) (lf 1103512763743715396) (lf 2056413) (lf 2056413))) (node (node (lf 46732801155093) (lf 1117019160754192486) (lf 122052770775128) (lf 46732801155093)) (node (lf 4228341815) (lf 1035944469373550644) (lf 4228341815) (lf 4228341815)) (node (lf 6510338079) (lf 1130525561388253192) (lf 6510338079) (lf 6510338079)) (node (lf 3309863) (lf 7305658325498614562824) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 8412724187497681911832) (lf 12819095707) (lf 12819095707)) (node (lf 15503843527) (lf 1026920777712959542) (lf 15503843527) (lf 15503843527)) (node (lf 65427854647335) (lf 1130514567479771162) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277145) (lf 738667310608580620) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597587) (lf 819749699509993516) (lf 101166882226224) (lf 1597587)) (node (lf 95668988559498) (lf 1035947767908483112) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972619) (lf 954873077803089992) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 1130517867088445482) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 125353654517824) (lf 855780693203468336) (lf 647215)) (node (lf 3557187619) (lf 1035922479409578028) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 9150612001129799385178) (lf 66526426865689) (lf 66526426865689)) (node (lf 7449862207) (lf 134703731245130) (lf 7449862207) (lf 7449862207))) (node (node (lf 1499289) (lf 9150359763266782461976) (lf 1499289) (lf 1499289)) (node (lf 5033730115) (lf 136347495776308) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 1130500272888872972) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 7305766411889671651336) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 1035922479140667432) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 1026930672914726970) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 134702926397502) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 936825695286984716) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 123154631229492) (lf 108862389289030) (lf 13221568645)) (node (lf 103915460059301) (lf 94563100688428) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206735) (lf 9150566955237920948296) (lf 15101206735) (lf 15101206735)) (node (lf 2040053) (lf 104465953628222) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 9329000524) (lf 936857586492899398) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 5100748852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 138000521404464) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 5460866824533992112136) (lf 3514795) (lf 3514795))) (node (node (lf 88520954912905) (lf 819738702179123224) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 1026920777310011446) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 134699570495500) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 999873891047030792) (lf 3408193) (lf 3408193))) (node (node (lf 29140078370853) (lf 900819985864507432) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362699776136) (lf 1008926169741606970) (lf 114362699776136) (lf 114362699776136)) (node (lf 61030076604459) (lf 1103473179177041956) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 1071944682177413140) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760605864921497911300) (lf 100064886882358) (lf 882795693897973796) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 954857684640202796) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 1008926169741606988) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 1130512370872401982) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 119856096428122) (lf 7674737355146901635140) (lf 5570207763)) (node (lf 136351858475160) (lf 109956263641140) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869901) (lf 1130494775062216712) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 882793497022201864) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 7822320290746845429784) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 954873085387358340) (lf 1035927976699068470) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307497435301) (lf 1103503964429336596) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391821) (lf 666609717644263436) (lf 3391821) (lf 3391821))) (node (node (lf 88858040197222780681601030) (lf 7114014760) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119860392116362) (lf 954873077803057216) (lf 119860392116362) (lf 119860392116362)) (node (lf 1957999) (lf 134701180977188) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 891794097059708948) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 9328558120) (lf 936849887898239002) (lf 286739)) (node (lf 57727112224777) (lf 123151745384488) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 1035947767908483136) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 137999850209318) (lf 974947) (lf 974947))) (node (node (lf 5167521805) (lf 136347495383051) (lf 882806693443436586) (lf 5167521805)) (node (lf 35737416605737) (lf 9150539918246993887276) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653250196) (lf 9150593983432754987092) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105565) (lf 134703462678598) (lf 2105565) (lf 2105565))) (node (node (lf 117108257235091) (lf 83566776352792) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015575691422) (lf 1026940568519524404) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321435) (lf 1103463281961631756) (lf 15101321435) (lf 15101321435)) (node (lf 3244331) (lf 7305676339897124077576) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 9150611964845915668504) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 5100798010) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526567) (lf 137999044902938) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 855785093665898508) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 981879286095626284) (lf 108864000491590) (lf 872488965)) (node (lf 59926672416811) (lf 1035951066443415592) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040845519) (lf 1035937872303718472) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1130534359763107882) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 109960491532360) (lf 891817192172601406) (lf 1433745)) (node (lf 12282388627) (lf 100059853537332) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 8486529217773582450784) (lf 66526426767385) (lf 66526426767385)) (node (lf 210014103650366) (lf 134704133767248) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 100066162573458) (lf 83567984410648) (lf 100066162573458) (lf 100066162573458)) (node (lf 5570650179) (lf 954863182198292534) (lf 5570650179) (lf 5570650179)) (node (lf 123709890896033) (lf 1130507969470382092) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359031) (lf 7674728314962298044424) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 4295393320) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 119852807847994) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500754985) (lf 138001998151750) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457383) (lf 7010456383720266088468) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 9329000500) (lf 130852622024792) (lf 11074183301)) (node (lf 97318390243469) (lf 94565113954348) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 8486529204579442917448) (lf 15101206673) (lf 15101206673)) (node (lf 991351) (lf 134703463465030) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 1008922874092453972) (lf 111063023157322) (lf 9731940489)) (node (lf 12416639143) (lf 125351036928052) (lf 12416639143) (lf 12416639143)) (node (lf 12765561280206010400794) (lf 138002668888144) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227913) (lf 630578721601978376) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635262088) (lf 981868287690752024) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 55531042086981) (lf 900819986133090358) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1103466581033435156) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 6051198665889813790732) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 1026920777309929512) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 1117012562409111610) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355929156955920744490) (lf 1103478676735262756) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375481) (lf 855785094202769428) (lf 3375481) (lf 3375481)))) (node (node (node (lf 110511187435657) (lf 4295442443) (lf 828755801064947750) (lf 110511187435657)) (node (lf 7449468971) (lf 1116987273641459756) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1026943867054456908) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 1130525565012131902) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10403094675) (lf 123152416636939) (lf 107759119564868) (lf 10403094675)) (node (lf 32439015923739) (lf 1035937872303685684) (lf 32439015923739) (lf 32439015923739)) (node (lf 794717) (lf 134702523547656) (lf 794717) (lf 794717)) (node (lf 3490073) (lf 6125057697579801018376) (lf 3490073) (lf 3490073))) (node (node (lf 156136825372684) (lf 900803495471939608) (lf 156136825372684) (lf 156136825372684)) (node (lf 1026937276696404100) (lf 8265096208204882935862) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9003074083391570215076) (lf 1130534358286712852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 747685508469276684) (lf 3211601) (lf 3211601))) (node (node (lf 88859811120685952352403462) (lf 116553870213160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162635) (lf 109958276907072) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911055) (lf 137999715991588) (lf 16040911055) (lf 16040911055)) (node (lf 3359103) (lf 936830092259754004) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 116557561364520) (lf 7453340374375221149722) (lf 1138821)) (node (lf 58827831877675) (lf 136347495530536) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1035951066443415616) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 1130500274902138922) (lf 811059) (lf 811059))) (node (node (lf 79174300680324) (lf 5100797963) (lf 855777393594843178) (lf 79174300680324)) (node (lf 11215841098488869093392) (lf 9150566939844758159404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2023647) (lf 9150621005030519259220) (lf 2023647) (lf 2023647)) (node (lf 2007229) (lf 138001997692998) (lf 2007229) (lf 2007229))) (node (node (lf 116558434312338) (lf 1008889885857480728) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015575691422) (lf 1035951066443415604) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967070879) (lf 134700912967692) (lf 14967070879) (lf 14967070879)) (node (lf 3440941) (lf 792708308187611144) (lf 3440941) (lf 3440941))) (node (node (lf 1008894837821472912) (lf 819749693805658152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874311) (lf 125351036977210) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 137999850668070) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293535) (lf 936849886958714892) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 122058140024926) (lf 1409392645)) (node (lf 59926672416781) (lf 125351439925288) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395977) (lf 8265096218100487585864) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 1130512369932877872) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 109960491778120) (lf 104465953521726) (lf 1695883)) (node (lf 11363716796102272647188) (lf 981884780365135924) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900407449987383320) (lf 1117015860944126048) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3187075) (lf 138003608223832) (lf 3187075) (lf 3187075))) (node (node (lf 153937533673480) (lf 1026904284635496472) (lf 153937533673480) (lf 153937533673480)) (node (lf 14161584323) (lf 1035927976698921014) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564941984) (lf 1103492968776024076) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391803) (lf 7674737322161552801800) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 119852807651368) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 7114162234) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731139051561) (lf 138002669240400) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391851) (lf 765699907515662356) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 100059450884103) (lf 8781397866791225835556) (lf 319495)) (node (lf 8707709976289488486564) (lf 8264961094718503436332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 9150620998433449492552) (lf 6107586627) (lf 6107586627)) (node (lf 974903) (lf 134704134553680) (lf 974903) (lf 974903))) (node (node (lf 10805715081) (lf 116555346771979) (lf 122058139484248) (lf 10805715081)) (node (lf 12282388647) (lf 109955995140148) (lf 12282388647) (lf 12282388647)) (node (lf 9224371956933029675210) (lf 1130480481410842632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 666607517547266056) (lf 3178765) (lf 3178765))) (node (node (lf 6107127827) (lf 83569997725720) (lf 6107127827) (lf 6107127827)) (node (lf 117111478853827) (lf 8412616117599299239990) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 1103472078591655956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 828743704692031500) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565637) (lf 4295442472) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 1117015860944044090) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742797) (lf 1130507971080994852) (lf 7315742797) (lf 7315742797)) (node (lf 3473785) (lf 101165002719252) (lf 3473785) (lf 3473785)))) (node (node (node (lf 109961364447364) (lf 9328754746) (lf 855785095410728998) (lf 109961364447364)) (node (lf 11879702699) (lf 8486403088396713525292) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 125351439925324) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200461496) (lf 1130512371275055172) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1466515) (lf 1035953265466703883) (lf 936857581124190278) (lf 1466515)) (node (lf 1414162721943142426) (lf 119852807847988) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305051) (lf 1130511267736879112) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 7010501413119470108680) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 1116976278525280280) (lf 4228112411) (lf 4228112411)) (node (lf 12027736542807803314182) (lf 9150539923744552026166) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616135) (lf 1130496975293464602) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 891800696545394700) (lf 3375445) (lf 3375445))) (node (node (lf 126455515504802) (lf 126450682822696) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388872717) (lf 123151745384512) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936113) (lf 1103478676869480486) (lf 17248936113) (lf 17248936113)) (node (lf 3506559) (lf 765699907918315546) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204363) (lf 126453166161960) (lf 101166076919844) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 1035944469373550632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 125351439925312) (lf 14027448519) (lf 14027448519)) (node (lf 2056437) (lf 1130511270018580522) (lf 2056437) (lf 2056437))) (node (node (lf 253969) (lf 116557561364544) (lf 909820590197129258) (lf 253969)) (node (lf 97318457409680) (lf 9150593961442522431532) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769429) (lf 1008926170412744794) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445858999802391134396) (lf 1130517869235929162) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12282175635) (lf 774702702281457688) (lf 12282175635) (lf 12282175635)) (node (lf 175926223028272) (lf 125351439925300) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 1130494775330652172) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 936849886690279432) (lf 3211569) (lf 3211569))) (node (node (lf 123156108083344) (lf 954857684640038952) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729259986953) (lf 109956263641146) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071983720075411622) (lf 138000521756720) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490145) (lf 855760900920426508) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 9328656436) (lf 104464342777918) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 136347495776296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502292496) (lf 9150539933640156676168) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 991349) (lf 138000521166896) (lf 991349) (lf 991349))) (node (node (lf 927837191354318986) (lf 125353654517836) (lf 936856486981271620) (lf 927837191354318986)) (node (lf 65425170161703) (lf 100062672109620) (lf 65425170161703) (lf 65425170161703)) (node (lf 51133398212635) (lf 1117019159479009382) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 138003608305758) (lf 3318163) (lf 3318163))) (node (node (lf 12416393365) (lf 7379517368183718068248) (lf 12416393365) (lf 12416393365)) (node (lf 15235342531) (lf 100060658925622) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 134699570364428) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 909801898499457032) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 7113965608) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 1026937269984591930) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196222757233557544) (lf 16442982504) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3211631) (lf 909815095591780372) (lf 3211631) (lf 3211631)))) (node (node (node (lf 40134926016521) (lf 900819985864507399) (lf 7453277329477995986980) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 981879282807029804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 1026937269984591948) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 16443179112) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027071633) (lf 1026940571136852058) (lf 130854232637544) (lf 14027071633)) (node (lf 12416630936) (lf 123151745286196) (lf 12416630936) (lf 12416630936)) (node (lf 9224371956382669815962) (lf 137999447818248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 7010456377123196321800) (lf 3162383) (lf 3162383))) (node (node (lf 86871821664394) (lf 981868287690801176) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111478853765) (lf 954863182198439990) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678058756990325784612) (lf 1130507970007253012) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342663) (lf 7453151215494289850380) (lf 3342663) (lf 3342663))) (node (node (lf 125355399856260) (lf 119852807700520) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 126450951569466) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 1103492970386636836) (lf 7315497005) (lf 7315497005)) (node (lf 3219847) (lf 7674728321559367811092) (lf 3219847) (lf 3219847)))) (node (node (node (lf 221195) (lf 125351036928011) (lf 936849888703545382) (lf 221195)) (node (lf 11745452199) (lf 1008900880974053420) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 136347495776332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 1103503967650562116) (lf 893021) (lf 893021))) (node (node (lf 1220629) (lf 1117018059967332363) (lf 111057654448202) (lf 1220629)) (node (lf 4362592315) (lf 136347495530548) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034767) (lf 1103496267042521096) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 6272640657369000624136) (lf 3227941) (lf 3227941))) (node (node (lf 1319071) (lf 8486457120597125791768) (lf 1319071) (lf 1319071)) (node (lf 13893181639) (lf 8412724203990356328502) (lf 13893181639) (lf 13893181639)) (node (lf 61029808365607) (lf 1130507970409906202) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490133) (lf 87970326315020) (lf 3490133) (lf 3490133))) (node (node (lf 26940786663461) (lf 954873077803057192) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947140) (lf 981901273039798336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140753462198480) (lf 1130507971215212582) (lf 140753462198480) (lf 140753462198480)) (node (lf 83572212269080) (lf 909815095994433562) (lf 83572212269080) (lf 83572212269080)))))))
set_option maxRecDepth 524288 in
private def p35961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a968e2830105314a8e15282b2a54339a420a8e72a53f021c1128223004a02e48d1529d875600d4033529b830a472294cc2ab060e0bca8dec0d123791fbe3f887ef23394a5e6bb85c71b0d4a5606b814100e144b68968cdaa527056c2858d8ca52319e43418685224a1822947c423017d4a362178518a4d7105c209926aa517062c1668318a513033c9085287835a0762933c64524cd4a16341868500e2036c3045259a4b20a240c58314a50710743025267854a499a920c5a522c64902940c0a923be1c3292dc7dd0e154966146925a9b9b373492c8d22a4ff1a143419196a4fb033c03851f98cf238948b18e208d7b015c13480a90dc61af438291f8a3f702241408227034247ea93dc057238a07b42c28e20a4f31f34382527783fe08146714dcd846608b46e6527581ae06526aacd191aaa05a46b85273828a01c2367c7cd0d9d49c633c8cfd22c633ea937c5c71c0949b633c8415083249ae70291631c0549a606680a8a4cf0acc36382f2a4cb1fc439a52638af2161474b526181760c6292fc67924bb022c1f2525b8d0a1a0c30052598456347292bce050b0a3a2a36cc7df0db147068e08296a4ab0aec8e252538cf235d46c3858522c6361288cc61b0d0244643e352518d921ab2927ce8d092a3ac2926cd35092a3512925c0d523ad4916041924500ae1254715817901521b8c35e83110e0a0aec0f652458182033406480c51b36389c67492451a45492638192478fbe1c32922c14100820ee40395215a42a1c12921c057245d49067028cfd245e03248ac523f8dbe1f7436b522b809a0262908c08524151ba620e922a8d87105420c8e8a8d7f1d7c05486c30dd11ade38087070d6e1afc365875d242148f637180a8a47702a436f86e30d6e1af4365875924234844033523981520dd437192378f9a1d6291ac05700b2380a919c1a1044d48c68e58e5ca45f069c0f4522d8b0a48a2915c0850cf20f92914c32b06f5489e0128226a44b19e420a8419244738e48b18e36a443458c7495219a3fe486290fcd8522c6361a90ec2d90631486e045841d017d48668fb92178302369290ac7cd0dc5484e8928604a42300241ba520f80fe02046bb520d819a032468051bd810a46f2905c0410129482603191bf815246fc365520787ca36ca379c7c10de548162628dbca407085c2f489e4a4030ed41b451ff85960c428fec281062947ee132805701521b8c35e83110e0a0aec0f351f9a38a0aec18851f7850a0c528e8d1d10e0147d63ee8700a3e71f7c37851f18d121a1412d825f01120a048f651ef84be47b60d78226a3d71f743aa51e9881601640bc91e781521b8c8f2c6bd23c71d641b951e181521bc48efc7df0dc147760c091db84f60c528ecc1810629475e0258094a3ab03b409751d3829601c28e8c7dd0d95451e0459146a39f1afc38351cd8fca1eda0f1c70701521afc37341db83b6006c0f151cb859a0c428e4c679238f021c0b151c5834e079a8e1c295238302a438e91bf8fba1b7a8dec049012946ee33c8417082646e674d91631d590c4e1898310a36f46cc6f951b5815a02bc18c51b3835a07d28d8c1ad03ed46be05680af062946b600e91ab805207628d4c047224d469e32a91a58d561b263f786c90fc31f8434051a38cf246160438166a21f193c8874313859a398a188c31301720c42363d1850e6906de0db81b90c7519b623e877f0cda1b1c3ec51a189de147a8cfc15902d9467632786aca2f345e439a519b8fa21c963f28724a333037c0cd519788661812393c6810a421c9c3f151958cca464e32386b10ce146460d9802aa31f195c356518d8d921d1418e518b863a0b0c8c4c7450e5f1fc439747278fca1e6a362c727063a1b143a451878fde46163f88722a3070ad48a5c68122961c9a8c0c63f0cd91f2e3e5861aa2ff1be43bdc7d50ef51bbe36386eea2fb013c0ee517b8f1e1e8439e47898fe21e228bcc7f10f9d45de06e829ea2eb191c33851738d8a1ccc16151718df245be3ea8726a2db19242b48699090d45ae32b8301058145a600c802706cd459e06c8070a2cb03c408951638116109419d83e8a2c304ec8afc0ed022545768ae8f41072e3ce233bc6b30ced457679e8f4307363cda8adc113004a077a000c007000209940f49159852e1c043ee871ca2af02b40588518a2ab197433a5153816202ec0cb4f3d875a0e5479e5151816e00aa8a7c6410ac6453634087a722971f543f341b3836206cc31d51498116341c8a3c42707d1451632e8670a287035c0bf91418282065289fc5ff0c1209f489ec42f017d10fe204843ea2771404290513981ae05fc0a08196a26f035c0a68070833f12e4892912c8333067c0568198a26b191c33b51338172066a898c0d900e944be21d87550fba1db2298c5310a5e1a7a295c52b0a4e1a7a896ccfd098a341a1f0c08b066a0f82895c41f076a44a61998388a24f036c1dd8074a24b060c2969123884214621f0c41d07c14486340831b0fc61f943a3511f8ca612b4336511d89ce0f4c2eb911b89921a043c491198fe21f8288bc63f0cd6157488ac7d10f4b1f943d247198d021c643e287e8a227139c1e984cea223138c26544438886112c05f510f8cd61aac886c7cf22171fc43f7416181fa0582231c63f0ca619b2230c46108c600aa884c2ab05fa0bc20fec1b504fe07f2334c63f0cd1) (ReplayFast.packedGroup 6 0x2a437087df0de21c343b192f91c6e458c71c83d7263a39142e38bcd043e08741ed86a3097e131c98bc1ab0352177c88c43d784da0bb4008801302ba0f5c10f52f9a5364cd4975920f061a385c136817500aa02a437187cd0eb202ec05986791c860e7c98b837506460cac97c5317817602e42b9857726450c360bf830ca62708441cf923aa40f497c74551bb87ca3a2a186d1bb04ce02ec05c830d266a17cc2cb857325364bac9078175016619e46e08daf04220e7c91d8411240d48ee02a923aa3770c3499a80bb017217cc2cb857325364bac907817500aa4cf49898d9b1b8236bc6de826323754c4e99e830d266a02ec05c85f30b2e15cc94d92eb241e05d402a8181267e39c47338e6f23770e7c20b91b78d7e0de2186d33524324d649ad933525d6486499f929b241e05d402a91b70e8202a418686e31ae2366c3e682ed17361d642e393128e8310549b0430d83064cd490c92eb267e4d6c8db929b241e05d402a80a90dbe1b943ee87c10e3a1d0435393331c560bb418682bb262e4d8c6f551b7a5364cd4975920f02ea01546e28e2f25f6060c76091bb01521b7c37287dd0f821c743a0830d236e4d8e105822b05294d6e9ad817f1b894d6e02a929b266a4864975933f26b2483c0ba935b26c6171c9b080a90dc61f343ac9312a5830c8c19a92c106e54c4e9b080bb0166015433c86a70bd24c4c0c18db322c60fa46d78323066a0dd41c98daca62702ec05980550cf23a948b183e91d260c8c19a9312a6c319e49a1841b26c14d8e6cd81830d4e38aa9add20f1aa24d6c9aec17f1b354d6e0ba80ad016619e417686a30d4e4d6c9ae870d0fbe1b84054934326c310640c19220a6bf458c752535d843a0a3c4f3535b8cf22f3420a84bf098e02a437087df0e1a087c10e81ab035208a4116822f2232026c661535982fe36a29abc22f22311b0e3618e9b08223ab29a6c6df01514cfe99082671c354cd60bf8d9702fe06346de817f25364cd46b8533ba41e35dc0d381e2a43f19e42098417243d4cd699a934d017602e499d85f30ae605fc0ba80550cf201fc99f935503c6104c20b930aa6ab03240658d9f0bf236da99fc0b9016606840d3933ea66b05fc99a5353873211029a8c6790826105c734934fa2c6399a9a6c17f03164d341388da8a69b05fc6cb533b83164cec9a3d34704e609d46ff53479c2609c4739533b82fe37149a3818b031a4a6c33c934d1c1639bc6c6933b1c560bb49a78415083248869108ea4a69f4cec71581a72536363403f8175017602cc02a867901521b8437187df0f9a1c343ac821f0b8e3a948b183e91d260c8c19a858526274c4c740533ba536363403f8175017602e405980550cf2089c01481a1035e0fa46f58ea5040200cc20a81e3015215cc2c286df1d261f74365933aa69b05fc0c586a71b514d2e3538e1a857f0afc15e9118a68b19e49a28da8a693171c5e6534782fe062c0c6929b017219e406480c3019635c46d48dbd1b8a367c68c8db725e61ba46cd93459b660bb42e384c51799078e0f181e8a68719e420a841926154d062e38e1aa67f089c6cd533d8306063c6d4533b87120e2c03347c98fca1f2430d533985fe270a99bc1a705da08a410c533584123702999cd8d030635c2986c30126194cc633c8b43060e2e4a997c205265b0824721532b80aa080401980628e431b3c3905329875e39b2993c5730be54c9671792e71be54c8e2f98e44a5974b2c6bc532184da098c71a531f817602e420884151d263b0498ec5970be54c6e2e38ea4a4d719e4935531984ea38ba98ac6830d0a4c543005317817246ca8dbc2bb017246da98ac5971b5d4c4e1c98374a62315cc0fb530f883646ea90ad21503d94c3633c82ff16614c2e6d991631b5d4c269738e2ca60f366c9738d94a60b0824738530384520a7a8efc0150152477c35c53018dce08643cc8710a5ff374470b91ed811247b297ec27d0be54bee97d8d90a5cf06bc97352fb85da38ba97cc3e91c714bde0d7825aa5eb1d0c3af52f3810a0914111523fa47e02a2124c04b049206bc0ec52f18dc202a2977c27d0bfd4bb670b82ed1c694bae04492c4a5d34b0c19052e78112090c11252e582920ba2971c1691a5d4b8636786daa5bf0bb410c4ca399460f4c63a52b58c7e4ad296dc5ef0c5e189c341868525b5058e043867904f20a7c0568162a5bb0a3c19052db8b36107c2ff52d985fe0c6a96bc6890d0a097c12e8277044d4b563f987378fca1cda969d29b1aa14b463b992cf8e861b72966c02f0066344c965cd73254f034c127829e9aa34a9c6a8861f0c4e1a0c3388d7d05d205246b852a7a54e35f40a18d70a3af0214069824f23ad4b268ee8d78a54f4a9c6be52c38fa61d22953d2c3254e2b4c57182ff059a35fa963c2ff24cd4b0e07f86870c3e18c424492c2a58b06d413f8226a587040c0868980a5830e4c6c152bf84f207d295ec66b25771a043e887e50fc54ade31392ab8c62126a953d2b7254e4aaa336c63f08aa129c272866ca57309e48d952b786224aba95ac64f0cd51e2e3f2878aa5671f9439b9298a563194c33582c1040e0c6a8c6c28d0bce180239ad18d0e691f4e3ea87d2a55f4a6c6bf52ad889214f23bcc7e50ef14aa632282a505694a9e95492a6a5572e6c954c30705fe2d2a953c30116711c7e10f870f0e1a1f343ef87050e3e)) (q (ReplayFast.packedGroup 6 0x1fc186805501124b1411182271c1608a40d780bf1bd60a741008e4104ca05548e04575897a3a9475885751cde47a618683149d0b3a9420480cb00fe01543ac87cd0dc602a41318e4123ba36f20abc157002915d625e842d1d260e6405880b70812032c0ac807f00aa05dc2618e2b04da02a436f86e10fba1f7c3b6870d087a0f4c1f583f1043a3a046a282292455130e02a92c5044e382c0d7827126c237aa25ec07f02f24a2c130827d050e0a2425e936b1c6a37fc9888e70897b47a494580bd016a12f426184c502f2056403f867907ca15d2385c39f07263a122bdc0c90186349a2bac283050e09f41308055199a389471c8e050192069c10285f11d524c44745912b1cf200d41d580670d961f74380870b245e079c10c857b0aea0af49ab53118192105c2be9312a3d34a2c1448261017a02d4262867926224dac7348e6b07d20c8c8f45311a5160a1c13e8261017a02d425e84c3098a05e40ac807f0cf24c441f2937a9b5b36b4054538f8fba1db421e537b80aa333474f8e391c0a032c20681a7040a02a40f186df0dc21b8c3ee87df0f9a1c743868705052e087c0f385d90a8a0afa988d28b050613140bc937aa51719e4945925d26221314186938d862a39a29c5c6830d0a1822945d311098a10a49455389a3ba38e29c0c30d084617e49be9381017e38e4344868527114c462628159061a1a243429311084617e49be925f1c4a38e49c080bf2713021469c825b045a20aa9c0c0df1b654df634486850112088c11380bf035e4e02988c1590cf24df41369373098a05e403f80551d3e032c20680a90dc61f343ac8705262217cc2b993831d164c747028ea9270f08249175383881a01541cc8378a62301fc2628e9f019605e402a840d01521b8c3e687590dc21f7c38686df0fba1db405b80b1085a3a2c1cc9311270608629c2c01106e54c4602a81a10026069c1ba93111c094e0e114809b1d3e103469c80910a0210ea9bec4c502f201fc9be937f26f74dec8fc537d9d3e38942068089258a089c9b781a1035e4df2945ce6905124a2c72a538181aa097a9bfc0890506089c014867908520fa29bec0551d163a7c7028de1085a032c2068271040217cc2b981e2a6f7105c262807f0cf24dcc9b7c0551c4a3a7c04492c50506032c9b7537984ce4cd29bbc4230c5e189c04492c505064dd62d085f2a6e7022c21483e4a3d301fc065839923d14dbe11383991c0a06bc1388de126c302a410080331b5b1b8c3678066861b4a6c18680c90186032c6d68d791a26362437485f926c14db698e8e370bf23a326d6c17f1b594d566a286e91d614d167158d231c4e13143748e24a66b385c2fc8e269b5b4cd490b830d018634640658db70dd24cd49758d9b1b5a37149a2818d1b7936b69aa830da66a4a6c05d80b90cf236b41868d8522c64c749b0430d82fe0c329b2ce1b1c561a9c717531f85da0572186c18d06194c6e1768da8a37747fc70c430da6da4cd46d6830d25d6485c6cd8dc51b5219e41768daf179a458c3a0c6a726350c366d6830d25364cd4975920f02ea02ec05c80550cf21d040c0818326d64c2c9b2931f01521b843ef86f10e1a1d8c8dd936922c64dbc98b93718d4e3a9298bc4e905da171c26284c707ae087410f83db19a21a8c98b536f9d8213148dc53699d361a9c74951bba66a02e405d8dad0e82060c0598679263a3a4c26291baa6334bac710931d26794c2e985826d04de399c98e8e72a6174bac70d8e21263a4c623a0d30b26da1d046e2533da3f21054717530ba616063c99a92eb26da4cf49add31926b54cf6985936d02b236b494d933525d6483c0ba80ad0166015433c80a90dc21f7c378870d0ec64da46d791631b8a4cf46d983d70b8e0f6c10e80910452026c68c530b9b7a36b433c84c526154c7e05d80b90cf24dbc9878e93263e4d7a9b7d31d0bf23a4c2068e8ca37319e48dc536d9b5a4cd405d80b9263a36ba9b5c6791cce39bc8b184c51cd14d968fc84c51c554d6e70d826f1ce54cce1f4935b066a39926d6c17f1b5a4cd490bd1ff1b4936b66d49335242e4a6c975920f266605d402a931901524d940bf8daca6cb4ccc90b9335253602ec05c80b30cf24d841f4935b066a360a6d6cdad25364cd4975920f266605d402a9217263202a437087df0e1a1bc49b482ed02ba003c9b25369a66a4d9e9758d9a9b5b06340ac933525d6485c98c82fb26660c3494d920f02ea02ec05680b9016619e46e28d9b1b7a4c0c9a28dad066a0fa29b2c21904520c349b1c0ad01720a7a981c05501521b8c3e687590dc21f7c3868393064a0dd42b981f703424c0c10c5361a66a4bac94d935da5a64a5c6c843df8b8e0f7a98cc26d26314d6e37187cd0eb20c8c014805507264c441ba5333a42e106420b8ec10306371290bc30d017602cc33c85f9242e104420583e51d3d485e18680bb017217e42f98573266a4a6c975920f02ea02cc02a8679242e4ccc7168eb304da0e6405486e30f9a1d641f2837506563aa2999d217017602e42f9857325364cd49758055073e0de490781750eb21f3437180a904da4d7290bd359266a47fc90b5323a3fe397297cc6cf0ee10c3618692f91c6a06046cf52f9a66a0c3405d80b925f24894722931d1c6e105c72081831b3d4be699a92eb061a385c136929b1af20bb4663920f02ea02ec05c80550cf2) (q (ReplayFast.packedGroup 6 0x44946cd4157845e19e49628157081e10549d9ce9f276344946d94157a58a09d40bb822f00fe015405486e30f9a1d640ab92eb1c4a4e949d7d2eb065601541b9932b873a38a22bfc39906e5055e962827502ee08bc99281570afe08bc0bb807f26564eae24a8e02a65709d402a80a9092a022437187cd0e0a1b7c3ee871d0d9609d418680551c6e08149d58229044a00940d081af03ce377415d932b275b04c409753ab84ea0a5a2bfc27500fe05dc02a80a90dc61f34382875906e215fc70292571c7208140f4801306f515fe03f805501521b8c3e6875906560f3c2bf8372a753022436f87dd0d96015411381af1b9200cc10580670aff0e7470443cf8656015405486e30f9a1d642bf4157811201fc02a80a9045e0c3413b92e70d7a088c11382290342055c68e83cf1d15347634386790d0610ac28c80bf01c2037429e43cf8dc21f7c35c86df0fba1b5c03f80551bba34d401983ce82af01fc02a80a90dc21f7c35c8d1d00664e9c702832b02ad4e9e02a85850402078a68ec6e10fbe1ae403f80551bc23474195802f02ad4c9613a807f02ee015405486e30f9a1d647128df5264a4e9624a8e20a64b015491652c5845e48c475692c5092a1b0a962ce2f01124b1417d934702ee01fc02a80a90dc61f343ac93252747125474d532586564c949bcc39d1d794c9602a8372a62f1b8c3e687050dbe1f743658e2f01124b1470982fb268e0c3402a932504ee08040d1932b044e079c0988025057604ba918c17700fe0c3402a8679085e146428d931725d60a1c98e8e21274648c471687550eb20e7c3ee87cd0eda1b8c220937901514c5e15e9327262e12549d1d36f1d16388420493771d194dbe1b88411081638949bb8e9ea64f099c1388df8a62f0af4217817700fe015405486e30f9a1d643829231092a388498b8283264d4d56341868505064df4304531780aa380c7108e3701120a0c1138205034207a2918c42f00aa3a14195837b06e615cc1ce85f3050638a2742c3711c4a4ddc9b742bd885e18bc313827d0be612542d0422f845e3a1415e93171d0248c47374e81a6aa01fc0bb82ed1d014d5606180cb26a93a0633c808b1d0249fc7589323883a0f92740c67922c63a047608e93083209bc02a80a90dc61f343ac93230dc21f7c386830d04f24e5475893a326ae15cc0fb81a10bd2087a9d1c08b0cf24d1619183e6a6473b04749841900aa382c2c28378a62f08bc7428ec10cf20af48b18e930832022c03f8e2b258a382c13985852646160c7378177262d4c8e7428e2b057a03249a282771c814c5e04592c51c163a0433c91631d264c5c91d82051c813a0633c91631d260e4c1cc8e8107c23ac298bc67922c63a4c045830d04ee130c9ca83991d610af61178e851d820c3431786271d4a0af406080c90186032c6de8e411a8a3ac48ee80851cde1af471585c705da4c5c13c80bf083e3a4c2cd8ebf0aee2f7a98bcec11c164c5c2bc8ebea62f18bc313859d17bd4bce7058ec10c5e189c74992938b4a37ae2c28bde8d7b09dc97942bd845e3a147608ea5082a0af473785831c56171c35e93231c151af61178e851d82160c715807f02a2334472082050d7a4a4c4f34cd1861a476a2c1c30d23f90af61178e851d82105403f805502ee09d405486e10fbe1bc43868763057a4bac98b8e2a857b08bc7428ec1082a01fc0bb805504ea02a437087df0e1a382c15e8e2b0b8e0bb40d3821e857b3a14705822f1d82105403f817700aa09d405484bf098e4e8c7208205057915fe2c2837a857b022413a80a90dc61f343828cd1238208a411281a1035e078c0f38deb0b0615fc15e823522314e8e04486e10fbe1ae436f87dd0dae3a1403f805504ee4bcc11182271a8a08a40d0802f079f4dec1e78156a743380c2bb8e0ea73f472c6fe539d862a399a9cdc30d27330c546ff539785760c629cac08b083a038405f52ab862a4d1a739c3131ce53a1631386791d0a458c95553938d061a14302538780aa384c74d8e451d12081401a839300cd4d16045830d0182032406180cb268a02fc20e8e3b25e634f29bdc02f01253a16262822f261e05e403f8ead26f64e1c71293931cd20a1413d93891d094e4e262822f24554e460a18194a70f08bc9bd84c51d5a0a049c3538981924e246d953878d4e39a29bdc22f098a0c349c6922b8d4e3ab2742ce051c72081435e471fa3ba36ca2bac6830d0a17fa117c67926e608ba25ec42924bd08be25e815900fe0154752822f0aea098413e828705120a0c7208e0b1cde38ac06481a7040a05dc7428e9324560f5438f522b80aa02a40f186df0ae61f7489586cb1d024a7475f4e858822078c2be8ebe8aeb08bc21184bd02b20c342fc8e411d7e08446de80df102202fa15fc0c908224c4a117c4bd1d4a12fc2638cd102b201fc02a8eb1019610242ba826104fa0a1c14482831c82382c7378e2b040a069c0bb80a90dc21b8c3ef87cd0e1a1c148e0821f238a08bc2e482be8aeb12f47528eb108120c342ba922b1c563a140bb83151cdd3a162f98573097a3a9420480cb00fe01549b08e6f1d0a4a2c749931d1c163afc13581a726d708240f1528b88120154195928aa6c317cc2b98409019601fc02a826d01521b8437187df0f9a1bc438687590e0a0f5c9ab8e93263a382c9c38ebea6af0154945c39906e948ae25e8eb10196) (ReplayFast.packedGroup 6 0x102c1b8843300fe01540bb875f268e10c405486e30f9a1d6405b83990816015433c934506e51d7e2148177017a02dc1cc840b00fe015438f80a904da09c47428df506561af411183731a3e08a43af83f1259e4dea38fc0550dc21b8c3ef87cd0de21d641b9822f82ee055c03f8011065605741768e8482af0c3411781570e3e0324065939d23b64d4a38fc71f045e4e6424a91cb1ca14f1e73991e9851247a29ccc71f045e055c93fc4951ccd446e2198679061a14643438683252609f48b18d1d0be614f4042838323ba34bc7388e6907e20ec4457471f845e055c93f871f24324e7238fd27f0e3e0dc488d8157045e01fc02a86790c5e189c9cc8e730b4a106470491bb0eb21f3437180a902b64d4c9c991251b2e161410289e4a73b19e49ce53758c5e189c1309374a78b0c8c19593c11d3d4e6693f83712236055c117867927320a249cece6b224a36a29ccc62f0c4e4dd2955c287273949fe38f8679045e0c3488d85190a36055c93f8399081601549ce828923fe0dcc191832b278239a238fc22f061a055c95582790e3e4f0c90ed21d1b511c7e88d925f02ae4e6438f8e68a733015488d822f0cf20c3428c851b0732102c9cc539d881617cc2b9939ca78719e489291dd1cd54aae0ab837122364a4c739841900fe0c3495580551c121d643e686e302aa02a2704c41906e20154704832306564f0492b832d06f14f0633c93bf81160fa2955c2612555382620c805506e60dec1ce85851c114e768ff8378a7330cac9c6c37323ff1d543ee876d0881446e18680bd02ae08bc215939d061a02f40ab822f0842446c18a8e6aa3cb0e6402a9398a237055c1178427271a446c73491ff1ca9446e0ac938d02ae08bc2178e73223609bc1cc842b080e02f403f80550656171c9df81f70342087c8f2870ea77f18bc313859aa73702a437187cd0eb20e649ccc32b06e54e360ab822f2236109c05e830d27364e34117842f0c4e10ac31785a502ae39cc05e830d0b8e2f7c2c29398a737055c117842f1ce6446c1378427080e02f403f830d00aa056c05486e30f9a1d64382939b034e161494581ef272e39a288dc22f085e10843418685223618128ddc26904e637e288dc15722364bac8dd8e1aa237055c117842f1ce6109c21580bd061a18bc31385a502b24e3488d93bf0d7a386c8ee8d9aa77f055c69791dd1a31446e1f88bb70bd22ed20abc22f0cf2055c065911b249f493c9ded12526d712546d7524f89fa493a948c42108563a3288dc22f02ae030c065936b010a03249a9932f05da0304186867925224ecc1f2911aa76709e405f5291845e109c948536b8cf234f48928d18a2370dc433c862f0c4e4a4c2d2911b224a36cc6e28d970b8e37aa88dce9f1d6a171c88d53538cf2367c8928e3aa65f19e498e91251b361af468c531d9a7a1af471353159c5e1af46a652938c5e189c9e0529182ae032c06180c9014208bc02a842127723a7c71d8d3d06561af471382ed0b8e06a43ef875706e6017c4f341a98de21c343b181a8a2370dc431786272526381a75dc4330c113a86045867927693a5e8928dc482af19e411793b702ad06ae1d2843a82af08bc0d5843f02ae19c2662c2872639055e0ab81ab05da0f2e1e583d5176d1ede33c8e8d224a36ba351c62f0c4e09f42f98d1d0b4110fe33c841108164eca0d5c15704da05dc117807f00aa02a437087df0de21c343b181ab087e06a4338443f8356055c136807f02ee015405486df0fba1db411784bf2746131c21f8671892a3a2a263c679061a146428d82870be6131c9489314898f09e4146936d263a11041d88e96887f19e4117830d097e146428d815704da01fc0bb805501521b8c3e687050dc21f7c38686df0fba1db417684fd0c3e189c34193ab034e087c1e993a3098e161c21f924f089219c45da8b9f171e2ee418085ad238a0814721458780aa15cc99781e2898f09f425f805501521b7c3ee876d098e4e8c2bfc0550be617e42b9936b1d65131e33c830d097e146428d843e897f10ac2178e9a8357055c136807f02ee015405486e30f9a1d6437087df0ec61c3437882ed045e13f42bf81a9199a0cb40d58372865b0e7475041ab8e1a01fc009832d043e13a42e0911a83530bb4136817700fe131c25f83d70b8e0f6c10f888b043a177c0d281ab035208a435180912232330c662804b013915fe0ab82ed0d061a149a985870afe3ab414393810c1115fe0ab826d00fe05dc02a80a90dc61f343ac86e10fbe1c3437883d70afe0a1c9de4587a6a6055c136807f02ee015405486e30f9a1c1437087df0e1a0bb411784fd1d76381471c81a7040a087c10c922f0bb215142e585870f6e1f943f986a89d77055c136807f02ee015405486e30f9a1d6437087df0e1a1bc41eb8373073e0e7475d535382ae09b403f817700aa02a436f87dd0eda0bb4117830d0cf24efc13c857f1d5a10bc9c085191d3e146c9a9457f82ae09b403f817700aa02a437187cd0eb21b843ef870d0de208bc1eb857f27754efe1b8822f0c5e189c9df8ead085e4f0613e9374a77f055c136807f02ee015405486e30f9a1d6437087df0e1a1bc411783d70afe4eec13e93bda6f20dca9ddc05527720dcc1bd839d0ae617cc75e53b9884210bc75a457f80aa15fa0abc22f0cf2055c9dbc08b276b109c1f252c58cf20f248fc840b1c4e)))) (q (q (ReplayFast.packedGroup 6 0xaf49a380a90dc61f343ac85811c121d0633c924e8b0301549d193791d0915fe0ab86790c5e189c210842b085e4ee49488e070b4a16145e582ff181d07be0bb809900fe07bc2bf925702ee01fc02a809903de15fc9a380a902ae19e42c0837122c61d7c8de82ed0e822f328dec30d22371a9c7588e2b01c2380a3afc17700fe015405486e10fbe1d8c38686f102ae19e475a93172372038417681a707ae0f6443d8219012208a404d8d4c8b034d1c0ab830d0cf218bc31385a526d216042c28bcb05da1a9c9848e2a8b031b843ef870d0de205dc0ab807f0cf23b04669931705da069c5e6815d04322f2c3528dc501ca03ac07482290bb2160488c8d6f02d646f46a6457f861a09f42fc93c91c0e389c13881a70afd07be04c875f268e07bc9b4841f1d621a9c75a41ef8c5e189c1b885a524ae05dc03f805501521b8c3e68705017a02dc0ab8679223616145e582ed060e1a9c715923303dd446e0bb807f00aa02a437087df0ec61c3437881570cf23b046698eb5262e107491582ed1d230f5c5e68e7782ba0f642e185c90d4a383e27a80eb01d244623afc177013201fc02a8429084610b474f8e071d1a0cac13880a90dc61f343ac837b098715f47594099898602643af84070816103c204911b23711d7e04c8dff09860c3433c8e0f0a32446c28d927f073247fc3af4e0f82ae01fc215842f084e399c7398e690b0a0cac94593370eae37763ef87628133130c04c840b081e102415e91b88133130c04c82bd268e12546ee4e03811209dc05f4ddd8cf20c3415e807f02ee015405486e30f9a1d643af86e10fbe1d8c38686f10dbe1f743b686cb0a32146c7018e9b1d220ebc21d8ddd24ba3a2a6eec15700fe37741f883df1a6a1af4710475f80aa0e6474244bf85da21ea04cc177098601fc02a842b085e109c9a380a90dc61f343ac80991c064794702409980fe05dc02a80a90dc21f7c3b1870d0dbe1f7436b8427085602f405b81570ebe0e6425f8e8b01320f741ec85c7001239da3afc07f02ee015405486e10fbe1d8c38686f10dbe1f74365842f0856109c0ab875f1d1602646ee83d88ebf01fc0bb805501521b8c3e687590dc21f7c37881570ebe0bb46f0d38502b91d7e03f817700aa02a437187cd0eb24c5c992858525ce48ec94582011bc1130e0ab807f00aa19e43af84c31d6e383c7378dff1cce05e48b18e69260e4d1c73980a90dbe1b843ee87df0d961d8c99b9329259d4c1e186827d0be64f242b98e711c360ec41358dee9d6f19e420684092441383e261875f1c1e4d1c9b48eb724ad472e06e80be9d6f19e48b1807f02ee015405486e10fbe1d8c0ab9307075e3adc8e593d11d793ade03f817700aa02a437087df0de2055c008815d05da3adc98b53078cf2458c37087df0ec61bc436f87dd0d9605dc0ab807f00aa4c1c9e682ed02ba00140328131279e4f461ef9370a79f0c349e58dc4a79b19e48b191cb8dc21f7c3b1815700fe472c98b53078dc21f7c37886df0fba1b2c0bb815700fe0c3402a800900220194033815d026208041769307279703740ca530984ee4f22707c157061a19e4949827d0be6458c2b993c926124f2c7078df507620bb41c18ba2a79705dc0ab807f061a015433c827101521b843ef87631bde0ec47548e2d07b20fc41768d4910f6034c05f4def80aa02a436f87dd0eda10f49a2820904023aa46f783f1254e35229a2c05501521b7c3ee86cb00ce001c0f1530982ee01fc02a80092612383c1d88df5268a09b405453c98112088c9ccc29d017d4d1618680550dbe1f74365876d00ca1104098851b1b2e03740cb5309802605dc03f805504e202a40f186e1041208043ef8ea91bde1bc438683d72611130e3af815700fe015433c80b7017a101c2618e6f1992399c0bc9163085a39a49a38e7301521b7c37087dd0fbe1b5c378870d0ec64cdc004801100260cbc198815d268a386c17785c704360f7435085df07da44629a2c6bd044634bc11483f101254cde1ef83d91c360fc435e8d2ea59f0154004930500cd472e3538ea51c560f6435e83f11a89130e3af805502ae472c203807f02ee4d1c05492cf26d2495c26183af1d6f1a9c75b52cf8dc21f7c38686f102ee01fc8dc931707ae4b3a92bce0b0d4e384a261d25709854b3e37087df0ec6101c05880b702ae01fc8dc83d907d60fc47448d4d009a025a261c67922c61b843ef876302ae130c98b82ed06fe2e8a261c177080e02f405b815700fe1a9c2618ea507be38aa92bc6e10fbe1bc436f87dd0d9605dc058815700fe0c3402a800900220194033815d026208041768195260d472e0bb8407017a02dc03f8429085a3a2c701827101521b7c37087dd0fbe1b5c378870d0ec602641ec800907ae39de71086bd044634d41148092813309c405880b700fe0fac1f88e771a6a1af40268e21266e02626eec17700fe015400483d700ce388410092e71bb91d7e03f805506e2102c1cc875f25264d1c92b8e6f02f2472a92bc3710ebe4a4c9a38399081601fc02a8177239702a437187cd0eb23a128dbcdf50d7a347a742c37106e60de4191832b2782495c756475f8732102c03f80550ebe39bc6ff81791d0a39cc9a38585236d3a16205815700fe01542148e6906563a14945857d1ce13a163ab87590fbe1f343b186e307b202a41f8826b1ca334bc35e8e1a8ebf) (ReplayFast.packedGroup 6 0x5dc7408e3b0846331c97582871bc24db2663ce81013238ec2118e3502ee331c0ab807f061a015433c932701521b843ef86f10e1a1d8c71f8e3723964d5424a8e1725da3a447204e3f813238d40bb8e811c760dc49bb8de19c2e37841ce8e3e82a708140a951cb8cf2488a8e1c205273d46ee0168007005e46e46a68229013946e603f805501521b8c3e6870502ae08148e181e705764c32759c30d26a93a4e71a8e451d0b1a9c7204e818866383e04c938a9bc301fc02a8099264202a437187cd0eb21b843ef86f10426055c9768de08ebf01fc02a80a90dc61f3438286e10fbe1bc436f87dd0e3a1b2c0ab8df51c3608140338005000e05740f382fd05311d569a391bb062508be03386cb0fba1d541b9415385da277a04cc157061a19e4146809925d609e40a98407045e1d7c98c936d1c1e39cc20a86a101c202fc2f588e69c1f4c3c0ab830d0cf2131c17687b710f634723afc22f080e09e41b884110d424e542fc86c28d43497c74f422f880e102c2078409237233149034153813209e41868153045e05dc90e91dd278646f2117c153013209e4975828d02ae0c3433c822f0d4247743af936d0626366c6db80e1272a02fc47385c71b651d7e6db841f1b5d1a861178153013209e4975828d02ae0c34667936d19921a843af8cd2999339ac73980e1272a332405f475f8cf21d7a669d34b1c5d333e94882ef06620f74665c6a7098d0f76735841f1ccd0cc61778eb5083e3a6a196ce27083e3882177c423085a3a32117c2ef02a6026413c92eb02ae01fc1868055045e0cc49ad80a90dc21b8c3ef87cd0ec61d641ee8ccb1d0a3a0492f91e5065a0cac19793ba999701fc02a809925d609e40a9822f06624d6c0548157061a19e4665875f85da21ec35380bf01c23ad2198c28d00aa17cc2fc93350ae639ac9e28eb304da0e7c91c422f82a60264975807f00aa08bc198935b01521d7c73584211cdd1d7e37087df0ec6054c198809925d6055c03f92151d02108421393b9065e3a7a198c42f08463ac2117c153013209e4975815700fe0c3402a822f26b602a437087df0ec60cc41eece1b1cd639cc9ca832f1cd10cc603f805501521b843ef87630e1a1bc40588153013209e40ab867919960bb45e6930302ba1a9c3528e890022003c07580e919a63ad41f08219245617642e4875f07b108be03f86790852108c74f8e6b199e389c195826d05da02a45e686e10b86172435287df0de21d8c707815c82a7026413c8157061a19e4198822f02ee487406e80bf02a621ea117c22f05df02641868279062908be198809904f2055c03f830d00aa19e4117930b01521b7c3ee876d05de0f743508e731cde399c8b18d1d19931d0473446a184f24bac0ab830d0cf2131c9d1925f274a0bb45e6887b0b8e347474544c78cf23a4c7158ec122c60bb49a48ea487bb33142638e9285df01fc02a8331013209e4117930b01521b843ef876325d6055c33c83dd0d42332470d8e731cce458c1778e6887bb0cc404c827925d6055c1868679198a399c71082ed1b5e21ec8e5422f86620264975815700fe01541cc822f07ba4d6c05486e10fbe1d8c7428e1b1ce60cbc92f8e689d0b1b8c3e687590dc21f7c378809902ae01fc02a925f06e64794008931e9d03055c03f8ec11c563a041978ea487bb026413c92eb0e3e0f74737471f87320c3402a86790a32146c95543dd82ae19e4715936105da0f74752422f8662026413c92eb02ae01fc02a8679045e4d6c05486e10fbe1d8c3508e1b1ce60cbc734808b26651a86198809904f24bac0ab8151061a19e41f680dd017e21ec35392fa87db1a9c6e2422f8662026413c8157061a19e41178da901ba02fc042808b1a5e39a4184c3f1117908be04c8279066217cc2b992eb02ae01fc18680550cf20fb406e80bf011621ec117830901510fb60ab807f00aa19e47428d9b01520bb411783dd90f60f92198c0990e3e477490b432f86560f7a177c5c7266e2f341ee832f06620bbc35083ed07de446238fc71f246710cc2ba5215a5d638ac21391e58dc61f343ac92eb275e3892665c6a7262d1c7e04c92eb02ae01fc02a8679085e10a421691bd0e3e399c6658e211d263a2c176826d179a02a42e185c90d4a1b843ef86f10e1a1d8c0ae83d71c1f383c1ec51bd82ee05e4737471f80fe015438f80a9237a47941368e4aa3cb026497591bd1c311c7e8de842907321c7c72551bd813209e42f782cf03f53a166d4826d1b3508be37187cd0eb21b843ef86f125164d5c1178e6881330c348ed80988aff485405441ef84d6471204cc157061a19e404c81ef1cd603842bf84070bf24a842c0934e8aff02640f7857f181f4e74737457f813207bc73580e1199237fc0ab807f061a015433c81790afe17e49a38e7301521b843ef870d0ec6160473391631cd21d0405f82771c36069c2e383df179a086c1ee832f06620bbc35085df0ebf13d488c47418cf202249a088e68b0339cc6ff86790c5e189c1b885850b4a238c6548bcb017e09dc70d829b042e2a4a2bfc09903de39ac6ff807f00aa107420f84231cd2399c9a38e730656161405486e30f9a1d641ba839f1ce107be04c81ef0afe0af43a08679080e0dc492e86c28aff19e42bf930f1d82106420a935f26d115fe20386792526458c2fc8eb108263a7a0f7c1ef013215fc0bb807f00aa)) (q (ReplayFast.packedGroup 6 0x10fc98787410f6e0bb45e685eb0ea91ede002843f261e3a0433c92a11ce639bc8b184190f6d10fe3388005080e383c21f8cc5050e12f46078e67082239a2607c4bd02ae19e41769381179a0f345d7443f800a3a0421f9351181d10fe21f8e0f0cf24ef469a867902ae19c41768cc71c1608144ef4d35800a331c93582050ce20bb40ab867913bd10fe7078cc70ce200147408417181e001420b84110132055c1768d351d4210fa69ac2130d1219e43428ea50dd2096c6a28ccb845a297a663c099000a331c71b91cb082612547204cc7800a026420884171c723a847204671800a19e4338930f0e82331c20c8415199644949a14ccb8cf24882663c6790eab3a5c7604741800a4c3c74086791d6a3ac420c84150f6e458c74f471da44a3912338c00501320c342c18e1b0ce247e41e48413246238aa338c41726de4b147154583880e4d520a9ce3b1c2e0a0c9be40058132055c663800502a60c4c90c87550b06470c2c3c05500b619e4317862713be28a42f482170b8e49045134583813200140a992190eaa0c4c6638e8102ae0c3433c862f0c4e160c2c38e3f1bea081451485e9144e16941b8924523f1161e1868005017a0c522c1c5831c4d054e8f4800480230a2418a4005998e3a0404c815700fe015433c8de1000a4bac99f80a90dc21f7c378870d0ec6054c2c380110ce239ac7398e6722c639a43a085c707be004c10d8229045a34bc06a809a8ce3333c99f8de100fe19e41768bcd10f605749c9800f01ca0864114822d0456497c38e86a70b8e19c426340118b0e054c7408de100fe01546638099000a4bac99f80a90dc21f7c3b181570cf200447358e73065e39a43afc08b264500462c381531d02378403f8055198e026400292eb267e02a437187cd0eb21b843ef870d0de2055c33c82ed179a21ec0ae8011001e039410c8229045a08ac9c9871d0bd20dea38ecd6f1a9a37cc0278e088b0f00149758e19000a4bac70d81570aff0b3c14ad30d2661054e7408de100fe01546638099000a4bac99f80a90dc21f7c38686f1050e054c14a8e6b084617cc66285731cce4c4c7384295850e02640ab807f061a19e4176887b02ba003c10c822d2716108c25e85f3017e4e042b980d51a92331415f8d3482a70a1c9758e27084617cc66285731c424c4c71640059d023784663815700fe015433c8153268e02a436f86e10dc61f743ef87cd0d961bc43b187050b0e0a540028e6b1cce37fc7399163040a39a491783df0ae60c9c8958e64800b055c7408213199e4d1c33c82ed179a497c002926f1c2500167408de100fe055c176815d000a038c1868055040a4714031829985764eb214ac5871d02378403f805502a64d1c05486df0fba1b2c66382951cd6399c6ff8e1b040a46e404485730ebd0a562c38153052a384c9d58dc8852b161c7408de100fe01540a9934701521b7c3ee871d198e02640ab8205272615fc04482950ae6332c33c85e9179a0bfc14c4ccb998e081403f805501521b7c3ee86cb1d3646ec89580671d120ea475e457f8b0e054c0ab8e2f23f20f249928cca852b022405486df0fba1c742bf81e305760684986822504520a522c3ce811bc201fc02a8153268e02a437187cd0e0a1b843ef870d0de21b7c3ee86cb198e02641b893930b0e3a441768dff1ce608142c2922e9d23189c31785a50132055c03f8679179a21ec0ae8bcb001e03942f482191ade4e1c114822d00a23534704c0d50129161e0a993471d023784663807f00aa161c6ff8e1b1ce6081404485850ebf078c0d08225045247022c3ce8102a6378403f8055268e02a437187cd0eb2331c2c38e131bea1d7c7044dc98d4e382a3afc0bd2751161e0ab8e8102a6189c31783710b4a378403f8055268e02a437187cd0e0a1b7c3ee871d198e08142c3808923820a64114930d044a0aec0d081e68b0f0dc433c8e2f24f616141838bca82a73a046f08cc7013201fc02a81530ebe4c8405486df0fba1b2c7488dc91cce37fc10281a70b0e46e68958e65253a39c26e4c07f00aa02a437087df0e1a1bc466381570cf20bb443d815d001e0864114822d04563724759c05501521b8c3e687050dbe1f7438e820525493a467408de100fe015404c875f264202a437187cd0e0a1b7c3ee871d198e055c7038e6b040a471415d930d05311d7e7408de102a60bbc04c830d0ebe4d5470d475f9d0237840a982ef198e02641338eb30ebe38b41d98e289bc305dc9ce91bc82a737840a980992642331c0ab807f00aa19e405486e10fbe1bc43868e911bfe0bb443d815d001e0864114822d0456372668f924b1b913a4637187cd0e0a1b7c3ee871d00aa08148e2922f057615f414c930d1ce1054e6638e8102ae19e470381531cd537861b88cc71bc2108c9bb93751c3605dc995875e9bc3331c7408e071c4e39ac13880890506089c1118177034208a48dc4cc79d0202640ab830d0cf238ec6638de11c8a48646fc8a931c6e472c742c41f1c7e385c2e3932d145138fe140937c952748646fc8e450d1219e431786270d0a0dc42c285a519522f2c51382011c7e084c2e382171c722a4c374825a9c7f385c14092fe9bc347a4663c099198e378471b8e351c8a12547424de1813238d40bb807f00aa331c722827501521b8c3e687591d0238fc9758de09c7f391471d8e9308423822663c0991c6a) (q (ReplayFast.packedGroup 6 0x3241e74167800a0c340b382bf07ba0afc0b3805f061a472419743e993360bfc4cc432fa64e00146c38d851aea1254002830d26aa35dc0418d7901920bbc6c6921f1d650afe18691c902ce017c00286791af2361c1338083065e4e2c14385f30ae6363c15f83e905dd0cbe195841100be00146bc80c9065e362c33c830d0a32146c0028055073a0dcc8ff8d8907d344946b8432f800a35d4041826705de36349888d8e86174c8499f8e1682cf017c94d8005085e0bbc21186bf085a101c02a8d791b0e36246c2826701064e6a02fc005255e017c18686790616059c97591c924ba0cb20b3c30b000a0c3433c832f0986022c8b183e91b0a009c0b344c380be0c2c18691c9061a4c24196432f861619e492e830d00be4d1c8e4832e86630c348e4432f86e21b0c00280551b2235d46c3832d0b0a0cac973837b1ae61d740d182010f321c1c0f4432d800a4d72185c00525a60c3433c80bd06160cbc97584c306620cb42e385eb1d16107c74f44c3817a017c97584c30cf202dc1868167004a07dc317862706e2166a261c00525a60c346c48d91272a4a5a197c0050616130c197929b0af517ae8b193951d1915ee6c4841f1b09130e05e80b7000a4b4c186867908424ee42138d891d3e059c2e38025044e389a197c30b017a0014186832f272a1a82197c00505de017c9a3830d2392101c05e80b7000a4b4c6c88d751b0e4a5c04192e70d7a089c6b98d130342030c9d3430b80be48ca184ce2f0b0a37d20b1c0051b22055e3538d8c80bf0014186832f0bf2001418685eb00be0c2c13e8005061a0c240ab81632526130c68e8eb682c700141868cc52766361414e8162898709f402f85f30ae617e435f8005061a01549498d1d27920bbc94d8d751b1e09c4104933a82af0dc40ab9292861319e404380850116344c1848d8682af001418693b301ba0a740b18d7080bf17e4002815700be1a820abc005085a161a02fc0050852130c94d808300be4bac1cc8005085e0bbc20385f90d7e09f414680551aee09b40ab80a907e21b7c68987dd0d96363c96692cb041e019a02fc0050852130c002842f05de101c05b827d061a19e402f8167004a089c2bd826d0d4709c46fa457b8656020c1cc85f90d7e01548f3405f800a10bc17784070bf21afc6ba827100be0f962be8d8e86170014186830b065f47246bf430b8bf2001418685eb0bf21afc2bd8005061a0cbc18583dd998a47246c2430b84fa17e435f857b0be615cc1ee826d0426001496980550cf24a4c8b183e5010e35d46c38d8f08120f4c104887706164cea1f2c6790bf21afc2bd929322c60cbc13e85f30ae60f741368081000a0c3402a86a3017e0bbc75b80dd01521b7c3ee876d07ca381475483b11bdd0f962fc86bf000a4b4c1e9843d07623702197c27d0bf21afc2bd85f30ae60f741368081000a015433c837108164a4c38f82ef01520cbc37187cd0eb24e0c6c68ea5010e0f9235fc005061a032c2f5d1c91b1115ee002842f05de10b4214840707ba09b42fc85eb0af61a8694d8d888bd700142c3d29b1b0915ee002832f09874a6c6c343dd8bf2001418683dd25d647246bb443fa3d61b2a1eec58704fa0014186867907ba4a4c2f9837122c615cc9e491f91c4e35dc6fa8e2d010610240438271076234741778dee87bb161c13e8005016e10a4217842d0af60f7421f82ef04e2130a2c3c0c301964c72261c083080e015405486e30f9a1d6419784c324510f76002830d0cf236141ee8e208af7001418686791aea0f746fa443f800a0c3433c8d871c4a0f769138166865f001496983d302ad0bbe0bd929b1b19055e041839900aa054e054938f0dbd017e02a80830d7e4a2a002c30d0cf2055c00280c90196017c0a9857b1b3e38ec374938905de0c4c90c8a931bf23a1471b42ef851247620a9ccd100bf001406580c902a6161c21f830d02ae001406480c30196054c17786790bd609e49ca86a11ce639a42e38a2900fe055c00280a1087e054c3508e7301960c342f5827919920f7406480c305de4e54734832f0eca1f343ac832b00aa017c1b946a1887e0bb41868157000a032406180cb02a60bbc06085eb0cf221ec9d9841f08424ada2f5c43f02ae001406480c30196054c17786790bd634bc7398dff0dd239a42e39305145119c66ff8e730cf218bc31385a51cce161465445eb887e084c0ab80050192030c065815305de19e41768bcd0bd60dc48b186710d4e171c9d884c68ce319e40ab843f05da054c70989df02a6082476245eb8cf2055c21f82ed02a618bc31385a51796277c0a9867902ae2f342f480051b8a01744a781431cc510fe00280c90196054c21f8587a6a63a4a21fc0050186032c0a9932f1ca210fc9759364887f001406191b701964cbc0a99315061a446c0ab80050192030c065815305de18bc313841f0b4a4da42c2843f0d4e0e7c75f443f8cf2111462242ef8cf238ec7358eb5263a0bb43538bcd1d62171c74f84270d41054e00280cb019203040ab830d0cf20bbc21185f902a615ec71a808505da02fc1438df913be0014064932c85df001406580c3019203041868e3b1a7a09f404280bf014f10bc21692b681330bbc33c8e07098617bc5e5400582ae0c3404c8005080e029c21f85eb0626486438e8741083249b471f933d040a161a2f5d1e9087f00140ab86790ce2) (ReplayFast.packedGroup 6 0xbbe99c89c4857b05fc6d941678082025a0adc09901d605fc05d80b90be602b40b18125070601e2075c09926b2026407580bb25263ab40c6937081d7026405d9293017202cc319862702fe063417780eb26ca089c0b382db014f481414a4099814e001466d8099011209dc11381671af9029e0538627000a33cc04c808904ee089c01286bd0c660c32053c07f014e02640448277044608a435e92e702ee0af41968313000a056c67e432d81c2107c05f43138132022413b8227057a006c06c80bf06fe01d20adc0051a1a1054673805702b5059e06c8166857b05dc03f8627014e1b0c91a8099011209dc1138025044608a435e92e70c664adc18582bd061b03640b382db025e04f40a08d548617038417dc421017d0bbe0028d0d05971a9c68340a78132029c98442bd800a056c67e4167803649ca0adc00519ce34046718cd704e200e41f880c701d348fc04940998c5e189c04c80e926ba05dc8de8e691bfe386c73984950b8e169473386710b0a056c5ef40e981d235fc15e82ee81d30af48de40a5808601046aa4099814a02649ae80e92286029404c935d02ce0b2c6d4935d1b8a36cc17684950cf2171c9028bcc859703a48a186270c5e169407480d9059639a46ff8e671ce616042c285c706190b2e313862f0b4a036434386790d060bb41658e051d163ab42c286a71d4a14645cc853d0602112459b812700f10b2e17686270c5e169416585c717be498c9d042cb8c4e18bc2d286791c263a6c762857d17962f7c1e98bb481d70bb407585c70d4e4bca075c6270c5e169474d8ec1098a03aa0b3c099014a1a1c34180e905f6059c215841f0595059e07481670a2244e217dcdb30c4e026431780a505f612542d2830b1bfe399c73985850b8e19c4186c15917bd0c2e17686270c5e16946e285c717be365c2c28dae85f736f41f68da882cf10c421981671cd208be9158ea482cf059c7378ec105da171c97941678c4e18bc2d284c5199e03ac33885c71ce503ae33c82ed0d4e2f2c709857d1d8903a600286790c5e189c6738cf319fa343417685c7179a44b424a85a51bd633ea04cc0a5000a09f417d80dd01324a4c2f980bf092a005c07580e919b503ae06e814102cd03a60028679225a12fc679409985f6001404c914319b5028e075812e813310bc17d8005014602648a18d06814700148a18cfc813310b491a840705f60294051920f098a02643ef86e10eae1e4c05480e90a1a146c89c40eb80324a52074c4c5085a48d420385f9000a340467d832b045e143204cc4c5085a101c2fc87630612050404c8e6b1cce0cac1ec83f102ae34ba04cc407085e0c243b1870d0de2131406e85f90cf20bb41eb809900222f340ae83d90452176435285c901d603a427a83f12422330c88c43098ec61c3437884c5000a339c6798cc1034e0bb41eb8e77043d0bee6b8827d014a00140539293092a0bec68380d9017e005c0028d0724e6397217dc2fb098a36ca17dc5f90d061a1c24a8539263617e413e80050cf221ec5e380bf01b2341428e8d00845f10e41b94163800a337a052c0a3241e001433c8ce91c4a37d402b80a51c5e10546cd8141045e02a40b19364859714cc89c422f9c4a38bc20a8df500ae1b8c3e6875919a608bc7154163a24a058c71342bf827a01c2117c4951c420cac184837a814b001467480d904fa366c0a080a5252617cc05f801702cf0e0c03940a59c4a17e471384091bea015c0028ce90146483c217842d014a02a40b1c0c71a46055e020927c814b3894710832b1aee38ac2628409000a33a490786e10fbe1d8c1ec83eb07e2387c691804724f9028e051826d04d637fa051c6a31c35017e2628e5c8023086400781a702ba38142628e0a800b0cc402f82cb0662017c002830d002247f46bb401182ae00146bc8d75040a19e400891631b0a0f240b180a5013e028c02f92d300aa18bc3138167062616949299203134e48bc8f886b70dd20e646c44167a3d2017a008c33100be0c348fe805f061a00441964163861a4724186805f045e0afc198816302ae19e48b1805f000a015431786271aea36146bc820504ca059c18985a50832161499d881d23f5058e18691c900be058c165c30d057f0a1418c82cb000a35f20b1c163045f0cc4064805f000a4b246b8416382c6017c18682610629058e198815700be0bec0028d791b0e35d40b18415278d058e10280051b0e020c02f830d00aa02a48fd86e3065a35dc3e682890e0a495418c415799a2017e002805f066235fa02fc05f000a19e40ab808b02c64bac18584bd045e4ed4177422f8cf2458c0028587000a015494d8d79241e3644064841901521b8c3e68759045e4b049e0422f8d061a1494141638cf2055c8b1805f000a01540b1809f014a0bbc21393c106460cd494d8d831af236146ba870b006a081411741638cf2055c8b180050b0e017c0ab929b264e059c1e4800500aa36446bc8d7524a61064064820502c64f0419a8d8307264d1435b800d03d1058e213816282cf19e48b18005061a0154214937f2782009c19a91a31b0635e46c28d751aee00d41c980c9040a019c36587dd0e020f94917415782ce0afc19880051b223614002849502ad0afe0b382bf25d60cc419642bf80be059c9a3833106e21b0c00286790d061a146c88d871aea0afc17792131ae10afe04180051af2))))) (q (q (q (ReplayFast.packedGroup 6 0x336c344868507b2056c6b98d7704ae07fc11583e8845f35c4008c0990cf21a0c34280111cd208bc165921305290b2e6ff8e35052a060c9ce8e6d0cf210bc28c851b019a102402b84951cce0cac1ca938c852b37fc73784c51c9638d40028cf307b2375c0ff815b1c6a375c34486790d0a386c12b822b134108be0088da881d70a0c2f9405f808a01d2008c05f01321a0c342867901d6484c02f822f01d6017c04c8005052a00443538d071cba056e06b8089029a0f6418480708023026402f80eb02b60a5433c82bd0596382c715831305da171c1ee801117990b2e04c805f01d61a9c14a42bd800a0b2a0adce4102b6131415e83d6852b4c9c0bb80051a1a39147098ec101ae015c98784c507ae0a540a683d9057637cc0bf81a303fe06740f3851b0e0e1e643cb850c857b02240028ced01ae05341ec82bd0613006c02092d704490af6002807119d90a2e12b921082b700146768df91c2e12f418940eb9b6603ac0c6815b098503ae6d9809900be03ac6cf815b051636940028cdf052301041f6428ba64e05dc03f8d971b8a4d0c68c8057018a02a437187cd092a1d649168dae82b702640ad84bf02c5056e0ad80af02c636f426283d71aaa086602191d282b70224344868523de088a075c6830132017c342828b0986058c0758085019e02fc210860481d7365c04c932702b5017e04c80050d121a1407580890506088c113801b035e097c10c829100be33f41e78e54852305fc10c405f8d0a1a2404c80eb01120a0c1118227035e097c10c80d100364c9c0bb807f0b0602fc211842f085a48d414882bd079e017c1eb42bd8506022411381af044608a40028ce7241a49dc8e04291800a33b41f28e40843336cc34180990d0a03ac0448283044e006c3178627043202b405d85f30522058a10cc6850d1202241418223044e06bc12f801b043210bc05f80cf02c508660b18dbd098a10c2075c0eb057a03ac0bf8218852318242d083b900e90866075818d098503ae04c932702ee01fc00280eb19fa38147128057034e0bb46d98219008244dc72a42199c4a38e40028cfd0d1219e4342825b1a7208b40628a5f04321c343ef86e10152142475291251d3e102c52e8e8b086a0fdc52d83b71cf103ae04c867901d60a448928331097a0f7418480410872004625e82ed01be19e4892932702ee01fc2628e0b00ae00443ef86e10e060f2c054832f05260c048e2432f85da15ea008c07f0de21c34197801086130bb433c912501324c9c0bb807f000a339c8968d0700ae104c18487df0dc21c0c054829517260aec14991c487bb0bb404c932702ee01fc34486790d0a096c2c083dd045a031452f882914c213141ea8e0b0152069c9804581800a19e48968ccb19ad12f617680df0cf2449400286890d0a33b472084c507ae21ec1ec82571ba2297c118920b1a4d0cc633c9125264e05dc0028ce91c2e37d47158057082613141eb8331008244da198c00519d2053433c91251c56037c03f8d23018a02a437287c10f2a065c28d850c8523365c04c80eb264e01fc02b84c302b603546cd82ed034e16040b184bd0b0e0cc42bd82910526086438787cd0e0a0c040f3458788224daa2c0c0991b3d15ee5cd83d3171d0cc60d382ed00ae05dc03f833082b7015c0bb807f0d121a1412d8d9b05da069c6cf815b1a3208b40628a6104320f5494044c78dca02a2261c09902c60c3425fd205097b0104218c3d707db051493e415b8cf2297c1168d1881d702640ad80eb1bea0bb41f68431008244dc6fe44319bf237d470386890d0a096c68f83f1045a29721f6cd9701d702640ad932702ee01fc02b80eb06260fb4020843105da069c25f8229097a086489b87110f321b9c72c840924d112fe06b9210897b44dc7194431a64e05dc03f8e171c4e38a4066843087db10bc33c85190a3613f402b93270d121a1412d84bd05da0fb471d8d3d045a298452f83d314b90fb602b817700fe102425f8d271a82033405486e30f9a0fb492644bf88120bb406b805702ee01fc06383f10152297436f822d04621f746e8876d0282011421d838b00e512f6993817700fe385c6918e271c520314218c409015212543718e210f9a0fb6195839523c50c4e02b932702ee0c4c1f682ed034e12f47588409086112f61898041098a10e689b83d68863035c03f8e41019a0cc619880a887db010471583e5898a0f5c1e7c14d24f90c4e34486790d0a096c18982ed07ba0f3c71d8eb1045a131452f43dd8d121a1412d86791a4e35142628a5f1b9a0f5c1ecc045226d0f5e319862705b60a521e7c67907e229745d7822d098a3902189c6890d0a096c33c86330c4e385c6918e2b1c4e13141f88a7d175e37341838045226e0b6c5b040eb8132056c99380eb019e015c0bb807f1b360bb40d3831306631b843ef870d04320cbe1149210862736dc20480a9019a367a075c68301321a1c33c80eb061b1a24342825b0cf2366c1768dbd098a2ebc52f80911a31056e993817700fe00146738d0119d233b402b80cd08120bb40d380a90dc21f7c3868219045208b41158cd719c60214025816301a20252075c42f0a7a146204cc09901d605fc6b840eb81d64d6404c40eb81d60af404c40eb82b603ac1b88099017202cc0bf818d061a058c1dc832f0036089c189432f815a01d2189d20507da131a186c15b0ae9) (ReplayFast.packedGroup 6 0x1e5e144913c8f2b0a94178479385661e3e392874706351e1e0d981de8eff107c228477581aa025a3b9c33306cd1db601483688ed71a6c34886088ed345640f4476783d21c2497a83768ecb012c04b41e1836607823b1d1d103dd1d8636780668eb310b489447558096034404b47518ada1c8a3a7c04500e11d3622486088e870a2412cc42d017d095612c869b04a91d068a68560812b035404a436b86660daa39fc04901391cce06f81968e5b15fc38fc6c106391c7619c83370c751c6e06b8147008601c238ac0ed0e2304fc089470f8cca0b6a074c07d01d1078e02b81e28d6f016435b470d81024b7a0d5c0cb03550f7e04183de8e17191c8aa4707809e456a382c07d26f51c0602781d88dff0ebc79e46fd8cf24522033c05500cd018e02a806280d30154034406580aa0192035c05500d5157e320855e8ac319042b041e780ae079a049c07d0125086e040821a82bb01fc0ae437780b20dda1bac05906e90f6e04183da86e701641b9437b80b20dea1bcc05906f107ae02b81ea83d3015c0f441ed80ae07b215bc645056d0ad632282b48573191415c44818c86120223fc64308fd11f6321847c85671914159421f8102087a335c63f0cd519be31f866e88f7190c23d45638c82158a2adc6410ab51576320855c8df7191c8a240a58286029237bc7d50f951bc63ea87328ddb1f5437646e98faa1e9a2bac7e50ae91b9e3f287668dcb1f9438a46e38fca1bda2b5c7cd0ad51b863e686fe8dbf1f749a646c38fba1d82360c74f0e991afe3a7873e8d7b1d3c39646bb8e9e1c6a35cc74f0df91a963d0879e8d471e843c746a18f421dfa340c7a10ed519de3d086fa8ceb1f143dd46738f8a1eba338c7c50ed1187e3e287a88adb1fc42b6445b8e86116a30dc7430f8517ae3a187b48b931d0c3b945a58f321eca2c3c7c10f29160e3e087868ad31f7c2b445818fbe1d422bfc7ed0d0115ee3f586808aeb1f8c34045718fd21a022b7c7e70d0115b63e3861a88b71dd422d40158d8200522b5c6bb002915a635c801483df015c0f744df8c8a4a8a26ec6470ced136e0279164813b021404e44d98c9215aa1f1c08b07c50f9e04583e6844f0224113422181120882111c0890445089604482248913192c24444d78cf21362261c67909b512fe33c84dc897b19e426b4097810a025a04ac0850129026e042809a891f19242b4448d8c9215c2245c6490ad9121e324856e8873192c24744358c96122a218c64b090d0fb6325848c87d3191c33a43e58c8e19ca0b0c08702c1057e043815e82cb021c0b243dd8cf2137a1ecc00524e10f5e32d9192879f011489843cb800a33da198c00519d90cbe0028ce686270014679430d800a342a184c289251d0b2e0b48f9c857f05fc0a1812e857b05fc09d91d4835305fc0ca419f9ef205a47df40a382fe050405141678a32119426e415b810a059a054c04522cd029e02182be8133003c8ee816280230014678400fa53600440078d711afa001466d80d7029a01c400c80a4801f02647258099001e001467980d7029a01c4021804125c6357a04cc00f22860262052c17f059e04ba04cc0a505da0264007801125d6001434486790d0a33b4054815b13be2e4c1478a5f19e2095c0d680a682b700140cf938a8153001433c86830d0a343490982bc814f0a1c16781f4814b003c00892eb1c32001467480d7029a029c0384099801e004497586890d0a02649ad80a50152056c0d4830904b906a606e8279053d02a6176827902ee4bac90780050cf233f46868415057a171c0c19125179a222c0d48d1d0fbe1b843df80a9000a34040638cd71a1a171c445841501ba09e42f6857303ee006c04b4099801e00440028099059633f204cc011001e029416580988613010494a42cb81ba09e494a801b002e07dc96d829582fe02fa145c02906d9056e022929481330bb404c85f9052a001467d815b065602640028cfb0bf23404685839700b20bb413680dd04f24bac907861f0cf218bc342829f254e08a4671856b034a4b7c38787cd0eb20dd42b985f3085e44b44ef85ab1791056e00285f91a02037433c8cd707e221dc5d7912d030610bc9d940a58022003c975800519d20294053c043008235640b48d22814b00149758ce901ba01c40a68e18801f36a46d98011001e058c05380a502b6058c05280db25d61a2430f862f0d0a449c2b4828b043b06b40ef415ba5d60c34210821c814f003c9c98011001e058c0ad8423014e029410ec0db0cf201d40388449024a1462053c2870846036c975830d010a010405f80a7024601c20add38b001f003c0ad801104f218bc31381630aea08742cd81f700420634185421d884203641dc8075002e3474289845081531b0c0548059110e171c74d400f9b5236cc008827902b610bc2f98573013217e4975920f02c6036414a829f04524d9c13682ed0596003c6db8daf1b82031c19583971a320dd495387571b2a1f7c0d2870d25bd003e176826d04520a540bb80a90dbe1b843ee87df0eda1bc4386821d25be003c00381a502ba0f4c0748309087a36bc1cb8dc0861337941278d3c859710bc3fd818d27650a5620884091d19056e0ad8da8845f02a437287c10f2a14320adcdb30022056c6de822f098a15fa117ce5d0d4e398a0adc011256e02662168cc4802308bc00880991afe35d46be8d79000a)) (q (ReplayFast.packedGroup 6 0x2140448f70918f1764463486988aa11f2421c08b010e1fde27c87f69007210c3ff810d1005210e08281031085217623e82b510571af43c047f788be12fa385c0170042076203dc85d00f620ac00f80b3025e02d418788691bca1c2c6cd87f709c213a46e688e88fef0aac05980ab0116021c6f786bf05e6056447484650fda37ac1ee819b11ea232c3f987f709fa15d4352852107de40f26f7c0870ff237ac4748159201537ae045808708ca0f7427e918e9b37191442a4869803e02cc09780ab10da379489a868f0d6637340cd8d9b10d137960a1813f1b8937860438ff49b5f1fec12e473b8cea1cea662c089010e3fda03dc07b10bb20ac18382ff10b9221e208888690d7151c31d483984ba209e00b802103bd0b1e66285cc80f701ec41582c710ba138431f872d0d3a1a64042808910d6209c12d825d051a06fc18d87470e4a137c41c42c7816602d4187882b003e04bc055808b1b5e0b1c3f6819b1b8a04fc8154dc5810a021c165c2cb1ff536be32982ab1b89366e04381591ff501ee6e6807b058d1ff67ed81691f3d0b2e7dd81691ee90b1e41588691b6e228203dc0b3003e366c680882b016a021c187807b10ba056417f8ffb057e402a03dc01f016604bc0988daf060e056427486530556022c042807b0112021c16582f31f5e40247b687390e7a00dc37886a31b6e3fec163889f0ffa450c135845509463b7c26580c300ca104c28591be9b5f007c0ac8de1057e36ba6d4c6bd1b51378604390009b8b056417991730e71366e05980b5061e37346cd882b02b2007c059812f057a04fc6e2486b8bb221aa6ebc2a52305366e15e801f016604bc09f8d9a9ba314042654dcd8116021c6e4c465097d366e4348d9b114137160438ff89b7b00bc03292e10e0936de32982ab05fa462a6d9c10d107536be04280871b2d20ae41588709b531f6c3354d9f82d23dea415c859102220ec18082a3010a022432b82c30e621bc4392874905660c6c0df81c7051a09544154d9b860240aa6cbcfd5202205a47cc4d9584fe06d40fb4d918756083c2ab8a049b1f09e48d84d8d943a28341a589fe84731914392857504720ae20dec5d90bd2469a0ddc1bb037a18ea6c5c78b0f36147a1bcc58506f1362610890849b0f09c40bd923c830f061c0af4d858caa1aaa6c1c0dd1aff060405f4d7d81ba060c05f474f81ae1d3a6bcc7ef0f9d35de88a866a9aeb150c2b04d7387e20fac7ad4d7185ce19740c0819d0d6635be16f83e49abf037c0688f609ab3013c08c4d558d4a15ea6a6c089050202fa6a4c28503e9351623b84b09a830c9c2b486cc9a7b1d1c18e4d3980a600aa69ac54d0cc618ea697c4190aee0dd2693d16f0e91348e1838463221a1ab268fc09704b50c6613d831893bf13ec34f490589f610c208ec0ef02bd045e08e8019022d1e463c889050d62277a68ec6e90f71346615b86170ac1344e2f0860886df178434f436586ca00741b74cf7866a0d9a679d1750c5213624efc7910df6241247bc2a30d7a0aca476c6a10af5234e28084e30a3d207627c845f09111e4646987d1256a1e4440e88f691c317544ef48d38f2223dc67b863f0aea344c476878b11c233cc2798d0111a5344e277863f0ae9341e3bc87a50ab6185423d48b589e20d3c201484b88be0fb217ac2ff05e91e463c887d10e6e212a3c8cd07116a193c3c888ed09524602683c79111da33cc3279181093e234c5dac35d1183117421a479199e6230468387911a1a234c2788bb49a1b0d7421c4cf181ba14cc0c1913e976b33c45da4d0b8d6a4ab23c8c4e111c21e4435c8bb49a0f193c45a8d072301173e2b886750b9d0cde31a84d9091e014c19b83669a0f33cc25188d31a0b13ec680c45d091120762da881c99e733cc27a88c099fb1ce467dd16f255133de2ed88c099e703fc03f807d02e233c637a9265109533b633b857a99d30d1c2184ce786ba45b2671c69b0d2217fa66fc5010999336e35087d92301335e32791808f3b1e6c3ce87790fa611f4308918099a3334415a4cd38a9615240154cd18c264602667c45f0979332e23284d6909701fc040884a99930a6c9cc49c589ca2712663d2c30639331633a857091c301fc04184e109ee13ec47089c511a5330e93286f499831f84152926505ed220e95d86689097220c4258ca9854a0bda607c1af0441277e041808113bd2f7e95d9180979713bc5dac07f00fa05ba53eca7d0f192a4e39c8a7d8fa6460252dc421089e02fa4efc5430b9d271622a84ce9343021406880be933300640ec494f809a025a3d7c0df0f5d221e195839f10530dd421f806685f7060c06f82fa8ff719240ef47f1806a032410883ab00cd0b2e80b82cb1fb114ee0c280f502bd14d629d868f0a691fb623284f70a1e12f23f5c0ef0fd305f40af47e7818e00ec1fb80928fcb03743dd45f58bea1a7a2c9c58d0b2618ea3f1c5510c751f7e05c8194867b0cfc19e863a8fbb4bd41b947d5a3a207a23e6c049012d1f2e38e83668f8f107c1c447c588ba10c23e1d14b056d1f0613d829e8f7f0ebc03286d50b92110238ac04f0e291eee0bf93908f6f063409747b5828a02a22fec27d053d17ee2fe85fb0d3d1ece05e84508f5f14b40cd47a984f6063c1854797831e1e5a3d3c32506e51e8602983668613062c184479f89e215fa0f6c2bb03d91e6613285790bd9) (q (ReplayFast.packedGroup 6 0x15fc2bd86bd0d423bca955d1e708fd4a960869232a54719145ef45cf8bae173a919c85d24654a8619d842507c54a761de804707894a5e8ce92938e3e1fe2948c30116d94a0e8a6855c9d7b0a8c75e528185121812582c5430baa2c1293fc54724fb198431d527ba5520ad41518b34a4ef16e42d68a34a4e748ac8c052718c221ab2937c63f0c822c82936c7eb0a6d49ae17e9214a4d30c0490a4ffb9ff60c82931c0ff2551497e013801d0231495e1468320a4ab4ba48c05253893618d488d524f85d2374a926c65706021aaa925c66109354916086919a8d8f1b1c3ca4dd78c8a375a921c6a10f55466e954919b256949061a18335091d48a621485fe94fb193c24f8a7d2451484690887f4a47f18d4314849aa47306148e3523586022afa919d18123d31f44392877923d148c63528524a45f1b146f94f718aea15bc3e8916f1ee219aa916c10d02e523b6476847e8b9f15142e7522b8b461f42914c4551c6d47fe234863aa3df47bc23f4ef39de618648ff4ef3821a11fa37fcef30dfd489e02981dea443488465b52259be6488e6938320a4431404656521f86424b0c335466d820a19b290ec01d03bd35e66bc91808ba315142f485d0a4330bfc5ee4f3d9e7a118a90bc2a3021a3edc2315215998e118a909c1d7090d48463e992b4a41f45bc15a520d9ace35743538d6ca41718fc3218b0aa40f05f405f520580a6097a901c5750fa24ad28ffc10d056947ee24e849f18a547e63279116a3ef1f4433451f1821a0ae28f7c82b057147a623e91e78c320ad28f2c64f17bd478e95d866ea3a705f40cd51cb85c2396a8e4c49d093e2bca8e2c49f094224f2719c4f31c6519c627a86709a47195c69151c388520f8a72ac5a71ca936be3498dae9c4b16bc7124d8780ae361a8adc5d522b53fd601c8ff48d1b05e43464e4189f63902728c64b1ca10de620c83789b0709ec6c151bd89c6337a3a6c6b50e991c36136870c87bf10541ef510f8c7e443a89dc4e3227540260c490089aeb17546ba51bb831647da8dcc301231d1ebe0c187ae8e0b030c38246fd800a1bf288fc63f223d20d62ef88348e27010438951b780921dd28d3c5850d6d32a603f80811951468e71c82bca33f09e40fd518b804a00640ef5173835a07e2414c82903d545b631b85a08137035404d46b790521ada8b2c04f0235457686890df0b8e424a8adc34f1ae91ff63fe90189b3f367c800515989f612224bad15909ca13c44ba515989d225e28aac0e101ba14d28a4c6630a8e166a779cef322b91bfe7798f430dfe3d127d7caed021a30e2779cfaf1de545161a7834d13f9056e067815a822b010c076813d022944f622f84d6a263062408e512d89d2467a894c63b0e3a449e2a7802aa24b0074089511b8cc2166a88cc3a107ee00ec063840b064a39cc3ab92370b021dc41a884a1087544562ed855a9cab19442a08e550cd543e615191189cdf15042d3866b0f921f42370c5851cdd074e36d86e103a543de272845508f542ee354910d230140f607f8d049aab3554292500989aa46127fec1d9090d3fee352874a9fef0eac73a4ff58466024a7ecc6bd05713eee3358fb7a3360ad27d7c39d07320e7c8814f9f834e078a7cec26b24853de66bc92b49e4f08cc8e0430f861e3c9a7bbc45d12093dd66d48df290d313944344f718c260ad279ec7d11e2f1c946f94ef39de60ebc1d890f89de743d41d990f69dbf150c2ea855c9da7151c26c4e8b9d163c222d1c7250571167e2d186290b3d3b261c990be9d8b3ff40b48f7686df19241b74ec18c9e1aa275fc2ff23393af63e88eb78e4a0aca75ac1cd09bd382e705866e9d673b240b48eda9d633a7c78e4ead8d8a4aa2754c4eb0a3d20a6009800710513a962f0848e86a70d4c750c5810d993a7e1cc83a521753a6e36591eb06e51e4e15187928ea31d4415947219bf20aca14bc721052d3a5e32e91929d270c048c78e9186363a3636087f89d1707fc78b4e898e4a0ad2742c57d1da53a061038ef29cf30814100905c9cef151c2d04daf8d2e36ba35bc6b703d139ce192838f06e539c60d18e6f84e607a23b0c7610ee139b602080cf00e539ae8a883889cd310b41c44e65866a4efa731c1b703e91a36262815c8c0f119c1a1863a8c07180c34686068e27033c03a45ed84361c4c30d85ec9cbb331c3374e5988520d0c1f14b058ae219d42e5497d960a040c086897c960b24dc0828b049cab1f443d2855a9c6702447194e5188ba3466332863a8efb1df43c0861f0d7a3462722c5430ab52176308861310b9390622f852d09ae1fac40e4e3f8302353271dc547091d33de26c848f00a633da338c5df012210162b88671080938e6332849a9c6f138c28084c89c6b0d641b0802a9c6705cc8bf847e9c5f17740e4828f048138b6180831c9c57013404e4e298c8a3732713d06f20fa171c8434e2583ca4212710c5470706168270fc35d07851f563ea80669c3718fc25484ef17bd386632c85452231385e01081f49c27355428f4e0f8d4211ea463c5df118d382e3e887252551382615a86bd0fb6460241ac5d71069381e27a84e9117938160428017011200840ef825c9bff15746fcc61f0e5137d61518103056937ce15182b49bdf45bc26f4deba26e08646624de58b5e16d447c4dcda296137a6cdc7d10e4a137a662c089198a366c0b48fb69b37) (ReplayFast.packedGroup 6 0x50ae26f85d722954ebe27693aea7c32e741838b4ca75f10dc2924c4d989a4ebc9f08c8ea853175c5fb5427841607fc78154259e4642941029084a84738d4a10c66508d20abc31d4d858b5a26c2660c18d0a3132d63578d851956140465a4b858c8a33025bbcb8516ed4ed624f8b2e893b4ed45f88c09093a306a9dad3b50946127c5f55419a49a50643554f11a0e239e4788541f85621c72a0ecb91060e2d02a0dc30128330bfc59d54179826140460d541581e203cc31d541381ee18ea908d21120e20824788434588ce0d12363c4df05fe1b1a6cdcd9b25694fde9fb924ca423081c1088f0294e7484476049819302128c2538920930329cc257892292df260425184a712dd260661e84af13011ca63298728a82319842ce47b78f6e126aa07c3c5253a01c2a06c1cf1d6d502e2a185caa81311241e254078cc61672a02c3010635500e1a38e54a7fb0d3c9fe54019d1a1aaa9ffc301252649329fec34d18654d7e151935ea5c7073c9718d74a6bf4d7c24453a989ce4ea29afc0ff23051c86390855ca24f198431d8d798a9a449a48bc4a7122d33a630c84ca8ea3193c6bc4729839e1774320875108a6073c15182b30e52187c674856083c3014c0f046f78546195c37b524387060ef223cc5a70b6a28ba239c47908e611d49af482b905611fa8add24322b51d461518750a7f7283c2738a22a7f3184488853f7a30e4c5a9fac64524a2184c8c153f385ba0f929f8c1c912194fbe18e93ed9a4e0ad29f5c7250dd50ffe28e83fe950b4c2454253e9809204629f3c2871cc54f9624793e380a607629f0c4ab187d4f7e05d8450a3cb18fc8f253dd88ce18ea9edce35091d4f6616e83e8a357014c8d58366a7af08c420153d58aea1fcc35753d3884e0f8a99fc547267d4f4688d93cf850e07d29e6c38307894f261519182a667129c99953ad8a8e122a99fc38322354cd62f08ed2a62706fc631c5e109b12a3699a933e94f717849894a4f949e177c2eb8a8c949f318c2ec8a7a948f291c9d68a4ea78f1154888511388aa444a9e2c01b00520d9a435c64910d529f61e98a7c97bf15fc35e82b30c262f7a54ec4551ba129fe54e85d70bb229fa54ecc710bbe2a729ded3bd0b5a16bc4ff4c4d989a4eba9e1c49f0946129c4b453bd987616e450f4c4d894212946264b85970a12745ae53bb8546194c16053b5a76a30029dcc28f063547268e48af31636127458551c9a77247242548ae8a7732bac2518b02a76b12a45f353b196de128c5aa53af931625c424e8982a3c718fc8f153ad8bbe2bf28c1c64523054eae13b8220a7531f843c49112a74f0cd41f14fb79f6e4ad28f3d1e709954e969d285d70bb22a1a9d2caab0bbe31fa748ce910d554e8e0e382b2a743152c2a38e6aa73f0a1c2d0539d838e4c5a9cdc65325454e662ba93958e8e0c829c9c2330571445e19a83e69d6f4ad488b87d10c2e3ada390c6130e414e46915866ea71f03fc680538d8c8a33b29c4c5e109194b1620e92c4a07713bc0b648f78bba23da81bd03b0d4e40da9c3c1cf039a268a9c2c2790c0123de0e788f6a707198c2a7863aa65719149955381839e07344d5537f89de13a4650537d80c204e2930c0bd24c14dee27784e91619483e31f920ea6f30a8c70453778d3217fa9bac63f17bd4dc62d989ea9523176454848838c7e220a9aed16f0dd20adc9ae8560a6df13e422f8431103a4db619a936b80a20da2907d2a30ade184c907536988be13e421853678bc238ea9b2c54b03aa13629b0c1c714594d7e9938d74a2531984894535d868e03fc1f6535b89de2c6a9acc4f509de31ca9a9c4ef26a54d5e07f881ca6974d2c6f9535589de13d45fb535389ea31ba9a8c66322514d3e27784f515f14d3627a8afaa69703fc2444ffd8bc23ff247bc64511ed4d262ec828f22414d1e64284e718c14d0e2eb85d518bd4d062ec8574a67f13a42778c80a67b179c14686048f270c043c952538cc2494a6bbc5d51aee3912707c5dd0ae91eae70787aa9337073c0e6899aa29b4534722533b820e11f299cc5d90af54cde2f486550d514cd627284f109d6319a999c10724654cc60b48402a65f18b431b859aa65b1f4408185a2a65715ec33b8172a653167c2a792be9c3717643278e1aa64f37e415c52efa5de182297ed2fd0c114c961eb8b16a6473a5c593532188ca38e2435c66510d53af675e846288f346043e887a50e4a35d423c82b8a63f043415c84f3263b190c8a5531b8cc20e0c24d5257a4ae180295bc651256d4c662f3828d0c054c5e15182b2a62b3f642bf46758ae219d49865313837e3b4a988c09102e54c3e95a82b9056a155c96b53098baa4c227fec029003a3ff2986c5450bd2172a523c5d90bae291a985c0e1053d465e22485fe98ef0a348cb48f791ee15fa542cc770bba176c5424c779546177c63b53098bb2175c540423f8e3208fa983c0910af61a042014ffd86860cd47fe5305893e4a92981c4f309de13d462e530189ea319297fc4f517e54bee27a8c62a5e7112429952ed851a1802974c3010e594b8e6fc82b6a5bf07344fd47ad8f561eb435e86a125ae0ada917c301245d4b6e2f4924ca5af186423f52d38bae175463752cf8bae175463c52cd893e48ca965c10d10ba49ca964c15119954b1692083e2a58310741f152bb811a097a95bc5a70cd54abe2ed8e54a55b)))) (q (q (ReplayFast.packedGroup 6 0x200a475c18d0d2a19243458693078a4a7494a853d130e23ac037913eaa031924310861d0d16191c32586930c46545ca8a88d1192a16bc2dc8c9118725404a8955158c42187434586470c961a4c31185ab0b6a16dc64b88db2a2a30faa8bc6490c42187434586470c961a4c3118a1d102e28842d985a713fe287ca8ac3832a27166c24d818d085e17c405f9511889a182406c83c4aa0319243258c3907063242225c6950d16112c0c9853ca96b00fca5a548d839a366a8fbc4f3230543e62a190f8a26344c425e4d079a0e47da9cfd39f0b351db600d876ca86354046805075839a1c82830c5e523594156a18802a9df710bca464e8ba0aa3a2c77d5055a0aa08141009060a0ab41541059074854f0a9c15a4f09841a07fc784550f80aa032413184c6a81b193c2ee940caa1b192c33c84f90d3d542e34c869d04b554260258094aa0f4f0419a800e8e2311746808711086154163278d76aa07341427d950180a210c2a7fc30705560bc27fccff91ee553f607780f309ad42be857857d20ed2d265cc8307169135260d682d91a91469e20c91a686a700d419383f306a653ee0618066a14b0a0c113505da0ba419485281ff2109417682e820d040641c282ed05d040e414a9fcc50122161e249fc86a89d1b3a3471654f98a66037c29b54f78c8613cc2ba4db39b6621e27fcc1691ff140160b49004a9eb28e44e081cf135553ce0e381c91641385e70b8abb038e296270bc1cd039229020e9c0390466074c7fa42d19c2e02fa031c03300c506de0fd81f705a206daa78c02306d11c4607680510e2153be0dd82209e773cec2628f34a9db12e48c240638416018aa75c6d10b0612c2a74c32b08220dd2a73c02f00c9539620e93a6a9c30064a7054e385560bcaa70c02706d1507e0148027283d537e02281df03b253762f2848ea9b705fc0ce5123831a448a13fc1b504fe07d2a6cd1b3008a02bc03854d78086457aa6ac043023139c66578c91093e32ea2ddc5791ce21c242f585ba89172a2425f84d709163ade19a93d2858b015c16247219d6e183c39054d3821a13cc91954d181920a5c0334a8395062672a67c40908792a0e74b8a870b5e16d42dc8a83150229c4943c3830cc2151c9b3933506c24a1c2d046b38d661beaa66c0ff22b1532e2a683850b41532622483c6951318d426b84bf06864f4a492ca89124a127c49154c7951e2a7c2508926951312b42538a88a98b13a42ba54c38c7e13d4901517ba2f6132aa60c5850af24322a5fccbd0bb631fa6d6c0551b5952f60db81f8a97702240428255101939ce20b8e72a97310441958372a01303d480454b782fe050c0cb54b5864a0e3c23b8350a967035420e8097003a4efaa53d4a70e8d44f627c913ca96303240334f17a33a3c5c3f954afa30e4aa2a56d1b91d1a50faa55c4ed0ae952a63ec86a52341529e39b94a2a94b04346f954a3854a0bca8bfc4ad22fd52862ed9202a93f0d74752549d8bc2526e1ae8e3aa93306ec11345978b2e25a2a05c5d5281539162ea8e449feb03147fa546389ee518a9b2c5e526c949be322926ea72b197c35993f2a1f3191487c52b18c7e4ac2737c6411cdd4e4e1d2803500c9488e11b93928473488c9544237846e08e49ca53938aea15bc3a3916f27260c82707c6411c1d525e273856ea92b010c0395493821a4aa2a48c05106cd523e8969171a2e24aa2663ccc70cd545fe0818e0888fb13a422a810508fa45fc896548d84fa35f29f6d3ed287d4bf697e85fea91714048c75489808e01daa43c087011612faa18d0892861521615282ff0d89520e1c394818bde446aa3fc2870c0151f62a4835b091d22ce27284f11179201624684d90a920d9a400c805095212b44004805900a12bc459547ba3ba003aa3cc5950c7551de22a847ea8eb063c18a53b18cc616825bbd3b116ed51bea37825aa8e70f9c0075471a5d61674a37c5f1044d51b692e800ea8d7152c631546986022ab29eec66527b9519ea138604a8cb097412f829b044d08ee10b823aa8c7143c6655461a0ca3e6c1189092a2531174894545fa4b20cc2a2ec2a528a1516e81e92a8a87b071ca1e54598bbe17645db54578c261ab28ffc5df0bb22fea3cac2130f29417e33091fea0b70bfca1e4f859f0a417c116905aa8ab509c30154438116510aa29c6910c01512633c9448a8a30bfc179544f815602d414f544d85b6512e09382e8a893422468c422384ee088a68cc4651a31059e0b384c29ffb3ff41f153df815a4f7aa23c053091d312e62585af140551168d787c0a7cb509c2fe41b18c6e06c49f24185830a03d40974999804a2662a21c335005550d6a1a8ba509462ef2a1ac49f286950e61408226a7834f04007434186824efa9d8d3b1095250e2362c6c50565482e322920aa8830a140fb543f85fe0c72a1ed3b91a4e137aa1dd3d3097d50e65a88b55093e2d72853c609214e1802a1bca0b146610dc50b541b8cc6422431d53e1a8364f82788c2ff1655275e2ef824085df275c1774e799e223bd473c9052a86b12a45d0543398120bfc5e24397872e0ec478e54318cca47fa844c2ad211150be0268094a84f02bc05885f29e23509c78850a788461142844c2af00553cae8538f2b040a42224ebc301060e275a4b4c28703ed259e4b48967095a30da4b4c4a7093e25a2a16cbe105fe308a85dc64f2175) (ReplayFast.packedGroup 6 0x1a0420083a3080522464658909010e518c45685d711d2139c44882ff1bd52c163208b049cd707d42ce490182d602dc0118907002e008400f8e6b104a16ac35a84491202178497e4e8585fe469232dc2170cb5387e01785bf29f617ac36a4deb90aa191404280892242373414681bf04a93786277872c909b0c1c8054807854a4fb20b5ce9702d51e3e34886fa8e1b1a3c8ba46c784120844107905082d72244412816b041e0844456885509be1c943a386c7258e0bb418d42dd89de4e62168d237297105ae05a802102d60b4477882dd03ee17848ca8907104a22442d888b90e9a1c346f0905d037e242442a864526b250ac465470d85a23bc416e9195120e209401080b503ee3b347848eee87cb0fc40a942dd9de20b44059801f002e1e3c32f870d0d620f9416e93cb022637ac426880702063b426f5c017003e044c01080b503ee3a123c7c8911c3e20941468ef1115a02d442a8deb120e00840fb80871d6641ec806820305da1e3c26f4eb3816e02d42bb857d0be6421a70fc8251de205ac05a89070b6222e401081f7003e005c6f08eb31c3e046a762c1bf1b993ace7788907016602ac742940903353a1604280871d663a147624de18156021400b8087226e0864762857d1bc23ed40b48f6e9bd73bc44838021016a07dc055801701123b846f5906f0afa4242778c16b266a06fc1eb8eef91222154a4288ac9dc33c3c2be8efe9d8b3b147de4ecd9e2a15f478042d185a202d4059831685a33a5c456886d11220bf405980b7015602d41688ecd120e0b84857416b82d63a5c480952f120e3b3605b80b5016602ac168859f0bce3b3276ec62d22d93b36436865711220aa4456430f9e9e155c7ad416b861e05ac386c65f0156005c9ec80708cb717a484c43e9aa56236a0b5c70d1212209448080850112224445682ff104e05ac12a8837051e072410b905882d722b4412828d112224242ea8641010a21540e68f8302d6499a187c65b016a02cc1878885062a22a417f80b5002e00840fb881f03be3c141018ef6861f196c187857d1d9a16ac05a80b300420c540fb881107d23c12766c0b5016600844408315114e0bfc0fb8f049d033a04777465b8cb61c3605a80b30629196e1eb865a87d3005c01081df0112021c17f88a7107e204c0e683e882d705ac890465b90aa240400b80890042021c448882503be073477b83e99dba0bb4778430faa4e0c3c484808b1e6a240479d9409119654b445c834b1e590c3e32d83e9010a02cc00b808900420c3c16e81df1df21c3412a93cb1dd11c360428ecd01123c3c118944f101a083478a430f8ae602d401081f51e0e005ca9280891e1e080c18792491f390c3e0448f0f034e021c77080851d9a02d405982310e1a0c3aa93d5271d2e2404a97c5ab104954b6011801711960db41e9952b908623a279dc901016e02cc01180171e76146442188cb06da236c1a78f2c9e77021c770808b1e7623a4a94c46507b9549e40f80b5002e00840fb8f07040654960ef8ef8aa4716d40e6922ba4564ad2158c029004e0ac2a90c5d72a3f13d42ba50758cfe16d483a551d89d213cc5dd4bc789d213bc5e3551b89de13a460552138bca0d8c909551984ba5006069809685530bfca00943e82030aa408082b4aa2b13bc2ba5377a6ee14caa75c2ff2767529ca1f53878bb61c829b0d3b30b3907ae0d1820103d53de617f89dc9007194c6d4931685d7200c175814300de397a525c9b9162a07245254e6fa70e4d8454c497d8c2e0aca496d4eb00c9200e0378dbe88eb47ac3c142eb80de36fc17580d7035111c6324864b1916286c0e68b0285d701bc17581331a110bae17586470c96116e4c1810d12790bae03786490c8e192c4be8931238a24dc49a847708e211d4251892d08b6193c27e850f1266200c49c92b51ef239bc3e8878b12520bac265497d80de25f4086864b122a52344a6497d8c92192c4be445b8d2a1874345862309365454299443f887e52e2194c329002b116c00a5517821a30da897d12f297154561da8e82aa27032c9c955118602331aa80c1910a2614da4c3c6470c96261c61f514d8baa4532663c653198d47ee0868c8e989331248fd8c38a73f1924325836a9bcb3234256897e9313127c253898899e31a2c34984450bfe10b41e2444b8d2a1a2c349844a93233bec2ff444b88921d346788d0a80df5404037844b0946540432488eb021a26ec40185a7137923ae08689b0889701bca808647021a2702037d501089616ac2da85b71bca01bc47588038c3a18841c1859b0c46126c217818d0b421a2c34985f12a22200a475c6471322041c592406faa0216ac2da85b71bca191ca89939f0d161a4c2ff93cd0bde01bc4755513aa0216ac2da85b71bca191c222844d11d64e7e0868b2491d7188430e83830b361684093812511d537963238987821a2bca47cc5f10c0123ae2f882d08897540432486470896128c475444baa021924323844b11d70434590444baa021924325849f0b5e129c47588f91f5e540425385af0c921a2c323864b0d260e0c738898d1bca261c2258513227d23e634a86490d16191c32588f9070639c44c3853291f319243258fae91d719243258faf0c46187424d818d0c4223ac226842111f24e7c4c3c6490c8e192c2248e7091f31924310861d100602fc2d088f89007192c05f82d1024e)) (q (ReplayFast.packedGroup 6 0x93c04288e70536032c475cde30bf237c417d8de90d4e47646ea48e78536239c0618d93254e345a473c8e711d6364c6d58cff848621ec662c6490c9630ee029836c938b014408d48eb849e364a473c8e7053608a447549019aae23f6024811a91e30faca6748eb806a191c6c98db5254e0e9468b87e70db61b3c03281311069239e02a829b11c6364c6d592a7048600d443d8d990bf2370c1378d171b5601bc47392c11b620fcc2e38c3091cf17e46e18229088a4b0441c8db102ea10541f980e8917b192432388bd18ae281c2da8c4e91c701bc2fc86490c421874325829b06ca0ed42cd828b03ee489c6f68df11bb6371c1398209234d0a2e324864b00360a2a46fc27304124d1241cc6490d2e0a742f18cc91c06021441c48d993fe127c50148d58a36111c3df8e5691a303b432388d505d2234472d48d591a2047c32391ca91a30bac09088cd8c8e0ba46ad47bf81961efa45fc2eb1ab522f645e85790afa3a6245ece110aee380245dc1491a060bac66c48b78c8e0b8467748b38c8e01940338131041e493a458c3f11b61112e225819a915723ac4ff484584da054a037c06f108a22ac7418e75073639f2455c38b115319243258364914f36546c7825c908b01bc1c586210c3a191c14d88450bf2229c1708e4d273e44ac00d8e6a908b01bc422838b0c92192c1b28e7a914f0a6c4538119025a0cb2453c06f0716192432583651d0501be03783a911430eac75c406f914234240378e95071e3ae2450c647072222841708e4f00de33ba450c3a707223a3c08c8845053601bc67f832d0246221632382e919dd21ee014801d1b5d01be1c5829d00ea010c023887b110a35840378e7c910b0a6c1c58845053a01d4021887b074e3abc03a8017065a05fc6dc487b9ad20bac75c4845908a0e8c1d08eb8909301349cf48458716192432583651d060eb473e48418262065441ac2e91b4520c64189065210a08047914831906208241018ef49063414c1078f02905f30ec0868aee9043064429a481b832214da40cd2112849205e10182091df9203e17f83011665059e28c8167017d1b1e745880f0d8e3a0240ac0db2929204e1808f10902326bc4cd89f4901f3a2c106820f04063c02406c6450ce11b2632f93f28a3f3fec28f431b808e01d211cc10d25ae460a0cfc4f309ea31820cbc017004222ca08cc19f0636065c08c881f10264cd40df880f102a204208cc119033e0c6c0cb85b9101a222c364863f10e622149b38877068e0d742eb857b0d4208e2406c31b033e065c40688170bae22644618841054a4cd40df84df0e4649940ac9450902f22ac4819335109e06fc40ac159258d20360cf819702321b2418d863f101a240c99a8ec5109d203605a80b3062a065c08c85b90d9218fc3f092650f1215d43f9831b033e193c0ac880d102a22a444a949d113d2056045808705fe0bd435585c7202d203688989c511320bfc17a85c70d55202e2eb93a8863704642d78821032e20541e985d70d9218fc33a41dd88ba49f20cfc119063616d44078119063616d40448821015602d40cf829f0042005c0ee880d032e022c04281cf1f0a0f4c45f46c98972381a0cfc19f1015100631f9120833f0464114831b0b6a065c25c863f002e00840ef94bb051a381c41088110baa067a18dc8a71102212440d80170042077c0cb808501120bfca1e883104aa0a340ac94a7063508e643c8db328ed067e17f9120832f007c00b81970236046442188191086065c07f8845117a381c08c863f11ce175c0cf81bf2629067e2f0884302324cd424688e306ba1b220cbc0b30156067c0cb84010335065e0cb819f016602ac682819a832f22f40cf8845023218fc4668197047220bc41a8ced102d08e608680b30156178c0cd88a12466128c458874d051a08e443d4817812248b20cfc19f0232205c40cc8df0b6a206240bc19f108a046440b88b71a0a2ed446e84a9116122de04280871a19205e08c863f11ce381c45b88cc8d9316b4458419f8232210c45d88d1102e213c662819f0b86171c41f863f0d9223f245bc10d1201205e45b8119010e210c45d863f102e0434982890128c623c240bc119102e16bc46a48b78232210c31f9335037e22dc45d8cc5033e24042e1810d1b9a21e245bc119108622ec46c9305259623c425184f71a1622da47ec64f0d560bfc41d48d191fa067c66288430232170c2e38e8d11a216d440b4e8d8116021ca7b87f308ca0f7427e8ec09bd704348fb48fd823223f42da88209b3f118c8bc91089017202c08c4d0d9b3e3f0245dc4f309ea22ea0cfc08b010a021c0cf8ffe9203240466280b7016a171c2e18fc70ade45bc15c81bf266a17ca480c08b010a021c0cf8fb091eb13ec68648c790f621dc1e9888a917f046445f85b5102922e631f93989167076499a4835918e20d4541480b914e16d440941979166233427388ba82d73a348dc4119816602ac0b58e9711ea0fa445c88e9032e202c42188db09422404421801f002e0462480c1051f8122e625c8e9707d205ac47a80b7016602ac042801f002e021c0cb85190a023df4801816902263f0a448c35d0f890fa6093807a82cf19e405b80b30116021c0b3416b8d66232c1f4816a8803021ca3143e989e2139c1f4416b9202224441b88cb121205ac043838328c622e447483d30bae215432280912672) (q (ReplayFast.packedGroup 6 0x2402192c8eb1ece081c7b188e71ec246a47ad8325073615f4132874f1e9e068c3b34b499ece046413e80d70bf23d844738f5d085a0a525a3c42d01ae022414182948e8704642be85791eba1d0c7b44b35a3a2019a524c0dd1e99261e06c80be92f70204136923c92cf050c7ab49258e3a34e2491c57d1ecd24067a98f4f1eaa0954115820d134906060c093ca91e3032c03348e781ae0dc421988e7077a01e4475c14d1ead239e02391371ead238e066844091bf0e547b148d5859e3d5a2f6c26f0bd923461db831a919b02047cf48bf840e3d9a1bac585083248dc93c837500261b823eac1191ecd000e2bc800311bd141e6af8f4c801b141c2204003800600343ea48bd810610249a248ab91563d5a45dcf6307363d9a45bcf57028a22ce76388b1873a3d8a455cf4d057e050c07a8f4b02ee3d648da8d708f6b3d9c1018f4f0f6a3d5a453c495110b1a9c7b2487b828a3d5a1bdc585064a10641bd484999fa528a420d3b91a4e4e8a41cc8391e620e648754839871a0e4c7a0482f989a259c9e184af095225ea407c6ab0c9e32d23f2c4a7095a322a3d7cc15093e300a3d3d21918411dbe3b08b47060e2e5a3b0c30105fe2cd236ecb4906020bfc59b46c3a7c21b0c17f880f06024ed2361d41d093e2d141838b948c7b10343df459780de4d8a238c49f021a2b7a225cc09021a2b9221ec925298d105620a8103020a292220ac923021a247a1efcff91f710f6e6b98fde84eb09d47f483f31ec109d61fb83eb1ebd0866065876111e101be0378219110a337445d806f19de086610c864704ea0ba40a68d5305f70bac6dc42759cb622fc10cc8d10c960a7410c94d5028e368a122c8bf1cb506a61c09480830f192410e4183910a049c45b406f8c8e01bca2582e080df0a746d181a90262368c0378085030600cc14e829b052a05fc72d840711aa066a091c01b012d01be0378d290246343c1758d3e8247191c9728d1680df048c065806f030600cc0c380650d9a1b6446882291b7a1f9c1f88275030e01bc11481230196060c01980650d9a1b643f38dbd11a21a5431187e5116209146d542758d2a188c7268e53048b0cd42cb4187853a191c09882e9108205fc6d141238c8e192c091813105d2045c361412380de178c34b8183037e097404486470c960a7409182e905f6045c466412380de060c468864b0452048c07f813b023601440c380c31b7a36d427a8dab1b7e1924323864b041e155c6c88a39143a26ec22492cd0c9218f423889b9145a155c2aa92ac830f1924323864b1a7634c46a3820f0aae364450e8a391376112427993051459048e037805511a20a6c0918d651a1e17e403e80c329ce35b43658d530f5e359c20d81871a9e05e436f827523b235720c3c7af030e4832091c06f0bc61a5c0c181bf04ba0224323829d048a0bec17081230bf201bc2f18697030606fc12e80890c42187414e829b065a166c45383db088a380a1edc6210c3a166c32588bd105e3b0c74a85851c190bee6948e5f02d21dbc6d18d7b02fa112a122cdb50fca395a0c1c06f0306032c12283db048621ec324882711ce0a6c17d83df0262105436e8d3127261b542e4843d080e10346be8d428dbb091467f83da882b19243258c3b0262032c69883eb272634dc36591c323d6352c950840f0f4e34ca17dc183048a0f6c121887b0c92209c473805b11a2192c14e829b0452331417d83f722ca35840b48d811d06474ca64876e85f7032c38286dd0b9210f42038294830709141ed824310f619243258c3b0305086e0618dbc830719241ed8827048a239c14d806f0306086c69d85f91a96106c17d8d42843701bc0c180a111a2239c1ed88ab048a090c43d82291b7a212410d85f90f5e1054755841b1d45105620a83f31d0d086e73d83f31d39060e12283db11ce086c69d85f90c42351c32488270c3a0a6c0c1832d0b36363c45e84451071060e6a58181030634b43538d42843723441ed88ab0452030c10d8dbc9157191c325813105d23564361c8cd0266396a10dc24507b6090c43d8649104e015414d821b1a76348469885f9010200d46a38d4b258209bc69b832707be04c403286cb23d61b7c6978175065a34ca1efc64705d234a210dc24507b6090c43d88e711a2191c14e8229109222ac1f98e7b1c3a17e4743821b02620ba4726421b8b8e09bc017807d00aa0194365925b0d861b7c3d7821b1cfe004c28583de915700bc03e80550c963a7471185f91d4e3aac13788ab0262019436586df22ca05d46b1819b08921dba455c64705d2394a424c6950c46165e1f193d307ce02ec0af84d687b709144738697053a0a6c2f1822904ba346c04480c300de165c0988dbd07b6378c4718dd907e6377c20e829487b7091468d806f0186165c09882291b7a0fdc1ed8dd88b2f191c92743db848a178c34b825d0112239c02d829d053622a46788294848b093c47588ab048a0e2c1d288491bb1091645588eb1a12093c1228dcb01020214473805511a2192c14d88fd1aae00c4480801b009a37641ed842d1df6165c6f689a11bd2371c4598175081a09ac8df43db9b9637c4950840f1bbe0c9c1ed4901853a025a455c8eb0866093c02d88d10c960a746ed83991bda253c1e089010edf192432589871f5e16d445543db87d623c42e3876f1bba0f6a475c24f010a239c14d88ea9a13) (ReplayFast.packedGroup 6 0x7ac1928ec7001a01747a88205085610947b341eb83ce3d741928ec7001a01747a88205004a10ac6888d0f03d604bc15d8493092a3d8c7b2840d0836104c7b08f691ebe3d9c3ea833b24360ecc1418f5303de47d43658b470fe200b47ad908926a244aa0f5cf5702863d320f3c1eb064a3b1c006882900ba3d4413282051246079c7b341eb88223d7c0f58f61064a3b1c215921b1162003402e8f5104ca0c9476382051052469c7b48f67050615f47a98f9d0e1247d497a86cb06ee00245a341eb801a01747a88265064a3b1c10288290732102c49186b6801b3d540068f66834f171c2f6415d84fe4ae412e40a3873223c2006c0a3001a046421585790afa3da47ae827d04b102960f58033166900361928ec7001a08241078f511e9e3d5c16792b8801b0034051cf5100bb00940528f4c801b01747b48119064a3b1c2158273001a02fc0ae827b1eb2229c7ae841903cd003613983251d8e02f420380a303ce3d7400681a71ea64b9c0d18f4e83cf0e7c35b40a3864a3b1c012842b0146079c3ae8131239e07b4097405d82320c94763842b013e09f47b080bf11ce101c2168429085e3d747af8f652516020c3ae9237239e0174185888700663d3c6c782991ea10c2e1928ec70412083c7a88d8f1e9d01762158119013e3d841928ec708523d7c2168f5d25164bd436a875d239e48dc041842f1eca101c1d888e704fa0a647a8859506160174032430b864a3b1c0128d111a1e00d40198f5b1e9e4ae40d682d712490a661928ec70856361c2dd93971eb10a16023807084e300cc06080671e9a082c06e8f5484db08141328829004a10ac367927900d60a64003421f905211020f3cf4d12ce04644148f5511ce3d84215805b02ba0cb47ae839f018224047b4857706163d341878025025e454c332849b088618d42cd896c82bb3b1c4148f5504fa09e413b8f691ea23d4c2bc82091f3a1c2497a815d1eba0e7c1bc415d90523d5413e815d1ed1028e21580c111ce3d8408c88291eaa24047b4832d017e3d7420e80a306563d7a051c39f1a5d027e070890080bb04c49e58f4c800f08145a3800703cd009613680e3004e03d47a5807f04e2027c0128f6904fa0a2414182871eaa3d647a98f5110520bb402b805d1eba12547b291c31ebe1a3420991e080bb09c40128f69050e3d4402e82831ea6069c1368019015e09f47aa80a3124607a2051c2050c363b1a02ec271004a3da41438f5100ae03d47a582891eb20a0c7a982ed04fa3d54414809f017a01fc13680e3004e1c0c93c91f3191648f2012c271004a3d5413b82791ea63d44051870300ba15cc7ce87b511d63b1a02ec0a30e0609c40128f5504f23d4402b80f51e9609ec7ac82771ea60bb40d3809f00fe09b461d92f1043e3d742c286e10f6a3d5c763805d1e9a050c4aa421f84e200947aa815d84f6229c7ac40a381ea3d2c13880251eaa09ec7ac82771ea60bb413c8f51034e027c05e826d01c6009c92391f3043e05742e38c4c804b03e407b80251a22343c0518f51050a3d742cc812b03f10a160518f5110520a1476383751eae03d47a580f701f209b401282cf115607e21bac2111ecd0a1613880af0032186a051c8bf1052028c7b2841b0f32027c1428f6707663d8a142c8bd1ecd028e61d88290f32027c02b80f51e9601fc136923d092a3d744588374813f09c405e80af01ea3d2c136801f013e05e40bb8f651e9a3d643cb80a31b060a147b48ec71eaa3d4410284951eba22c48d34271885609c47ac812b062d09c607a8f4b01c600941bd84c70de609c421784290a0e3d92138c4c70de60dec44280f51e9609c47a880f901ee007c0128d111a1e23542b985931eba3d9c4c388b302ee09b4071802705da2334645c15d0822313625c93bf1ebd261e215820704123d544c38ec691ab17cc1bd45079ebe1a3417688b2898f0dec44280f51e9605dc1388f5100ae01fc136801f0856131c20380bf189a3d94283840b11a9141e1bd80f51e9605dc03f826d04e23d4402b8885098e007c21584070a0e02fa626c40d0a0d221600f842b0182239c05f84231ec10dee00f842b1ed20dec06088e7017e3d8421088849167089c7a9437b9ed203d47a5817704e23d4402b807f04da30ec91e92370242229c7ae837b06f23d6c1c59489116530ee20d84191eca235624a8f5c84e3235413845998b22166431d48ab9a1e34445a48f69083215cc03f8f67073e22ac91d4271804a07d2136c27104c200941138f5304da46ec7ac4b498b1e51e2138cf5104e23d64130842b0629238e97c88e28c7b147431e400d8af209cc10481e90e1217240064b47840a52c2480c27d251d02960528f5691d708247b348e781961e6245ec20904e6000a43dc6990c1120a6064879880c703240314799864a3b1a3a1c3b31ecd186e43d8070885705fc7a64425823202fc6a68261050a09ec7a98f511eaa069c3a181e90e12186c3cc85c725423d7a006c2730412101c215841f084a3d947b08f5f0762032c00688bc8ecf032c6d645bb873e08242be8828864b028c7a6430f81ba0a52051c30f11aa028a187cf511ece035c3b38f69064a3d5447580a900f201c47a7838b008e080c187432591d60c947ae8f67040e035c03c874f07160edc7a7830f861e16ea3b3cf511ece035c5a48f55064a3d745a388eb00f21d3c1db830f2712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afa5a3c2e110312c8e2eb82588c0f0bfc3a842b19646176c2eb869d0d2e1a243488b350a1e145429d8dc9092e0f8c5a38607226a0b241584b4784b232c465e88eb19252c8e59a851516452cd634e853b19952c9ea31850f24d92c8e232869d086220749d384e2963f0bfc94b4b19959e2efc5e888eb17b92c4631686250c6618e4a4c4b098c6e18b43198639037651c2583c4bd097d2c060878111005522ae27d88aa83bb192c0ee423b8bb208ea57ec5b529192bc6040950e82df13bc0b74ae3840a3622196c66106592b4e09e94d6957f030ca734a9d805e53ea524c6612995277e27c8cce937f1174a81405d81be017408c91dd24b2390a4c8c0d5129d2626733867922c6003a4c3c64b225125fe2f1946492cf1ac46b74955885e330249dc64517bd1bde32286f6924b19e468c49238a924e82480c4e5153923c6156938291d713cc98248e78b6649da46fc1db03be06bca85419b8176066a46ac0d1129d22fe31f8645162522ee1da877e9167013c8c848b18226045c0289368909f031479348398506303a144c28910720e741ca838f1e5d0a26144884f07520e8479b484fa1ce0ebc7964289851243a240bceb1218d1f5619992008f6f13b41a7849f1a0d09663368b1915c63a5c593825924d22afc56988bb0c3750fc961861a84b319b458c82590a022c442328e97164e1f543db84a9093e2bc4584931b09f22c8c44885a7163d096674b8259164d1ede57187b715c63a5c5938e5d1d2e2c9c571866d163212b449d8127157e48d466347d589fa0966327866d16323a5c593863f116222cc254849f15e22c2457e87d50cc209645918b1f0b4e52823eac7d512763a5c59388b30cda2c642548af1093e2c2422e88b7117e233455f881708ba192c74b8b27137e213c59194bd1c49213e74b8b27109e0e0ca4e8121163e35e488d85b50bce29ca466ce9705c122fe3ea88bb824e24ea45bc11106be10d2459c66d163252a466b47d58cda2c645719323095a1f54291c4ad19ae42ec3ec85e70d4a180c2198522916319b42778b18910f128475448858706198422e849a8fbb18fc901405d884601723eac28d24a919b63598b27110a221c49d866d15e21f5435a87dd09462c24455c127114f1d0c6824887910e19b457884af0fb9221e3598b26910b19b457884fb09ee2c2457e8b1109460d2487b86a10fb2335a336c4490faa1ad433686990a6519b674b86b508921f5429984f7162213ec58485350e9a17fc97780dd164e193c29a884f0cda24ec41080bf110710b4414c14107890de63258378902f19e494d8d5115a6056458847dfa58650fa3eec64f15c646043ed86c1287e2b4a3eacafd0d662c9c27e850f1622139c56981590aee0bfc57147b785fe2b4a144c28921e91ed608684f302d91c66387812e8483024427a871904811e662a782268f2f429412a475d932218223abc53b28c51d0e15e85368e770ac419e470381da1eda2c5c5e70b151bce32f93d88dc30c4481542c1a3120b0236fc6530d6f18fc95e468d839a157632285710afe187c35e897d0ab904de02a81368c571a7424480ff100d186e2568cd68beb1b04a1f45ed868e03fc97145cd812a16722ddc1db03be178c97b45998df60b822cac5f70be9164e31b82af055a38d47524577a33a1fcc39b878b19d20bca25ec15f02ca062425e45078a0e15dc5084585815e1f7a2bbcd8d0a0e0d245024507a28a36321aac355020a043449c435592fe040c58340a18eae1b341b980a100c9083e107855700d23a841aa42f18b9a1cec17844e3a2623722263cced225905f6077817d2309110e0cc903488574f0431d442589c614046c584ca883310a4732437b893e220a03bc04500ed0d0e1a183e686f31ad44ef43778c8a44821bac375211641b41008f4886eb205c785820f20ad0cee348869d2a010cb62a683850b350bb685b909305da404a192c02722490c2e082810316010a664c48de4851320e41d28f3884e3177c983423f8bbe024427a823e84db179424342598c5218ac673421fa30e463a0f6d14b273907ae10b94fe83d346a4054860883cf13cc2778c8e812b18dc31482da80d710340bd86de80bb0a246bf402581de4612009c095003a4b02006c1ad1b1e076c9f19366801302bc0fa4007835a2492001c00314923d8c1928ec70e86001c7ae84951eca3d8c1928ec71eaa01747a88003018209b43b880091ec2103428e84408013000c06f8f4c800f3d5402e8f5104ca0c947638205000e1b2c8f591f51176248c0f4801306ed001e1928ec71eaa01747a8820500060304012842b000e04bc09888b700d5001e1928ec71eaa01747a882050006030405580251a22343c15d8665000e3d942488f63073a09c4033806b1e9e00d412c81b3124a3d6a003c265064a3b1c1028003082e3d346af88df0146001c00487dd0e11000e0018f6103d6079c7ae805d1ea200341928ec7092a3d8c7b283af0a3a09b43b8821e800707ac0f38f5d001a01747a88265064a3b1c102882900aa10ac20f80031ece046405f82831ea602040f6923d119a1b3c2b987f122563d6a0f6c00303ce3d7420f842b1ece046405f82891eb212540bd8f64800701740f38f5d001a3da40f68f5903d63d4413283251d8e081441484951ec63d940bd8f670766000a12cc025085604c409782c91ead07b60f38f5d083e) (ReplayFast.packedGroup 6 0x304a10fc21f17222b6c4ae815902062c9a10fc21f1292129c3598b9c843f1154272815909961e348b786b31a1e129ca49892a8397128c2248be88383049c125813103ce13f4031825105c207045948ac3172654745c8847d0cae191415184550e46442c3c4856d09921aa42e28b9a8383146c0e08aaf1686094c5a041c18cce0c1c10f8bff113a2b6c44d89ef096613a40ac87850d92499c22c8457039607042b4421f860e161c56e810d043d161e279815908aa1b22128c4fd0d22144c18891c7226a09445ce8b91094611245c6425184a2304c5ff8b4315ba0c1c0868f1684a313a40ac900b283a0c1c22a8aaf0996043467d878c84971a4428982510d3a14f40c981e70496161c0a184dc8d9345eca714253821a094a2c3cb9d15ca304c6048b4d02b21ed4661929888fb2ca4a528ac28497092c348869b227d094634881e709fa1b24128847c8a1b0564274857688fb2e745728c130896094e0ac8b2684a31a74348853d0a2614440c9824b017e1a4434d92ee8497046441f8871248a227a031c47d024e018a071cad5021a2f12031c47d00c6079c35980e2845f05ac0a4caad021a2cba071c69106760c4434e853d0a6613f48e3869b01c608bc5948ac3173a0a8c32981490ea108be0b58b3b0c9e42ec99e925481c7038ca5680e30c0e0bfc5be81592031038e0718b4d155e193c3a882a50293382407f810d1a0a5072071c0e3029234141838d2308963f6a071c3072169018e23e812708fa079c19d91c700c64044348859880c711f434e869100c614dc071814321461a4423e869d00c614dc0a18127057a05441288d9681c711f407180e5824e0c42071c47d0d3a1a4403185370a36079c07194b3049603940a18141219e099c0bb8f2100aa032486b81a580fe1314209822e81cb4394871909702f21314209850d0b0e2bc48a18f2881c711f4093869101c61a74031853702a20af46cb40e388fa1a4434e8063028614da031ccb500c63e6423e87fd0a5a018c0ad814f024223f2031ccb50a5a1444289807f0ffa11f409881e7198201540728f7b1f8252cc125825304a223f44c8904b204a408481480e3208606940198d4100c503960f380e50062049c24a807b062201fc823903f02ee3dec02a94b30496094c128899101aa02fc130904b204a40848149043064e10440d280c923bd330623e852d028a3baa65ac52d08fa40d4046852d02a204fc6864979a2d227123fec47d0d3a1a44455852d0e2240d223ec47d0b0b34144df915e88fb079c08b8cb50a26144424a847d1fca3f0402c91c71f6608a42c2852d032a450c4d083151fde030406e8ed70ffa000c2058fcd005e05dc1338b9501d233047f5447da38e045c4bc8585134211f418a87fc92f331dc1858159238e4002185c30b12f20434499447d98ee0bfc23e810319b911f656e892b08fa2b6a63bcc77129a24a2660c3f71cca3f825cac3f1172932d634e86910a6e05fc58f4c77820604145644b95881203a2593c4e902da1be437a916f0f12479a58fd4f9032a14da443c13900c228aa315c31d0e8e1d2439287d319a1116e22d810502062c2a0f3c75703cd14565938d048563083433541e78d3a119429d84d71d2e0ac428a81e7110e32d46608ac10c562cea443cc1b173a2b9432284ef0ade45bc931881c83cf1a7423284d71d2e0ac490581e70ade45bc4438d0f1739221e1588e9709fa482c0f386910d362c7c44394331729221e1588e9709fa2c7c90581e70aea1fcc8dc879b0d221a6c4438c771676349e093895898ef482c0f382ff172b4f542f381e724161c9c63b9120963f482c0f3856f22de323c58d949317ad1fbe8b78d0e8a2b1fbc31f869d08ca14ec26b85170a2a13f4158948709de349a3f7cb1f15be2e54152869d0a760ac43f78deb18011fbe5ca846509ae13f440e80ff196a2b7c1528b45056a0c1c3f78722963f34a4277869d08ca14ec26b84fd163e34a427a8bb09a5318fc34e84650a76135c28b851509fa0ac4a438d278aea1fcc76085e719fd346675f92d528b9345e046828d04a9344668782ff28ae5142687c44b25522b92684c4ef1761341e17e94e299ff1a4434d8cfe98f727bc0e68c02966b040ca1f895c93f327dc99b89f8905f2eb424f8bb0856320bc59a85170a2a0ac4232869d290e1a4434d853b024e12546648dc90c1211341f194e5003a01c41e1482f8562049c63d8b350a1e1a444178e9705d120be0cc9135105e40d267fccc90c0133f660285e9180d33c666b844a99db1f7c66b4ce7a2e21ed266ec10d12b9253608681031299333e6678258843f087c9544ccf821a2f0a662c2a305fa4fba158c2b118f61a746628b3f17e62b645c782a3021a0c1c15a8723221649948c7929909fa4b22662c2b118f633145af8ab3165a04344034cc5966a330627e816a99172f6430d8c1c98f7119434e8cc5103a138c07f86910f8a0d5c37d8c8b0562330463d8bb3198f17545db4c7b8562331c63d880717f131ee95486bd0fb60ac423285d5256e4f4c98d8c7a998f2bec2ea8258998b322c34e936f08ca138c58394e107d932d640e81271969330657f8bb9100e2ff2645c69d26d20d6c66093651915330640e8cb581da22c2645c465290e31365808d0098770ff40b942b185622cd428a84650d3a521c28b8cc90d22344c29d8dc9151253947524bdfa95e)) (q (ReplayFast.packedGroup 6 0x3fc561810d1a022e42072c06303ce36dc15d80ff0d3a0394680847118022ffca0e833a81cb079c6db80e5021a2b740ac810a86771404286410b8ca6460495987d081cb018c0f38db70d3a0392077c69d271d039607f865323021f643528d011802234c5ff406383ce08a403180e501de1acc26484cb0b8236dc08542698e6a538a085c0ff1a0a482c17e86910d3a0c4422d833b238e171458988511616195c08584e902b2161c23b929909fa142c28490150d7e1cdc29983e113221fe42bf8747202e3db4a0c831f07ea031413480e88b8b222ca7545c18992039426586b303ce17044038b1302b24a6439e86770f09170607284c91b6e132a2bbc5af1b0915b64c8879689971a4434e80ef099615b427e87428adb03940b584c88997039426483010d66132c077831105c23f3a265c0e500c61acc26481e701fe3414a8e920b0602195c07184cb25261aaa265c3010d221a6c2f384cb09fa4bb474944cb8e5a171434e86910a66179c224844719fe15b440d894c89931acc07780e500c6079c26584c901fe34140a444c981ca03bc0f380630d66132c5568b3b0d221a743278b3109d2216434d85c10a6615dc264884d0d56179c224844719fe2cac40d85b9095e243a264c1e701de018c07286b309962cc4348869d0d362ab459d85c10992142c284853309d21c7c45c83210e8e1d2439287d305724ad40df85550ec2123476984d90ea344ac91f471f96761c7c3ed92b50892204c2dc89c28e3f2ab459d8b3109d21ae435e817305721c7c3e892b5041a270a38fc85700720c0c11480c501d22ab4322952116711326274857709923b022bbc7f90aee1c7a264c5e709921d1c92b44c98c8a13a437187250f1615d40b982b50c3213241fa8b2c8b83039407781e700c61acc2658aad16762cc4274869d0d3613f42898511252e15dc76085e710b233fa2bbc6450fe61fd439287790aea1f4c15a82b9256a18640df85550ec212347698347166e11fc2d68b2f11222caa265c2ff0aee13f42e0875117be2df42748159099651723a8c2ff0b8203fc68286c88b832adc2868ac08aef15dc07f8d050b821b260868b6d0cdb0564a7545c181fe341434e86910a662b0455a84a308922ac22bbc2ff100e2adc56084e902b244b431f864f0dea131c88592650d560bd42e0866c89971cf435f86a30ff249c426540ef8aee1ff407780e505fe1b242278447025a049c41f8751017d20fe0598195107d22ae0f985f128211ff6364844f137e34143ba80ff12b91d462f88cfe8d9315dc348869d0a6613f41eb80ef01ca079c3fe903d01de039434e86910a6613f42bb83d703ce1ff4a1f87470e8a1c9439b910b1d7e222c68845778d2215dc227869b0d3a049c0968b1f115614f22bbc12702561b2468286910d3a018c0968b1f09fa14ec07780e503ce0654685895f1cda1acc3fe845b0ea20bfc68c857702663b6a2bbc9750aee24ca4afc12702561b2468286910d3a04b458f84fd01de03940f382ff12ba0d5432a86ad0fe61cdc3c58751061613a4674945092bb03bc0728127025a1a740ca8691163e13f429d81e7024e04ac36482ff0ffa137416682ca915702ac3ae489b862a09ec940488b82b232240868b12909b0c7496192b4907f005c00f80b502360c546e2424b8496123a3fec2ff100e0c743a387450dc6442c8ce8785a25a2c4a3a8c159061503be35980ee8d93045c4df81128b8b222c2eb88768b0b176c5dc40ef824e03ba2b6cac909462b1226dccd30ad109462eb8bb281df0ba407741cb979e2b545ee8be309d217549fa40ef825a049c2c286910d3a049c58f851103ce471c114811718ee3eb40778ed500aa072c29e8fd3032a032c8d780d101ba3f3c0018fcb02ee099c0178b9524ba3f420e5cc77022e14b47dc40ef822e31dc93a8fb881cb1a2407280ef0396136c34b81e70d66341407f89bf04a20ad439186bd24ca1f6c2e28fb70ad9171695a8b9c89b70a8415182a50b8909460e580ef01ca1a2426d825105420a8c2e2ce51165109460f380e509b6341407f80ef06720ad48c18723221609445cb85db171d136e0f380e51a0a03fc34486970d6603bc0e589bf25521c8c93284db0adb304c0ac94a327c215a6a1081270225136e0728d0501fe079c0778339054a4aa439586770e46442c8c18251096616d42ed89ec896744b4606445988b2115a23ec5d517dd11662da85b917d9115e9b889f484a304640e586910d121a5c34e80e50d663ddc68289bf0d3622449b284d906b600ac580824d09b601dca1082e903ba1d0c0fc84fd103227e20e5c0ef01ca1acc682825103950ce627484f517e9094607f811910e2466c45641cb84a20392077c1e715ba2b0c0ac84e90d221a2434b80e50d662b9441f8d05137e09440e5811301de50841718311109a2aba128cf771a0a26fc34e833922c203b46858cd306d1072e45584fd0aee0c1c0938aae83831a5c34493350a8e0d6ca0a88b281cb1acc0e58b9103ce2ffc0ac806303821a7434885370a6630242248be7095e257419d91c7024e050c072941d2015072e35981e700c607040e5825108ae2e74572844b225a1be48b7949288af128c5c68ad704a705640868ce684a3070434e869125e5092e66981d70919087e9b293da83971a7434885330d66072c60941c180c6079c27e81c1043e257c5ff84a70d66) (q (ReplayFast.packedGroup 6 0x16b42d98bd31da62f4201cc063001600e45d842138c7e3dc2046c06301ca04e400581e7178e2ef4919869b011a00e4417408d8c7e15d42b787d122de1dec15c8239261e06fc1a3848d17a100e62eb8bd48017079c0318bc70272039401c808d0016127c109922f165d084e046803903ce039409c8063178e002c24f86910d36084c5e0865113ba13242d787d10fae3eec90f87250ce6185c14682b903fe162c30042138072079c072813900c62f1c046800b093e21e4a1a866708e22774a918b18811b00e40f38063178e04e407292cd172100e60f38063178e04e4072869d0d2e1a2401c808d04263cf459442138d3a05c20e9c2e91f7105c622e812702db34042188051029304ac089408d90e2117425684a91a0210c44a48b8d068e22441ab8b8f172e2c042ed92af26be2e644788b288073079c0318bc702720394046800b80160c8492a87470c263a22005c6910d360a3401c800b05721cac3528ebb0a49002e907862b04ce155410681492302184c15a872b0cee1a940b68173179646842928177081a0fec427800b03a505263e887d90dc61c943528173054e14941fd81d2807318ac133920f045219bc9c887d10fb21b8c352816d02e6468429281770072031420683fb10ea03a2046c1e700c62f1c09c869d09520234439814911220a3443b88810bb622e2046c69d1a0212a40b8810f00c61174218805103ce2f1c09c80e50c7e1a5c344808d051a489419087470e921c943e982b505720a843098575130e19ac2aa821311222ecc5ec95210992279a109c0510675023634e8d01095205c4087845d0862014409c80e50c7e1a5c344808d063a1d1c3a487250fa637cc15a82b90c263784335855504260cee59584db174d084e448812724f505c622e84311a0201448af414983ce018c5e3869d0112021408c887304aa22440df88771102176c2ae408d88ba1a7421883471a02079c0318bc702720394093814902e602341098661102622440b8876f26be395459b4213821e1a5c344941f11662c040dd825482e31a7409388910ede176c66341498df24e348b787d31be60ad415c8b2b0c262244335855524f504e6072863f00c6079c34e86970d124dec09c8149159a2b0c565883b02e22b2422e8d01021e10c41a3821309522b144488357158e2b3c58085db255e15d42bf8ad10e8e1ae4330832102e622cc0dd8d168427084c90a81271559084e093946882e3127c3ce88d28293018c0f3937b01ca18fc0a48b0d02b20cec581845504261bd43bb87e102e211fc1fe8af88427079c031813902922b7c586815924ca341c109433b80c6079c0a48b0d02b22b7c09c869d0d2e1a24680810f02220cec1f787310e8e1f441fa856915720aac95889b887eb211c6698d79162a4adc58b43ef8e6e538c109433b85fa084e0938ab8829304e40f3814915ba049c6db8ab68293018c0f3937b01ca056431f912d098e1bd435c86770f121e8c3a5943f0a02133429083ef15b104e603181e701ca04e44948933126a24ac0ac8213207504e60318139159a12b40a48ac28273018c0f380e502722b7c586912d042719dc3a5943e8273018c0f3937b01ca04dc30d8adc826f12b431f8159225a131c37c86f50d721f4c376878924ca1e8c8c0866f026e04e48d085250c22184c1d880cb0a0613fc26782f305ee020c1f788448217035c02f41058aee2bbc2dc89bc81cb03bc0f380e502160414185410b80c6084c07780e50676042c56d861b12610416031821301de039419d810b0cce471408283f512550cee58181051269039609380ef00c6079c109810b01ca2ae455a8ab7093e11540ac84248563005ca78421381fe1a7468082b100c6079c109951b02160a9407286670c7e04346008bff113e2d040ac833b093a11c44f78c050b5e194433587d10e6e1e2ca6283e185ee142466f433b8216084c03181e72a3604346008bff06760f840ac85011b1613321f0c61102b20a9431f84c1180e2a4c17b85c31c250cee109810d0216079c5ff815900c63004a8d833b0fa20f82284c5c3180d0f863338cf086771e2c6e842b1821a03bc109810b18062bf44f7421383ce03fc085869d1a0204341098a1902b23de49d9421383ce03fc085869d1a020434109866d15fa320a109c10d03ce018c34e80ff07c2340454680e50c7e0cec2ba87d1042614245b742138d36042c0f380630d3a03fc6808a8d067638a40df8ed30c7e15d43e8810d05ba084c0ac8c850ca20ac450c450b837e5212284c063119e286c2388c8d099319442d7866a86771324086869d01fe3404085833b0e6e1d1c0938b348993079c34e80ff1a02042c07286c88677043434e80ff1a02042c03181e70992175c62e8c5b05fe0cea265c2ff10991326643815928b911c634b86890d364d9471d854728450fd6280860687c30f84676810a87c31a7407f8d010216018c0f383e12a2e128c640815907ea528c39c87d3143616e495a43f585fe042a1f0c69d01fe34040f3810b093e12a43368c3484270b74714857f170a0a340df86b904260954046816e821703fc34e8d01021508be08189508293079c0318bc7159a2b2c49485010a3e0a34291410b98ee0394093814881cb018c072822f0216127c0868acc82171a740729269021508be34e80e501fe018c0f38d01177a2eec280869d01ca042c15d822e8217) (ReplayFast.packedGroup 6 0x3e607c94d9008a01c405780fd236103e60228071015e46c400681ad0b22537a006c0f9008a01c405791b1035a093c02280f900e202bc8d8800d035a0464a6c821d0152198c94281872842001a127c54703bd087615783e081fb06b48a481de81f3003408c83b7035a011407c81f522e60a1c127821c81f3077c08f8e34801b01140d681df052e003402280ab00e20a1c09391b2801b0d6414b8287236606b44b4858f001a03f402281871c6a352407c800f28350a5e0228187035a0a5c18f81f7288202d405e950703be1594a114297835a45cc1db804503be093e2b2911a81fb06b407e824f03ea02f49d3424f866a06b418f81f7017a0f8a07ec335008a06b4a21808b2352061c14391b32716422414b400d808a4ae41f781ad03be00346c7831f0b1e093c0c392951b823f147bf900506b2021c71a80fd28350c7e33183ef076e01148a4831f0b361a6431a854d09120db21f7c71b07de052c81c43ef808a06b403880ab01da0f8671a81de863f0c7c022821c863f45241db8e3a85fb03cc8b242f38096077a160c44f0c090ade2ed8b84854f47941d687dc852f10a44b48e6508da2d22000c26501920004a6842698192084414b87f081c715040e680e28497118c886924c8013002403a41fd89ea30b20f3c4f32601072e4e689d5093e272a0b2c5e504964d9471a4139827231e42ef8aa4827317742ed8a86826f1a4434d9335049a1822072c1bf09bd038e2d5855e811b06fc3624063a23a0f4c1ff403980c6002c0f38e9701ca072c01c8bd70d3a023409c80ff026d02366508159011a524a01cc00b03ce3a5c07281cb007204340718155900e2f3a071c03908aa038c0ac81cb021a018c00581e71d2e4dfc32281550e561af433b86a10afe05cc23f83fd177105560e580e302b2002c74b89e900720434237806303ce4dfc6f982b9167606fc0e68b1902aa1de43cd88d30942349a0aac4550d3611fc1a3848c81c7072c01c800b03ce3a5c3da86f90dea45bc3c4890129262f3a01cc0630016079c74b937f03961a740fe80e313d205540cc895905d2040c7dc8165056a460c39586ef00722eac448858517b905961518b3b0256044c02887c482ab1a7468080ff1d2e002c07281cb024e0552071c0e31d2e039400581e703960a941348cab14560a9c4c2812716fa19640f282fd02c90a9e081880684d3072c33680e483fb039400581e71d2e072c644866d17890596160831c81cb002c031869101ca1bec60d40e581ca079c348800b0df6304a072c00b0f1e09a4604869d054e22445f882b717fa10dc1ad836301c62e740ac8c23115a072c0f389fb01ca258c0938d01169a0b84580810f03ca07540b29007201e07f48cf877504a90ade005878f04d2302434e87c4854f002c3c78c21054e176c5fe42a780161e3c1348c0901c6002c611854108ba072c5ce82a500c6079ca8d86450d3a15bc96f935c84d31a4437d846f0016018c0f38b9d02b2505c9e387ef0f19072e74b81ca84a719048a641cb81c6002c34d869103ce018c9bd8ae515aa2c4c0ac81cb16262c6c17f81d10e8e1e6c3f9831f0a420a3421986050bce203a0e5c0630016079c58985011635038e005806303ce1e3c0718b1b16261404005878f01c62b540f38b1302b22b940318b1b039634f40e8c7370f160bcc30c911083972b5417f8ae481c7002c3c780e3173a079c609815900c6306c9bf81cb01df03bc61241cb973a19145c2857b0fc21a8c9fc91bd0b8e3092077c5d717f9038e005878f01c6094c0778155a45e2cea077c1e70f1e002c1298bcf00c62f5c07780e30c8a4dfc344822902aa1cac35e86770d4a15fc0b9913b07f62ee20aacbcf0a022c9c0aa888d08ba191415c82b50c320a844358bdd17c6072c0e885d5060615ec9c687270d4605cc0638b951c6d094e07188068273523c65040ef81c6018c00581e70f1e4dfc34d880717ae2f3c5e280ef0e8e1e6c190828d179e1a4434d8ebb227503be22a86450e4a1de42ba82b908fe0d1c2ac8e3b17b9038e00581e70f1e03bc2e280e2826f3404647411185fa09a2072c10325524fac01cc4ab26f9002e0f38111007204e400580e5026e12a4705838b054a16b42dc89f713e20564348869b08ae3b4c0df824d056e180439185e727f104de0888039001604e40728063233616e44f9411181ca04e4403800a807304e4072800b100e00e409c80e50016018c0f3951b25521cac33b82a5230612cc2ed85d517f500e603181e72a3600e409c800b054a039434e86970d124aa4391926504a6224444a8be902b204dc179895b1a02043c0888cd30ad20c1c59e4253a59a4aa439192650f120a948c18bff02b20f8201cc1390016018c0f3869d00720a9c5f58c0b1122094c600433b8b5e27ca153c03900c604e400580e503ce4aa435e87db054e056462088dd198a2de42388c9d0992288a153c13901ca0a9c00540398272002c072806303ce00e460a8c9b02b20a9e954808d8e464994a2e40398272039403180392a4627ca01cc13901ca002c954872324ca00e42ed806303ce51740ac8c66807304e400582a501ca018c0f38fb70b6a4fec8c1400b8272039431f806303ce1a74344869b178e002c43e808d08ba00e49af91830ade084c59982a122de340421882b9068e01440df82a7174a22445d88bd1255e2f4c0958986854f)))) (q (q (ReplayFast.packedGroup 6 0x13e427143878bde0e1c2cd458f8c9618ec34384888a2f1ad422b44c38c9619e422f863a85af0264a2f41f38c961184a0d40a5824e02920d4d45305e502960528663035211142f783810e72130c2cd41a98a2e0b5c05283830a2e06a4331858f0b22166c0f98119025a124405f87ab01b24f322c8c5170b1e130c052458f814a145c0f98119089a1e3a28bc1a9014a04641c1859f276217c428b80bf089a0e0c08c812b253a35e2261c5910b1e0f1494e91670c0507c634d9452835302941c181f1247e06a20f8c78505ae1e140f880a50f46163c0f984c28f6b00e412e47aba7162d24318c6930d161822261c38302324c6c3118631025a03e426180be8f4702941c192528f0b02941c1923f2761130e226929c88d711ac23683e30fd2130a2e6c4490f3a503a2c6c9af0b6a2b822aac6b50d32149c2ff42db85b61554628442b82063ee2179c25705e6096a06ac5b313c5029606a85e7014a42ec27e8667024e0ba43d1844281ab049c0528cd70fb61b04215832d0eee035433382e908b2066481b831c8a7b199c283c2e9088510ae052812706ca199c17490c10a0e16d42dc896b185a30e43c28aec85b715542eb8c2c814b199c29e87ab014a03542f881270c960fbc17482da87df163c09682d7124a4a3216dd47505b5035606a81f1065a117408c812b005650c434c868f09f2448c2ff40d5892a167a052c53d0f56117432584590cc615cc33382bb0232049c096849b05d204ac1c3838508560fbc2f8858d017e0c549e0941b293250c434c868f09c20294304828d053a2a1445c40a58332030407080db01aa4844a8581db1dca408c80f83b3014910ae33182d705b2164421543ef870e117408c94111af2173405f94310d321a3c3c4829d07dd173605785cd0efe180a3d5c6670f3631242da88d88a7b14f468289bf1eee0da409383248a7b049c29e478d950a15d229ec79b0d6a18fc08c878d0bce17bc2f8896f0f4613f4289850f14b63b0405f87f322161eac3ae86090a7a0a7427093090ae91eae2e985c30fc10b6e33182db092a3b723d1c5f10bde04643c7879d8d6a4554227887b29f11e6e2dc85b3094628723c6c66705d21ad408c878d03e61e6c2898a5b0bfe180c34c85e322ee14f23cdc66705d21e340f986b502324ddc22784470f1f04b405f478d865a1ad408c94110b3e25bc04a8387092a04b41f1937706ca113c03c80bf1a9a17349088507211e42f42e390c48f131a6434786008f0b13c49994777937e0da47bb47618c6a124c9d8474391660fb228bc5130a2e255239ec4f326651ce62f783810b3d1cd627a92a28e53143c990471f8bbe09022e6c66304f609f42e64705992223ac58e46c989ea2d3a2e0c4ef15d5119e23391268b0b13cc27a8c2683a30c1ca45850102b207443f944e589ca115441592a88a130b0c5d58bf116ba314c3208af30a1216142ed8c328a131424917458596ba1b243828c468a2b0d1c7bb450d89f6229a23ec4f309de30da161c6a308fa1cd42868515055636dc5f68beb09de0b0a28ac63f174e2e345d2871f1bc1143639a86a30c7e1ad427d85851b6e2fb42e084fd0a1a14545f445c189f61ad429b853317ca39042ed86c917d116165c68ba702d61ca427e85850b811cd65ab8b2b167a50fc31f8747169e176ca8f471389f614da23ec7130d461cd415587391b6e2f9c27982c388fa18fc16147399b6e2fb239ac63f174e2e845c684f30e531cb438fc5db173d1c4e5ab8b5109e62d3c2ed87dd0b6a271a382cb5d17e205ac08884fd0ddb054489e46c982b213a436446e9821a3eea364c7e124ca4a6232bcb51094e24fa161c6570aea1cc416146a390262cf4409830717191a8627c935e8d132bbc47b8a768ce70d1c07f88c08cb316bc627462b8a861ca2309c45d224d181e40e8c428b8b53f445845c389d213d461445c189d22e8a2d4c4f509de30aa2c5c0af2265161e2c3858b07e20fac7c8458ba17a0fdc7ca45879f2e43341f990be8b0b4dbc4ef45778366489a071cdf901c515a62eb8de08aab176c2ea8c308a9b040c75644b389e20d3c259860f0c221eac88a45238bba175453c45218b6a169c503434187a60d0228fcc3f27fa314a284c10d187d140e573810d184d13fe35a919689b707c4a0344d38dd2525a0ffc1ff19c913360818fba898f13e4425437388160dca260c5d70d6d12ce2ed87b688e3176c35b445789f614ca212c4fb1a15058622f816087ff0ffc2128cbb0b6e315a212c5b10b56314a1ffca0b147216a451e43fd8c6e18b431986390b424f9c997428185022c421fdd31d056a186447643ef8bfe18041f7930a87eb192ca0a848311650fbe05780bd08a24bba1f0c54b035a13621acc3f10e090d067228d1d2815061e7378a4a826f021c903411f994e140465940fd8d0e3402006c3671a021a647698368801301140d6800d00ea002403b80ab015e46c407e81870666047c01540fd808a06b40068075015e46c407e83cf01b6077c0c3856703b21c4c09b946e81fb01140068075015e46c40d680fd00110c7e26984270681024e20483f108764b440494297810201f40418f8c850f178c3a6424f89f610e207cd3dd20a9003600681ad01f2061c0d6804522e607dc08f81df016a334ca6f421d960210d20c3c04503be151ca6f40f9808a01c405791b1001a06b407c858f29bd) (ReplayFast.packedGroup 6 0x143c396879b89d231a224eca850ca613ec9ba879b26990a9e00385b314b22e1c2ec863f16ca13d48f282a7074e12723c9c5b3000e1e4c3298873150a4d4c9ba83a709522c5423e8c6e90e729ac54c884f860212a490a479ba71e4de23c9ca59170e386c5bf449d94b219c45b2447d8c7e19c427a83ad273511ee3cd8007266a06fc427847b093a21cc5f38b5115d227fc43b82a308fa1e4a439c0070b7212a44398a1a893b001c43c8cd70b721f44392887688f71e6c4279335037e001c23d84a3093e21cc003866716ee12748e48a0305461e4c98b847d840e1c8c397916a88f7001c3cd884f266a06fc9b3834710e6001c43a85b908fa193c66b847b0fa2186439282b315ae49a45584875800e21ea439d365266a4d9c02985e10d6a21cc43a487b89e6193c66b847b0fa2186439282b3135e49a44d64879936a3af44e5484f909e1e6a43bcb51262e2ba243aca4906cd21ce95c88f903e921c651889e703a228a2415c82b04ad21ae00389c690b3085c6cf48518d6a18023cdc85110d6001c438879b18722164576487196ae128c5b8486b800e16cc2da89b1138e27fc42cc2db054637aa428c85108b249a442bc007139e16e45ab4851800e16cc2da89b1138e27fc50482a30baa37aa1f0cd9507c10cb622e86490232151c47894210659212e8ff8a830bae29b2196c32d03e70d6c0f9432d8a8e4eb4247906106591ca63f692a10e51203e27a8a0c884700a4211421f8bca087a3a1ca3b1426289c5178a7d143d108e013801d235a179442543e183ee09e412b432d8c92046424786850d321d0a0f9c54706c607ca052c41f08464522003c0a5065a0464003812b02c9001e05285e1000e0cb427f86b508924bbc3a6829f07c2509a196c0070ada0cb23facb0122b110be27d842f0a65161600c83630b0a1ff23d0c4e909ea31aa3c7c9fd0b5e30ba354cc550bb229da2c2d47d0c92046424786350c5e18a43a1456d9a0a26fc29ec12702910cde2ba95210bb22a0a196c0a5000e1ad42f0832d066e161429e85ff0ada0cb405285e10d52075c08c848f0e1f04ac66946a9800e1ad405285e10a7a17fc1968585066e12342b6c75925fa10bc71c453d800e0cb405285850bc21ad422784470a7a18042b6876501d6002c12d456da6ca15b4246453d800e111c08c853d0659161605286b50a8e1e842c2878f1a2516160529367066645242f781190a7b04b466443558c7e16e42d689a70ce2284a196c0a50bc20cb40148354865b02942f08007109e0cdc35a832d0bfe39a497e85111c710cb605280070bc21aa49e2832d06ab00740ec8804865b199c0528007109e1e8496087ed0b0a1aa42b286370bc21ad49e2853d068e04b42278119088e02fc09387610fea18fc38786c7101e16b4257835506591aa6096844f0232111c05f864f014a213c09386b50bc2199c31f848f0c6e15242a592c10f8e14f43f6870f0c02179c2c2923f09fa42ec354896f13024d043f945858b0a13cc2d693468e1f09ec174870e909f4cd48d685470f411e3e2a388ab0cca0e1c08c844f0f1d0cb631f832d0fa2335a425c1191c6a334c247483f99ae47943ec923114fd0cb63bc85750902293a003c32d014a17840938007107e2ed229ec1f712d24e12003c007024e14f414cc2990b5e213c42584ad1229213e24f8916909b0d74409484b991a16bc50d447b99b611ea003c127014a0cb42f08e3b0cc64cd442381190b26199c1748011000d0f862f08e3b06c24cd433181d907c23882423c3b7001239da422ca7f093e293a3d0c5e11d4a1e8426c432d8cce512c19681270ec2066481a84ad095e312a41fc0ed0226013c3fe483b89520e12417d3df233120ae3b2825a9037422472842778cca11742c74221844209dc05790a6902751f408c848f0c6a152c10e480f93fa281c504867514011ff608c848d09b20d8c66947f580ee522424647618ec216bc2dc896c8ec324442d6891a87df152c58041b784f206da1c2c5b90b5a28ba0cdc0b103350cb60529367266a014c2a386630bc2192408c8387024e0cb4a3e845d28924efca0d86832a0e46bc85380730131001e2a386630c9204644359421000e1d82196c6630c920d9c19b8a49065a0e141f7849a8f5738ac94483c68ceb175c1e986748cb7328c65c461b8bb652aa1fcc4f514210aa627b869e84470464111423d8bae4dd2111c5e319921822052c2230bce0294327823d07f216bc60e82a917b10fe611e864f0446179c4f182a913e908f632782230bce02942d385b513ca0aa44fb4223814a148430d844909fe180c2e985e304460a3431f944507f21e1432d85af183a2f6465c823d1541196e4f189f5146a28dc4d282ff0cb50fe631f85a70b6a284c4f289f71476269c11ec2ff25b2448410b8747212a1b941fc823c8c37029409387f50f56196430d85af1915186e4f1861b13e90b7631f869b05ba1ff42d7912118391ff689089f485bb18fc2d385b508f20b744fb47f58b4e16d423c89e51236186c4fb47b7893e1edc73847ef8b4e16d423c849f143d1fa660e85af13e91f962d385b50bb6284a3ebc4f518bd1ede2d78a1c8cb3196451647ab923216bc4c647a3a27a109c271478598ea16bc508469ba6a6169c2da84f5142519662d78cae8b230a642d785a70fca2462290c8e70a42239c32c8a0481ab03544ec44e388be)) (q (ReplayFast.packedGroup 6 0x442c0de819e81cf039c07e801503da07aa11ec7e90b4e16d44fb41eb950a0cdc00a809b000e199c31f82e1020a092c97483470fd2169c0f54105847a04120f6d49f06ba2ed42a58701271107ae31f8a850ade45bc0f6935703d5092e31f8a850ade45bc9b488c101fe07ac2d785a7146e284433a8a2483d707ac2da8df3163907b631f81eb0b6a1e14550865b04e107ae4de8a3511ee269a0dec301249a17a42bc93bb04b1039e333800701fa193c31f80e70d8606f498188450aea15fc1cd87f30d7e07b40f586ab093e0cec23041bd800e039c33380fd0d861004327863f260621142ba92510e8e1fcc27e86ab049606f41aa85af08c24ee46f08a9a88c3305c24f8cfc86ab199c0e587430bd221c2125d2a129ca48fc75241bd8a7654a2073c355260603f400391e51096092c0de85af01ce2d9a1aac433260620fa0dec63f06aa0bbc4e981bd132d10063f786670f6e0ff623c865887f319841c1845d0e0634021e8c6032572167a1e6c5f92652166a1cdc63f0fc2442c333864f23ca1b0c20093190d550e1e27784f516c50e1627992fe866f4d4c2da84f509de283a0f5c1eb14cd092e23187db0d82092c98c940483db2d140f68b4083d72e440f58c06858718fc32791a5052f001c17785b50edd08861c185130b9907b624f91e481fb005494380fc838713cc27a8b5e830f198471040fd81fa061c0e185b509ea2a020e1c4f51339061e0c385b503864d349ce87250e8e4b7427a8bf88387001c0d8c4f516c9061e0c383f90362070c27a89b28387194c27081cf0c5611cc40741b189ea28520c3c00709ea272207eca8501fa041431f8a83030e16d45268aa314d6548415187310e8e1f4418092b0830f001c0828653002a26944ca89a921f20a8c2298deb2306267c081890b26be1a1c0d84105800e29642da899681fb199c00382e1002a18fc04d823d01fa07b42c6828f0602100207ec0070cce0b8400a809b047a04144dd82a3230637ac0818a1d01fa2462082c0070cce0b8400a8105013608f40ed863f11ee09644d9933901221a047c0855708060f241e989b7030e26d40e18220830f127c3f68186847b076c00382970b6a385c11e8b64852f26b44e789c9039e08f60488f80820b04143299374820b041400a42218c7e15d447b87d1121a447c4dc8449084a341438d93cc83fb4a741fe92430e3a0db207ec2a3000e18fc2b7916f056a03fc07e81b08387001c4d9809103621a1c3888d2a8363192c08c845d070622dc1fe8121224d04160ed80070136041400385b51c2e24ec55d4105935a273c4e481cf01223e1a04dc09b0f55039e2ef85d7154d0356287850c802b0354082823d070e035400a85e307360b0c3c784f50386175c0d884fb01cd06c616182a30ca6312c0d8917f0ec1070e06a8a090b5e31520d8d47d26ca04644098363024200aa00ac01509ea08f406a878e802b06c41c3801509f607f411e845901cf18fc2b7935f22de18d49899316802b08f419b85af141208f42d481fd054611641c381b10bc251f419b865108de18fc2ba856f23063864398916f01fe039c22982c5262e20742448435037e00f41f3868f068e38ac63187fd0a96088414b8385002a040c0908920802b18fc2bd8681038600549eb85ce870b040c090896483fb08f419b85af10d506c619b85a7047a0e1c003863f036231445ab82a303fa30b470c867508a61a846214337847a0e1c06a80070c7e2d6462a8a770d520a8c19b85e1185e13d48c180ff020620744b68c4510260f4c1a38270866f29dc5ac8c4f066e1384315423d81aa08f40824355947627444d389e510b227da11ec5ad0b720e1c06a800702320d542f1823d09f60e6c9b2947d0b0a118451d89d114261fd432985d709ea1d842579374847b035441d85ad0b72001c1c28a3b13a2284c277865304790d5606a83cd075a0e9c1aa43cd81aa0f3432985ad0b72035451d89a71426176439a43cd8b5a16e400389d0870f03541e6838727790f3606a8104870f0e1c06a83cd0b5e0b0c50482a31bd6175c4fe43cd870e03540038b5918aa0a8c6f585d7185d0e6e06a8520870f035408280d5277a035400385b90b5a128c90b89d0866f2d643448c4e802b0f4c1e880148587001c4e385af16b109062eb8ae681ab03541c382c2842b034412d40d581aa11ec1619335037e4d9c1a38007042a11f422c85a90735085600384590c7e2d6c529885f10c22cf455886c9169e0cdc327857f0ce209c411f82410fe61af406683d1079a171c10a86ab05720404182897b021215aa24ec4e31039116622c8a710bae29e222cc5d90bbe30c21cdc63f0fc215fc93286bd262e096452281eb15890b0e00380d5058506c62918a750bb2314206ac47b000e127423e847b036212742d980070ede0c442f185b910ae035422c926b073626240058378893b06c424e8387800e4d9423d8547242604642f1947d0056118418893670a8e192c33083872a0e504a309c64b0c250e5e1cb8f1f073e431a24ec5b30b72215c22c884f145911f69b385e128fa4cd408c85470cc234141c383f50622541a153c4f509d22d820d8c2a708f6001c9b385e10a8e4cd43308387274e0c4400781b103b90a9e23d8793054e16cc35a863f150a12741d383ad08fa29343388afa88fb16cc003863f10e611f427a92e914d521ce5fc83010a1a) (q (ReplayFast.packedGroup 6 0x194c33587d10e4a37cc401803d0f9e1cbc15182c5239a18fc2ea854311c235dc0e294f70dbe1f2408084e906510cde15186e885c7194c000863f0cd61f4417182efaa4224ba171c65300020a8c81e8fba8533199c1718199000240e2120c27f00020904a88829885bb19ac3ed86c11c590a66253865305ba2b6a120c29904fe12bc329800109f619ac3e8872505de3414448875701fe170c6f982410dbd0bbe32980010cd61f4439287a50c7e0b067bb8d05068e03fc7228df304c90a6613f84ad094e194c000829905ba2c0a14cc27f095a194c000866b0fa21c9414c82c109c21b7c2eb8df515f10a66256829909c24b4c36f42dd85461332161c5d70fb90b0625684af11222bac9c78df2853312b4329866b0fa21c943d2845d1a0210c407f83471be6391458a423d8fa21c9411e4297839a4c5a143c7d10f4a1454722427f8cce0b9c139c00121b109c62f180af053a2c4412b41c9933620440e48a4283633ddc1a38e45036109be2ec85d714c90996a908afa84ab4d3c2ba424b8bb2175c52a42478bb25452121d45914c108f66fa825884731914a904221893e12ca10cc6b50581083e29083fe8407153c26d41fd89e608e20fac645244507c602a920883c700cc10741dd89ea09c20dec4eb06f506d62748af6834f178c1bc41a389c60f8c05d811d0f45068627984e916d905d6a7b8b7082a70e0c330845d0e062302091c4fb07f104160c393cf267d039e27a879a819b041424f84ad128501b62748c5a807713cc27a8af4802b13cc97d400b87064d942a393d1030d0006073800b037a178c00a800106ba2134062803b01520f1a01dc6090d1e2242000c0e7001600040de85e3002a0bbc01d828d019a1ad427f842f049500ee14386030d36179c161400b802a1114224800101ce0464005828d1992033409481648017005422680070cce0b840058765000245cc22481bd01ce178c114838b0532048c1ae884d03ae066403890271ee63b94811902d007601b2091c63f0d360bbc11e82970e59002e00a8449000206f4005828d018a0336177829705b903161ae93888017039c0058001002a111422681bd01ce178c415825f01d626443e68789087101b613294d08003039c0008667000e0b840de85e3002a526c2b9838b02320a5c18890b300da03142f785f1019a17dc12692a704864ae4664950d1f1e423483b817524ba01f4063805704d642c420483e4819b42cc2f182290ed642840fa81fd019a41dc0d0826504a90316859838b0232180c1e890b905360a74953824325720e0420780bf1f1e423483b817500fa031c1378057117a054c78c83f707e20edc95090e080db039c00580c50be217bc00380e700020c440de85e3002a526c14b866705c2418c72590b30ae6192c091829d0bee543492e90b100da025c12e8b090f320772036d0b30716006c016835f00da4afc4bf90ad02ae20c410c8f18824708a485081f503fa0334106907703420d52062c00701ce000418881bd0bc60054a4d82970cce0b848318603018a001c07380010622199c17081bd0bc60054a4d8297216642e42078603053a15cc08c8123034e025c66490771f1e05d41398203034601f406381e2818b0a6c85c90630bc6526c00d80c5257e42c4950859e80db0d7c03683c68003005400382210001031600d835f044e4afc856908d20ee155c2e38203146d000600380e7062206f42f1801529360a5c33382e1089a15cc114838b214206d43b28f8f018a000434e8247211a098c0f881df034206b483b8255840e1da20f8c35f009e10e2000c7652142178c114882b0b7609fc0228819000106d600380e7062206f42f1801529360a5c33382e1214211342b982290716418c10683370d3a07c419d87750f2e09547c781a1036a031483b835584ca1da219dc01b06be1e5c8db8438866f4284114882b04be09fc0ad8001800241da177c7e50f0a175c51b85af19710a6600383110b5e1b7483b8207214107d613f81f5035a095a0d3c60301ce0a6c2b98229000e09fc0fa802903420f8c14b8311216642c485c908d081e069a110c66107060f320fed0a505e500060008f18837b06f405880af01ce005422680ad04460a7430185f30d0618c40038221000e19841c181fc84434d940fa8186837b001c0de80bb01ce178c00a84450232048c1108667000e0b8405e80bb062e066c17742218d6a13fc89f842d0a6a450c1e24123888a02f42f185ef0e72180c67181f5024605720f5d2d3196106f6073800b0bc600540038119037a059400c81eb04960884003866705ca178c005811902ca00640f5829908850bbe81580070dba16bc1774221802a039c08c81bd03db04840b241eba6ca061c13f92bf1a3d06f607385e3002a07b40de800700160e0c0f582210332001c33382e5052e1b820f6c0e70016178c00a800703da06f632781bd0497112435a92fc837b08f4003840123021f3c885872f049616bc2d381bd139d092e1fe84010e0a16d44de94d3143d07b61c1812503d7178c08c8cc9017e17c488d859f0a9e09fc179419f89e61f5a082c945094e2dba07ed2a129ca0f0a073c01501fa039c08286b50892344c2f093e509fd041607e80e7002a11240cf851709fa026c003866705c208f40b58104833f03f400a80070cce18fc170823d01360414180831d0e8e1d243a2878d0de2) (ReplayFast.packedGroup 6 0x30941e98c12880306cc3f143ffa59e52fa1fec45518110fe627a84e918d90f96070845087bb323c1a78c7287b70a3495d43d1815601ca19dc33b0a3d0f363208740874b2a3c0488c6480db1db438e8550802b0054279806d0fa1028e01980a28737183c16243998bb615fa10cd42704310e5e5f892e916b90e3662c8c3307a6311a1c3c44f0c110e0624c83be86533b94194902c86f732642f48c96869b546412b433b86760d3464a435589e613a4644434d86920d3463c433b86960d34632433789ae0f7434c92c124520f8a154c67905510ca61c9902e85c713a42778c66858b19049414293811602142c388ae84ff1d6437f42759eee0ccc3bb42738cf251b2137c5491cd1099607088ba84bb02444eb4123824628fa129c4c51e7d08f637f877302eb08f40ba83b3074e0eb4797424ba0be119c015424184ea0f6c7ee423d82ea08f41d483a11e8508f679983af21d907b64c08a8f094a249a0eec0bb23a907162188699090d05d60ba81c507460e947a241c59e820eac88141b183623c0a0e1c1090a1106d63b38dad01863e5a0d8d07b073241fa0bad0ef21d60ec4798416f8a621cca0b2c39702c9042640b81091d923c7a0b2cf2321aa0e648644123942e0f4c51541099d3e0e3478d4101a196421c2be90de819b334c40d406daa4201b2035c4f5036900ee22f8101066a12fa005c03b00162d2c00092b50fb61b04a1f8b3880c713bc3ee400b801600ec0e1803b0002018c12587dc80c7000401d800b00d6018c3ee85d715662d3c25194d280c70334031803b00021f742eb886703d901ae12987dc801700ec00580010eae0a9c3ee85d3047a092a031c1230cfe002c01d800100c64ad43e887a5036205d2031c0010076002c09181c31eee0d1ca82400b80760e1c01d800b00c607142eb81a080c7000401d800b23c6175c5af8b6311d62aca005c00100760904005824b0d6e478c308806b01fe20745da88c1068e018c5a784a916c5018e31f806314ae2de41e981dc80d718fc2bd867704262acc9888a4080170004066803b048201ac084800b16c612a45da8b4e8017207431f85d70af61adc00586810c222ed4460834700c62de41e993311015018e31f85d70af61a04254806316a5042607f810f0016175c5b18867095205945a7400b8d6e084c3288ab9157a12a40058ab081d303fc5da406b8452000401d91e30cde175c3e887d90fb62cfc5b1886510c62acc37186a50d82468418e83210a4a13f420689c902f6099c149806b0dae097408480e902de054489e88d316c1097633787d10dc64e447fa8172848300ec1c38122838b2d7c24f8b62824700ec09181a180021f72091c5d50bae2d9201dc1a1024600ec329800104b20a8c7dd80ff021a34146034123807630640918bfb0ca6000412c866b054623ac7dd87d9180e03fc3528bb517de12a49d7412380762fec60f85db09ea090201ec089010a097201dc1c50246194c000863f0d6a09bc33587d10f9e442c01e827304fe13cc01d826514f6200a13fc653000219ac3e887250dbe0b14a528a4684e7194c000866b0f9e442c28684fd237100f632980010cd61f4431f878d04fe00f2137c00105c6000409181c504de341407f865304e61b7a132d52125b631820e2c2650bca194c0e280010cd61f6c36087cf2216048c160c6b5249a4634a02423d847a3dda13fc7250f4a0b02132c653000219ac3e8872504ca00f4194827f0dbe1754a528afa86534d0c36f403d8002067c01e803a85df178c70242658bc6194c000866b0fa2048c7bb8265047b445c11e41c5838a0004171c3850ca61adc2eb8ad9066e2fca16ec5d717f107160918d0501fe3ddc00081c50bca0d6c3ab83e7047909ce27a8f7515b108f601c8379037b0c440074123800209cc09181bd108a4c0c36f41bd8ca6000433587d10e4a11740de84a914fe0b8c36f41bd88ba194c000866b0fa21c9431f82e30f1a1b7c11e8459100606fc0624123834209cc3298001037a4d541398653019a000409182dd09822fda16ec4a90d6e175c5fc889917ca05940878bb482474d543298001024506f633582dd0fa2127ca1481bc85c713849a5934e84e7199c170827284cb1c94329863f103a4da407f83471be635dc13241bd8c7e15d40de84f117ed0b766008bf30bae13b435b42c58002293c35b42998bae297213fc5d709e21b7a11ec001148e1b7a0e2c6530cd61f44392863f038a37cc2ea8d770aea0d1c274936915b9048e2ea86b68203117ca1d913c819b09fc0668101128e12bc25384ad16b62dd45c184fb1eee048c5b48891068e2e249578b868203033408089610343194c00082dc820303343298001047a19aa066c101019a00044a081538bae530a066c10104fe000425784a702a62d0406686570342094e2eb8b5e83431f740d0850f08ca4c6c1628b7282a709fc25684af02020004129815309f6224436482c3169d054e5aa838716c60d742eb81530d6e19445c0425384fe12b425781010002094c7bb83470c7e193c3358d770fa254845b2425396fe2d5414c85d509c2094c35b83470ca2054c5c042c5a56a1f3c88587d1239a17a49869337221e0f2425d87ed25210a665bf8b550baa0fe43e294031701090600086de838b37cc57041018ca6000431f824105320b8c33587d105de194c33587d10e4a08e4a528972807b))))) (q (q (q (ReplayFast.packedGroup 6 0x332210ac535026e208435a853301261a7434c83bd032610b4231803d199202fc141821488c7064c1ecc5fd0e99088e00b801f1196215446d811b021a090209bc6b50a661a643a681370a69024e35a853309ee14d424584d10832024c09bc17f2795024e410853509a2122c8aa86b508ae146c09891d704fa45dc4148229071610b41db8137017e088c00f91650126000c7d28fa71f523b3c20483d8812700dc0498ff102d2406a049c09321fe440479f84630f7d00de01780371db1134624591550d6a475c13e8535077a0f1c21680a9008a44dc0a38137104245dc1118fd7202605a47cd448b8d6a14cc34c874c88c7103420990fc87b300c43df43cb89aa451a189c55914a109cea7a827329e64e045284273947253cc5524029803a09cc18981bd003a009c01483c928860f641e5839106190c4e00e827306221a8c189427380ea02c48da8272856b1c943bc82b488531de439294f709e6145a178c30705e10ad615a861926750f9e003940c87a300048fc4337802e0f4218fc5d7261900ee2f0924107ce1784920865b0076470c30141d583ae0754015403b8a7600ea16fc2df0cbe0ba201dc5e1066e136419b803b0d221a7418f8cca866f1784920863527a6118c19b44279e3241dc10490b6807700ec2fb85e10852543467b808b084e087c236c1291991109e01d85f70bc24904a86827d1d4a0a7c8bb936301b22664029808b0c92271421394490b32053a213d449025d00ee2f092411d4a196c04585ff07c61a3c05e80b1084e00ec26b8cf708da087c14f431f89aa0c7c268848b0cf20dbc12682f88cb7178496246599e561964108820920e5196678982071e09195e62b85e918b10f069508ea50a924b041e041c98392204457081c714d518ae00382928c3739a43e385fe8b9f173c1c883ab1dd107f61a781fc8c23139c33a40e381c63ad2307c6452629174e2488497036506ae20483eb0355173e820839f1dcd01e62f18157098201e2215c0af0f6501664b8842b15e5015602a80591e3917366d482b88b8f001c88745c58232022c044915d1211096e8fe91db04b5170e147871e8b7704ac71a45b58a9216ce095802a8b5b17942a581d5090d085610a882a82c306cc292402582c200948ac45a786ba24121f7c5e1293e2ed4a3e83ee8b1b0cec1b290668b0b190430d456d821a32622b5c10d192d157e0868a208ab3043454745218a42242c0e6891e8aaf040c493454fa2b60ce21b4c369086914960dd834c85c713d41714521839e4fc20e4c5530391141e044808504b502ee05c80bb0be50e6e45982c180524872109c3470abd067e06a81bf270d03560a9801503162bec06a8007002a062c0a982c117f1035600a818b02a62fe406a8c6f16ca23ac62f922f02d603fc280881d18d103560c580150426067c073839b002a062c10980e701aa067a109c153002a062c57d80150316054c5fc801504262d9400382c1a56a1f7c5d9421384264f242e98df30e461c9488587470581084e07f810d1a0a317a0a9c5070a4a054c10980150002062c29042138002002c0c580151a0a1ca407f821282a7054c0c580150bae00042658bda8a4b00040c58015269a12743ee4521a6a61f7228fc00709950e6e093850f0735141e0c58015033e06840c58015033e12742eb8c93021a000495a87d10dc61c943bc8c3b2555136e0cc81d282a700540c5800102a6307a1c2c03905f103e607c946486730d3c23f418b870a136c0058007256a1f6c360818b0fba4ad43ed86c109d20ce4a1f81a3175d062e2ea818a86730ce456c8b8f26ae466a1c2c4db0016001c2838385256a1f6c36084f3287e2eb228bc10d0572156495545078016001c95a87d10fba136c283851709961de43928ac71de62eb228bd2b50fa21c942ac84cb158e47c45d6450797e62b649228b8e89d7024471744e3800e1f7226dc00b000e09b224ecb2315f511f60ad894f077d084e0738212807713e401d41c183824d9a20ad29f29dd06960bc81a4846f19fc11b432d8cc20cb20f1c3ab03c50e6e27c85c510390a6615182a513850a4e1cd86b684db176ca61421d81b6429a084c1090525005699a80148127031c04940f9809211f200ac21d01f20054062800b024e05b44008687093a4e2210ec0150ada002a0c5cbfb287e2eda07cc0150016199c2b681270a0d026e22e821c812b2f0c2eb8bac802b0054a35800b0cce049c17480390bca25fc042815b00220254136809b01f1025601c83e1012a062ca1c91db04ad03e6324826d009a03e204dc271129d005600a9303000213ac98184e323c500562f086490a4251ac26d80010cce0054221809b27560ba420a4015802a0a6428b40158a3e18fc337801523c9148617c847a8a3f19fc27145178c9e18fc33580150d6d13ae32788450d6d138e52784cd148d136e093800a882b045ca3084151fad127609580cd86c60d6c06641a3893a20749b48335034505b622e816c899b043442e91e90cd1130606c825e8977334c63144b38bca097a201c4f50805128e0c480be81ab1ad406a44a18cca18ec166800e88fb0d343e680af044d11ee35a82a8853311642518a4e8487090ca2c829888f313dc26b447389ea3422233ca33123a128451041b98372334c05a81f688c71a3c544446197720f4c5e744438bc21d3221ccc79194e0f4c65e442f97fa) (ReplayFast.packedGroup 6 0x44c079843081bb0fc489740d7a04605fc098806703290306413839a8147103c20690871df6420a033d023016202b405789a101ba3e2483880671f92028c06080d182d2401a051c0a30db602b405780b113423e2406b8f0301a20bf483f87e706b241e4732907c8147019c7e480ad015e02c44d08f8901ae3c0c19d86cf157e04cc840406781ae037406880a3210605f480381791032019c05680af016226847c4807d01ae3c0c01780dd20e20bf483f80a32106103419d81b504ce098c83b828120dd034605180670c720bf483f80fb200e135c34c869d01a23e240b490231f92035c06e907101e2013c0288e7920a6097c83c823307ee2672078c06701f6401c0688f8902d23f2407880a3227a046a07dc06701f602b40af40c180ce18b431c80af1bf608a411680c081470bf483f80a308160ce2060c41520dd028e051806705aa46d2051c33b05fa41fc05880af015641dc0688f892046035c6be8f0320e2099c84080a302ee401c24a907b01822afc36591eb06e652e419183cb20f9030609987eb1f91028e781802f20e201f419d80c115c636b2033c2d72102019c17e907f014641e410d91190671086e1c780ab0162019c05790231afa41c41a08f030676086a051c38f015602c403380af204635f483883411e060cec051821b843608a4119822d20a6303c83740a3871e02ac0588067015e408c6be83411e06420417e907f1bf637f40998fc901da125c24a84910e3a22cc051907a871f019c17e907f07e20fdc83e8eb720f1028e838905301464b847fa406780ce0bf483f8349a106147484040a39e0639e405190528683035c811406780ce0b5e7c480d181a2408a033c2fd20fe420c206833b018202c405780ab2046035c1878f0320e200bc16b88e300cd0b5e16b8f0286770bf483f9081075a421219cc49520f50c7e10d8ff5045208b4829883920dd0bf606f902285af2b8c83842a99ad635a434f427f838e416a12ec25d0fb508ee11d8def0e2d09be975865884bb1b0496e40998dfa0262120c2d7001d085610a8be0847b1b0435c832107b605ca0bac175147a308c554828f06422aa459281c718460a3c3a386e504ba31f210acb25184617d432282150afe31f42eb8cbe842b13846118b25100e03fc680856a82eb50b40ba41d78c860fea0bac17503ae325c5928be10bce0854391945a842b442c93294a302a20564655913d09fa1aba0ebcb2517c2524c3919265294605440ac9463195505d62f186b50c022f840378c23051a4b643a3817519561cdc0ac945d164905d635a85e300720aa209bd46d0d3d042e68285ed1eed024e18089c6806f05d40eb85350d6a14cc09b80d50d32115c977879d006e024c08580bf085a085417e91a28217007c08c91651fe5024e33384571042045c1748fd4806f1ad429984f726e604dc0498001006d024e35a85330d3208f40ba81370126042c9b3826f091d042e35a853309c20b6c0d040378a6a1ad422b853309ee024c09b80d502161d540ba81d7047a146c01b813b022d00de0018fe304823fb47f88ed9006e3f9c6148c3107aa44643df423d82ea075c29a86b50a6604dc06a87550126042c27b84570a3625e4029841906ce000c199821500023f9c7f68ff11db200dc20583f10f7e129c613421580023fca0bac5350d6a024c09b80d50216115c0ba8053047905d60498535026e0354085817483af1ad422b8533012604dc28181d70002175c27087dc826f1acc09b41d784b2043461e419384fe05d209bc137037e024c35a853309ee138422b81d70aa60cec10a831f18da064c632431f842a1ad422b809303ae154c19d920b026e06fc29984f709c20ce408685db1912134c18f43398bb61df41a083390c2a1eb42b04341a64e0c7e6ba8c98842b075c09b81bf0d6a14cc27b84e108ae2c4c57f8b0b063e11542a7825883af04dc04986b50a6613dc22b8535042a2c845898aff16162bcc22a8349063e38cc0eb8a50863f2bfc35a84571616024c57983490a6613dc58984552416138412c85d707a6202c2bd81690d02100a10ac6b508ae482c09b81bf012614cc27b84e1042a0ef41a3936707b20c7c2b5810d18ca19d42b6431f826e06fc04986b50a66138422b8535074a1ad422b853309ee024c1de83d9068e4d9c09b838f18ae0d043de8c3318b20f4c18f438f8d6a115c29984f701260ef41ec834726ce04dc2f3834918fa0d043c087b110d20e3c1d38c7f0a8a19542c443d9991231b41a48c46877b04dc04986b50a6613dc2708457077a3224623810d06821e0424084a5130a049c5be922f18250ef635a8457026e024c2998535077a0434225920b09c231942b685d728661cb21dec1bf09c20d043c09477074b30fc15c872b0cee05cc1d281d783ae042c11e4341837e3f6210ac33b194e32540c9c455021a47ba09bc0930d6a14cc27b84e108ae04dc359833b03262c846538c9508aa043423f87810d7244b45ee41938d6a115c2998093026e1acc0c9833b09ee179c10a89c116262bfc2db834104b1085635a84570a66024c09b86b303260cec27b82150b6e07342c64215944228ac08684e513d1064e5798c53141630cc61f85db039a4c7a09bc6b5012614cc34c9335271213643ac923e81271ad42998535026e064c34c83d90a6a1ad4299821511aa04dc41080930d3a1a6401e825f1106)) (q (ReplayFast.packedGroup 6 0x6b403885730706041402a80a3010e0224042808b02323e6c791909321a2432480980c329d2104491b82d9216e05dc4bd40a38c9201c42a3801f035a04140048011284238d49b34071803e45cc8d880b5035a16ec752801f22e646c405a81ad1b1e16d4093812b0096013c05c80af088606740af83de803f00249c48c63266a0d8400f8071014620c409581b8814701c400f800901460b3c36340a3803e3a5c00a9335042a318c3178635001219240db80a3016a02dc48485f30bd20dd2051cc6300e24e241b0870e80e3002400f8c630a964cd40fc88cd1061019e08681d6803f3a5c00a800927124cd42f0836100ce26ac631882519a601c42268445025233244a7801e80e300e441283c506fe4bf4038846d0c0501c62fb80eb04ad019e00a8e97142e031451084f10c86318c51f9335042a14fc2f48a170bae0b1c10b89e8804f506c731401f807212ca004c009002a3a5c324938918c64cd406283610c6a18bc314801f19a604ac09080ed297a0b9403880d908b6417422184671fa9007e00485e1002a3a5c044801f010a04643da8067106e0514a3040098012061c0518027019702d405b85f2818f046404582e100164344474890907a6232a013c0a30012061ca138027008a334c75283b70012061c74b8071024e0b8418880a98016027a051c0270012061c0228e970146334c10f8ea507760edc30180d901521f04093800b05c2027a051c04501560fa4038409f842a4f8404f40a1a9820402013c649004e15942b38e970242055c3a781e90d06508417380ed01ea0f7a04fd0af216d009e0908026807f4f8481540278012027c0958027030e011474b80710162036c1f181570016085401f8587142e07945b5409f82563a5c09082e480cf123426c8361050a02ac6694065815e09f49b04041a046019403390790142027c1da907f0082046c83e406581ae00fc781809f0716028c7e480310142019c83c83b520fe032c03286d50b920104a67907c80cf027c1c580a31f9200fc781803100ce1b340be406781463f24840847701ae00fc781804120fa0c9c04f8031071642140f1905300ce16041a883f30eca3e2204fc0c720fe028420f90850232028c7e4803f1e0600c4811804120fa020c06b806702fe125408a82952106098420980d120ee05ec079809f20e2206406481f081e741dc84186a7210d0346050841f210a046401f90230082019c1848e3f1b06389c40c8a08818f42140518fc9007e3c0c01880a1008241f406b840901960ec403286d50b9212541a48440807f02840a39081018e41fc020907d01463f2406b9079007e0c9c1d083eb08ee0d443a98583210a000425a40c781420ee4811804101463f240a091391cda1fb47c4923901a1028683d9023008241f40518fc901ae028483f80c722723c0c0d88031019603ea063d02302fe019c28d9141014241fc020907d20f6104478181b1018d028683d9023008241f40518fc901ae028428d852d0a5e4204841813302a6050478180f3073a3e24a5c89910eb641e42c18d4482a7010483e80a31f92061468087ed200e13141854133a046019c0bf812703290286811804120fa41ec19580a31f92035c03391391e0600c484080f3073a3e24a5c80a113221d6c2c090790b0652d423b84b50eca054a063d023008241f40518fc901ae00c406580c700ca41e436a85c90876046e1f888d51f1104561d990808083046c7c48115008205e208ac1ab2106046c7c4908107923c0c08a8169019241fc83892a123ae41ec1ce80a31f92035c4c880d520f211dc0998e72835706ac00e93d28357046c7c4817980ce025a0b4cf030196045208dd0230792450c08d908302d240248034169814605a47e4414780ce234208dcf0301860456840907d01463f24781803101ae045431e907e822b028c7e48f030062035c033841d022a11441c580650d9647aca72908120f239cc950907a822b107478193a70a3642040518fc90062035c83c83a908ee24b207dc43f00c9037668983cf18c5031ea8992f90355028e05181b501ba3ddc07680a320f2420408a8f030752031a06ec0a320f242040da851b01ae1b442c18f77022a3c0c1d484b7014606d47bb80ed22ca0352063c0d702f1028e051848501da2712051c0c720fe028c83d908123523c0c1ce80c720fe46a478189911f12014406b8abf0da2160c06e846f01da046a06ed081036a146c06b84b0818f028c83d80c701ba10cc0a383c529210376840839508160cd492f907d01ba1dc407d81b50a36032c140821b08750376840839505a1031e83d9081072a102c0da851b00ce098c19a907d129e3e2406380dc84c7120c237907b21020e5421981b50a36035c258878323d652e483e81c10a1e451a0e0d1a30a69028e05182d51e05028e051907f01da2714241912b0cc201440da8dfd0faa1ad41b782630381028e1408f89005e42040da851b01ae028c1f8907d22c61efc206850f2105028e06b9081075e2afc36a85c90d9a1b6406181b50a3610ec2078409210e41f4045831f20e2028c81142d580a2019c1db80748503019c3e6417d9e06035c0348abf02f9098e08c908484370fc47c441b5a046019c09d94da82fb3e2440c91d7106105e655f88fd1f1103ee07d8f02828f1c6c811413388ea12d207dc147204503ce1ce832b08223a6c55f40f1822e) (q (ReplayFast.packedGroup 6 0x2f5c5d289e10b7204dc07a8bd30ca219a43e88bd504722ec207ace9717ae2e944f085b9026e19bc3e88725159a3a5c5eb81330a8e00540df80f50cc62e944f085b905660a842618bc702832ec41618bd481eb3a5c5eb8ba513c216e409b81331666194c33487d10e4a03d400a413782362e942578951024e199c09441158fa204542d14133974a2f4456689e11762176c1a585b7039a158c30f864108e615c2094c00b17ad046e74b8bd6822b07344f040f5837e4c5c56640f19d2a0e4c74140d980020852065d049208a0e4c77640bf994e073451540998a860f32013ce97004d015e8c982df09b9009e49e8057004e24e202bc259127a002c49585e900ad01d61ae84fb11ea013c078405d82022b947428ad4804317d42bf40198c921784010847b00321ad407a87ed0072111c7fe4037a87220aa010c6b30032008429a80370d6a00640108712806f0064010803700ba01d404c811708b602fc22d81171f8102fe02f92391f8613147d540998bc24b1403a805d0042006435a8713022e116c7df407580ba000417480192071017e4c28c89094a311a02ec5e100ba01c401080370d6a007402f4071a88e136202ec0370bc21ad401080190a6e13ec343805d0c9201c424786b306ce25e40a782e105a60b2438e4071806e1ad401085e10a92017e2a3861b247d017601b80210032178432486b500ba13649c4862f0c6e18a402387130f95017601b85e10d6a0f3c0228609089e01d201bc0210892178401b40238bb20682010c5110042008c02f85e10d6a4edc02e92fc80cb4f84165405f8bc2192402f862f070a14aa02fc44f0042008c22493b70bc2192426c805f04820be4295405d8a22144c2f086b50a8e198402e8a5b0be20194300405d8cc24d9c2a393350a26178435a913f0c12036403893cd23563414a3e83f48047144428985e10d6a33241c385110a26332401c85e10c921ad405f882b00ba0a0c2938604804302649db84fd0bc2192400b8023010a02ac08c86b3019601d4010803904820de4295836714e6088a010c6b31c0e005c010819703b2005448388cb1212215445686450229032e2f084ff089200249e680ca8133046c2f385e10d6a18042f381290156005c03a802309fa178432486b50132513c01c85550d3d046e2f386b50bc217fc08d81330c92111c29385fb031a332417c4133a76e178435a800f0f52063c44d41298bc213fa08dc5e70bc22142080c5e904b1017601c81371a9a20aa00cc0190bc2192435a805d0a5a14a43ae86090bfe022ca3d8595049a513a02ec5e1006e4b141c285e10c921ad4298810100ba51ec30040378d6a00dc2ff410588c22f8a00cc6b50bc233cc00c40fb8f8e44ac07d40198bc21ad400c85ff020a006401b410580324cd42f086b5020a032c3ae410580321ad408240fb867e121a00cc5e101f61fb400c40fba5825394012c549090d00662f080fb023606442248025230a006440240b595fe02d4589411b81f6005499a81750bc21924094875f02362bfc58982590c220f4c66683850a6104a6297852d088e11ac23c411b8d6a14bc08d8c250252049c5c54129a45e03fc680856c8237191429681750a8a17a408d8c1317fa10bc2eb85cb024e1ee45a6850d07fa1bda08dc5e907f2045409393ff16d504562f486550bae18448d282ff179d03ee07d93350bc214b426c8751271103ee35a80fb020b17842ff40fb81f64cd405d93ca820319242f0847b0d6a111c297813681f71ad42f08601266a178410c80bb032903d627b850f0a7103ce0df80d481d7192493f40a18142010206bce17135a265c0e789ce81a746d43e040d181a6519a061c4f3099902e60df862a816b184412c40a383ca0102013c00b0002199c49582e9004e4cd483289370a42178c95a87db0d82015c2f3820312520bfc96c90b7051a50e40d4402784b206fc01389370baa150c1e840278cce00041748e5f1cc2002c49587ff004e179c02bc0571251009e9b380530a8e22ac33182030b3616740ec8333004e11a40ea4071a6ce4cd42a386270482211c8d480dc80d318d42b283ec80ab015435886fb00ab323c02a800a80af0bfc2e34055991e300400384cb1779012e6f08a32805b176410b82ab05e1000e02a8187003e002474b864907160aec09580110082015c0258071000e108c10a857d0172030c4e080b51f163b2c7c981ef014647d401586cb005a013c0348bb50006041c51040c380e201540208e97030e001c10a857d0af2015c0048011003e192440c82091e3a3c9405185bb0bf20f1a05cc12b003e015c038842303aa06bc11240b580aa0024038800700820aec2a9838b016a3c340f787090bd616fa05ac071000e154c1c58e1e8147199424981b280e3012c02a8041057600241c58f23014602d47cd80712125012e0048011003e015c09586650c92012c669821f03b206cc24983c5285e0f0a05ac0a300123c8c00f80570aa60e2c0d782490b763e6c861835307824342051c12d024e0154004881900ae04ac2c98719030240e2038c7631539015e093800900aa061c038804101120464849826b1e4602147cd80c3010e404c04590d100ae3a5c05180a10b8a457424a880921b2437425681a4814702dc05a8055030e17ca038c08b023243440428f9b0112207c481881922ba17e446183f121a9015600f80090716) (ReplayFast.packedGroup 6 0x34140269185005649840cd80488057003417088c1001e538422e800d00223414026812f0eda0ac402c882f0b1644e4187804700560da202cc00f1182538440e918507bd0136092818502fe0b9c1ef404980160192008c00d009a1f3405691d5009a01648db815b001e0034008936b00570ccc0b2850880230034026805902b6043c00887cd236e0124042800f007211743258f7708624da434c915700d2126c0b0873b005501a624c81c280b3003409f82e6809b056c042800f001a2304a70876d1322013401583330dfe1422023c03908ba0074a18809b0d32481201ed2f704bd003e01c800f034e00f201fc7ed0a1e539495081c0807b011c02c803d001a0b9c0cc8311007d0166006800a808f00f4006865d12cd00f6007803908ba192c45b803d0f8a23049b486990d1e043c02380590a0e01b404d85ad00e6097c03491b70f9a1984068407391be03040ad91b7070101b634c803906fa0694160825f236e033c23e405d904a028c436405988ba22dca00803d0f8a1a64006803902ba017402c838311824da4023800b1d2e0b8410a8587142e028c5b5405d80b20e0c01e88c101fe1f1434793691eee00341dc86fb0536002c17081fb018e08541f7926f07fe03d49f08311016a109c14c4059807a230409e83c2808f1d7c8b1925d077e02c4053403d834601b488b805d00b200f41ae834708ba22dc007800d0072192c02381bb0bc60d32023c2e301aa193432e8661008d01b6682845d116e4584212405d86ae0d7401c805d05de313202ec05908ba22dc01c8699069a1a64a328227015e253a02cc00f06ba117445b864b0f0e198432e864d0346445c006803d06ba0d1c00583f9008f08541ff926f27c20b8402e90b1024610e40718104807b0034188400f801a19e434387c5222e06f2006c45d0cca02cc001800d024e003c31787070b1d003e006864b0006049c007866508ba15da007c8c1009e0522006c127001a003c00180b30cca00e422e864b1a0206ac46082770d321a1c1af812b007a184c0d8400d801e230403680b3001e34140b6845d0c9601cc3438d3503320354006804705d240d402c903907663b92039c45d001e1222036c0390166003c682800302da199422e864b0bc601b41f6868700ee39440d88073003a0cfc9ef816f035e032a03bc0cd00f101b6007800302da02cc036820f00ed01b6332864b00da3942066c4c701aa16a462c838d0cae2c1203bc03908ba1a14343830d07da011c0d74073801e000c0598665007211743258e5100da0fb40398699067a06c2039c0b31ca2003c00186650072117432583ed05121a640d7801d0361003e2f1800e80d3068407c400f8072052400d804928c9000e001816d2895000e00180b3001e39442a4854b08ba03ac2f2816d0072049c095806909f613e41a180730b6603340ea83e100ee042402481a8821300e4059800f1ca2049c095806909f601cc06688c080e7179400b80ab016e0cdc01e892308a21594084406981661174007812b1ca2179401c807307da01a401e80cc80e704ac0938113009e0452007c687112218bc9098679016611742189117001e11743258127036a00448d78072836b18bc250416d824e05b4332870c8363154420081a180361492059c6370166537405982af055a18cc332803908ba192c460843101821a6407c40f5842a4dfc8c180b4816703d415682af016602140158633019a0b0401c8271012d02ce15786330bc6068474b80cd1086049c05941a1855a00e44bf80f503bd02ce15786330072033405982e904b6068207ac2ad0072014c07a41af9cda130403941ab86ae23020d4c0d503320ba4020902d203e3b948188f7304020fcc50b404b809627ea0bec17d023506962a48344834304640458089010e0bb446390d0803f1c2c00f419f8332116c7dc40cf819e0efa0cbc55714a1061e0c3832503ba0e220c3c187022d06562708431260506460f592d30bb631c20c7ce312241061e22e8702830315fc1e686bd12f905f626f805482f309640008ede80c705e44a9895900320154031895682f325640008027033e252a0bbc6530fa605d6000866a82d3150414b81cd0b5637fa031c00100c6175c06a894b004e06fc6cd40638002018a0afc64506ee38a42bf828d037e1afc3ca825682a717540d0414f9d2e02e648e8001123a02e433f8027029e2464079872081733a5c48e814f1232244c2ed800b017203520a7ce97123a005400081bf123a009c6cd890e8197173c0654141871607b209bc4ef046608d499540298cf200a4a394093941603cc4d88a0b0126366c4ec40939416001c4e393170e4a1d1c505800713d6024c18e89ea8253006403c4111837e08f203ccba715da01e45f682ff0a9a25ac3798b5717da0444917815901fe181c7d7407998a6142400380f31b3501de03b80788237096457c85d70252046c58d4129a64a04dc09485af137104de74b8b1b256a1f6c3608adf287e0152094ce971635046e9a781a0822b01449c4405580aa3a5c09440558236001c02a930302810156566919517ae04dc02a8bd1022a051e00392b480ab01548ca8bd7000e2b34a4e80c517a606fc32885cc826f2b3402a887d026e2f441f7822e826f46545eb8007159a067c5d840f5809a25fa02ac11b01ea4c0c02a9435000213345664133837e005207acacd1d2e)))) (q (q (ReplayFast.packedGroup 6 0x19fc05680790016051c3e8809304b202d4a7b8ae8816b0a1c0a34093814e02b40498078815b006402ec5a9014e017431f80ad028e1f4422c8574815b002c053405d814e02b403c863f00ba051c3e887250aea02d42eb8015173e039457340b584b22ea4059c13309bd02b6053863f0016051c3e887d3015a15bc29185d504b210a40068c3c815b029c2e08093a0ea024a033c4f300cd029e5798c3309ea2eac3228c590bae15fc2fa8bf081470b7460f408381aa06fc0a387d10f4a020c0bc849c810703540df81470fa21c9400384df057202b404140978206046a04ad0ff220e131480e4091812219f433d82bb00ba27041708a51051e391c069818e81230aec02e89c104b202449a48a50812300649ad408d803228cc4ea89c1245e05ac07f80630a02207451540718e4a137c12a40378cce0026004801900ba18fc00680948013017400c80370cf6029c0068008806f00649ac805d0bca00e4006920b014e15fc0518b9d178a0434088931e8013025c0778037054a0bfc004808d266900de5f185d71771002610a865505fe002414692d91d221d1c1bd87252925002601c93650bca00dc00480710122180a004c03926ca00642f280b3015e10ac415800904dd02ce11381f71056036c32c40a380324c0c2f280a2814f046c12c8ae515fe2b5417f8568812b4c0c0008147002a1f440df87250aea05f404a82590bae2b1c2658ad8812b000426f82b9199e02542eb849f0105028e6eb844b013f0bfc01c815e80e34d942f280af053a089c3b580a280bb4d942f2807106220b840fc80410016085402e803927c2027c85b80b30af242e4852842d1992095c85081bf040e029a038c2e100164d942f286490a8e4d9c99a8661290601c418893e12a0e42dca0f811903aa03dc12540b3817608542bc90b8815b175c66740a793aa27049fb89fa814751544154037a35e00da04bca170bae28fa048c82b214a006c04b803c80fb073c03e408b9d2e30240458c0513de13243e887251722028c0df80150122300a051c4df15b502460e68ada81170f5c56d8c090116006460189ef15fa2e42045cc0715b64c0c5c8808b1c52175c5f9408b95b606fc99a8c7a8113046c65b8a9f04760152042c5e109b200641e7821d01b9020e0618bac8103192c0d981e122fa10d2017c02f1b5901fe01791c080fb17742ae4077993e23ac6434073821a48aa034c1070569004e009823104663852009cdcb045a373a002c40d0836001488280050836436c039904e800b00140348413080e004c8558077213a0224141807d01be412a03ec295209501de114822d04563e8ca84906a80e7037c3dd4013882e104c950822921e242a40098fa1046608b483488392135004e1148012800b104c20b840d21ea001424990fb0932434c8268eaf00e6396431d4073859203dc15f406d8ae600042de40698bf2103420990fb011609f4203830f209901963308e7680c7157c4e040598842128a013c963132601a44c785d500c601644c280270c8a13a42b7877b00ca25da034c977132601644c283d300320664174803b2061018e013864512ee249c05c81c70b85016602c806280cb07f4008898280b324744bb802705fe0a94420892705d201942ed898f0032016408b819e80b30bfc02c4065804e0bfc1528841124e01a427880650c96260a034c0270c8a0082032c5e309da262c01c847a80b30034015831105ce066481540498c861e7a023caff01222942017c04900b2231403487d10dce00bc03288d6805f012402c88c50bb6011c000807f01021e9439b802f068e156c30b82f7111100be3c5806d120a00ba036c059118a01fc041845308be239427384ce805f012402c88c5008e002c000802f11de20cc110806c80b30124023800101e60162036c00d11ad0126023800b0092051c3e886e311f600645e588ee8093011c00580490f721f4c0a34049808e0124005806d0f2201fc0408073028e1f4439b82f510fd01ce023800b0a8e4cd445580470002020c04091ed0076427a036c08301021742034c0470c9e05d40234065810601f42ed88b480b33b7c68e88e08093011c02488a300322294005800704da225a024c89709ea011c032882d0092227424f92a51079012602380d5037e01243e8883d00b212a4007889280b3011c75e805880cb011c06a81bf112e18fc040823e80931cdc02440598cde001c42d404d8c820e62023c0470d621bec023c04d11e62f2c37a9265008e223a026c853003223fc03f8081111e232427a82b6809321bc654883c808f32a4429402f81e6002c003940d0bba4d3c149402b80320046006802b057a0034170802b001e00346d0801126da3ddc01780790b52012400585db072d00be007936d205a3ddc017841d08a2036c77283ab207100be0239032802300447b9802b001e0034818802f20660fc40248047808e40bc1ca9034808f40cc023902d074640e2023c33326d500be008802b001e003401c8229005e40bc13a877f01c246d406d85e3204e097c8158ee504ce013c3ea902d04d240e2017d03100223dcc015800f001a00e41148059008e00bc0268ee480b3369401c81a6808f4f7c21583172056011c026c13d1029011e1b8864b1dca011c242902d06520fcc024c00b1865011e6d285fb204e40e4133839f04225342015c00f1182538440e800d0022) (q (ReplayFast.packedGroup 6 0x16600c8057831626ec00581470fa21c9406a81bf09be278a020c32f008201742dc85b1042a0d8c029c2e10a8e0cb43b993b0809330845908bdd009219b4001405180a607d499540498f4e2f742328057154a0124659946302a22c840288849299a3252024d43f009231e202bcbdd1642201c08680111929014e33f823702e61be433b916f0e960ae409b832080a3043442440498e8a442c3a387370d82308417f851b0bbe13b40248575192a182c30686ad28a213f4376811e800b00142e94045800a11ea01ec60f2792035a01ac005024212648c840338032083a018c2a306021b12017c4ab00b9000e0018019006200bc74b8ca6805f000c01a8033005e00c4320803d16264e5455b830100d61cb201ec031007a3a5c515403d806200f40e68033000632b41fc931f0a86322428a83cc807b190401a8033005e000c9ca83d7007a2dec3d092e8807b000c0179395006605a42d582a70d1900d60188e97182500ce0188e9700a2329c2ed8c6c805f00c401780030d66009a018c00b006a051c01887df2a3a002c27180510016001c019803101aa06fc0398c830bb6316a01ac007006600c404580f300e500ce001804500a500c600180310016051c00387d101aa06fc019806b15ee176c31540338e4a1e942d182b301fe185c109824e8063000c029800b028e1f44392800301aa06fc26f8032805f000c098802f00ba00d401e803101aa06fc03a800b161e4cb40a3403180ae00f400180310069015e01e800300a70064587403d807a00d4022c00b000e193c035847115ed00f601a800b028e1f44392810301e60ae201ac003006a04c402b40359626304c0818154805f000c0178035005600bc01e8051194e01140818a97039e0ae4395867707f24c4463640518032000a01ec045020600f2022c035008a03fc6828002808b00bc0224035805e04c41858035008b2c4c01ec64f095e46043ec86ef026900c600c8030806b04c4185802f071600d402f8355191201a43758886806b04c4185864f095e03cc93940318e7a320a017c6b300073a5c45f80031816304c56e88eb0116002c60881470fa2091c0068a688007000c08d8ca10016327c0a387d10472319a001c03d179e011401e802f0016051c3e888bf179a23ac1238bbb0006297a017c4ef0016051c3e88045117e15d401a802f006100d600580510baa00d2028c00b11d600346414045959600f6022803d162501162859485007a02fc99a82150bea0bfc32a87f90d561ab42f49220807b147c0054035801a01da019c019179100c654a83e7194900be33f81531521004e32289c0800b00143498697002600bc32481db008a1fec0378291007900be01882eb1d7200c40178013000a01bc323864b006638f46f3820d144227040838027029a36e2019c2eb0063192c01881170d2601bc34b803304be00bc324864700f100ce0188157000900be0098005005e053432382e8805f0bec00986950d2e1a2c349802f00020aa2018c013028a0012017c0050c96052c08b40138026001409e824480270014325824501da5352002c013005e01bc34a868b0d26188c304800501fa12fa002c69300de00bc3a6868b0c0225540024013800a40240098087005e0014037868b0d261824300844d05060162009c005031200d4310861d00b6168434a86490c8e188c03685e7002633e467280a70172001427e806f0d2e1a4c670825700a1004e05680b5010e0014017844d00b2098414584490312016c1c5806f0c921a5c323864b0d26014c1798093006250bc00994d11346267c4d5849f1c7900c60188033023a355a05cd18b160e4612056c02f006a0f0a053c57d01b101b6037868b0d26180202dc02f016a11242268005084201bc34a868b0d260634a3f816680a319243238a7304e500d624a8004805f00d4017805a806b00d402e805b016a0ecc028405b806a02d405d82eb19b204fc67740359a061924325803506ca39f201ac8a100b900be02e86490c960d9402d40058306001402e802f015a029a017c8a9000b1874311849b00de1a4c34580b50c02112422680c1005e0014a5b8dba805f0b3403d8308800b02d4060844d08920014a5b8da6800b02d40c180c1089a1124037838b02f6030c01a806d1c7a3ae4064821104ce5344002802e80db02d4224844d018201b4a5b8dbe80db060c03780b5089211341c580c100da52dc6ce406d806a05ec064821104ce1fc401786d30b4a01b406382eb0171031e32486470c96164428283dd0b7d030e1da94b71b5503066d180b50306396c060805d073a0ecc0288e4e818305fc06f8449033a04ec12240bb80de33ac34b86470c961a4c1758cd901da4fa46ac8cd504be3384119843d0282112402e40b9827e050c6a940b580de18c2049c093016a33841028dc6816b082c0ff409380de33ac6e782011bed004e03780131a4a346c1158d2080a31a5434b868b0d260174056809300a20bac15440938c92192c1da836a80a7014c324864b05820db202dc05b012603c2056c3b307523a0a053c8a11cf9024e0498ff719f1024e1c8839f19e901be049806f0b2e191c170864903b6374c0e480d706320c0472440938c3a1894323809304f609e4a26409380de45dc0938647106901e61398d5680bb3a5c053805d00f204a431f85530016051c3e882db0ae901e6053805d0002) (ReplayFast.packedGroup 6 0x34170801b016e02f405881d523660a7c18d8819010d006e0068e9705c2006400b80130f8a0d6c027800f08ba0af409e801b004e1144015803516020014014402b823240e2014c00f1d2e003422e924b01b245cc04680a0804f00340078e9705c2006c00b80130f8a0d6c027845d015602bc8da803523660194054402585ce0664819401d81aa01fa00dc3110051005e00b800d00f603b41b184ba802f1f14009c00f001a117434c84850026071401286290a96151c03d8b01030d004e07684850d320034027848f00f6334a007ce97001a117400780170b4e0d745da949f018a52740ca80ff0a7e06fc06c80cb0062004a00bc017110a063400d8d051a021a64347800300de037a00dc017110a11740c68383001a03b415e8ad3084a4f341e1844529ca121425e80ce802f3a5c06c800d001e033402480d7007e005c01986730079005e06b80490a82033401b85ab0589004e00380a300ae029c080802c801b3a5c023800d0036005c00e8363137e026c01380130086013c0cc802f00560ba406a80611dc900be023800d0026013c062402b83320d8c2f0936705d240b48198ee501f601748174013801a011c1b188c0801b14f46828127004e012c006803f03320274026805301ba00ac04b85df005e004c6aa4053824e14f468284da809b066401381d3005601c404b404b824e011c0a48bb4808f05c434786fb02e20034343866508ba02040b88047000604b40684047801a011c715873f1181011e00680d702e2003406680490006138402380570c1e19cc0194047a4de011c036805b0b86031a023c0cd02b23dac71480468083043402f40318c8a01a43e1402b820602ea00fcf4704a63b8a004c347001200ac018801e806719040c04031806200fc024800701a60262018c049039a032406b401f8092016422480790866012c00f402b80120124070803108660d1c015807e8063012402c801f08660d1c0258078801346a40048019293a4f7c0199335037e007c0268163065a00541808031012100ce00c8009293a10ac9ef933506c646a403b8041040e00cc13288190662014a019c59f0bf200ca03bc009023206b48d980a503e60c54a8340338a8e4ec45a340099d2e0364019800900ee0d7402485ab00f101de0048e9701b200cc071807880133a5c06c800900ee038c00f407f80b20114406803680ef0d740048e9701b201242d5801e802719140238d1480133a5c06c8433068e01dc10780e300b2004c3388009008901de74b80d9006610cc1a3835d009216ac02c804b8bb613b403b8641009619c41828303080a1614393808f0e8e141403f83208067112474b803280fb02ec03e80be810f3a5c04340c181d6032402b803f0032012470780c081d7032402b811b017203a6a8a80c18e8e030202ec39300b9039e1ce805c81cb0eb402e406180c20172071c5b100b903862db805c81bf12e428c40d18972471a001c4f9000501be222806e819f372428c40c9814e00fc05680b9001249bc01040c1a5ba00da05cc0070bae02ea05ac00901a502ce05d80b3007e014405a403f819e0324068845f007e3412049c34b00b902360c9805c80d30a941518068810f023400f408387920f4c3fb800280e310dc02e406f8bde17fa026c0192331008e06081d100d9001e0038009000e0044011400784b2024c03880b9000e020c06586452a2a01ba003c4f501260064024804d0d7613ac003406f8e8e4b740034023810e024c037943f0e8e1c940114001800247ea024c0010091004e000801281230004048408980020222046c0010119011e000804681bb00040cb40638002018a013c001004d012e000804a81b7000418940d98002085206bc00104e50356000943681a700041ff40d180020fe2067c00103cd03360008138819700049d240c980024d62063c0011739030e0008c64818300045b540bf80022a1a05dc00115fd02e60008c7e816b00045fe40b3800231ca056c00115c9029e0008ad481470004560409380023092043c0011931020e0008cb680f3000451940778002208a03ac001151d01ce0008a6e80e30004555406f80022f8a036c001177101ae0008a6280d3000459d405f80022f1202dc00113d101660008a1680af00045284045800226aa01bc0011381007e00089fa802b00044ea400b80022882003ca3f00030004003800b028e1f443928037048602cc52340078016051c3e88007000218fc00a81bf00e211cc271400780320006003801f00022a143ee4007800e11740c584e109d2000c9a98d01007f00fc7bb40078002015c003801f008a13cc3ee40458002011495a4057803e2a12022c18b151609740454023a926096200fc00b0072178c02b80450316000407387dd0046007a02bc057031600049a981910fb9015e005800109de1f7400692b50106062c24f87af0fbe2efa011c18b0a3e028a00fc25117b5001e02b8023003e002c0a387d10e4a016405987d90d4a017400393af13b5007e0038023003e016c000866f0fa21c94059405b8046016447589dc803f001c0118001002a06fc0749390800f016425484ad00ba053c00383ef006e007a003c059093e008c28d866713ba016c00381cb02ee0c1c3a4831d0115016e0998d9a80470164277805b006e2654011825880b7062c4dd405980ae002c0a387d10e4a016408d80b300a9))) (q (ReplayFast.packedGroup 4 0xd3c05d801901ae00fc08680050c1d000608d803f000a00046eb80548017003401f920b00ea00142ba874725ba002a006d20b0192178c01f80050ade15fc8b7800d00820ae401c8110801b03242f1803f013e001605a80050bbe001c05c4005816a033400c80bf017200140594009808209fc031400780d601cc06d8806800b0434061400380223a5c0018049001e0014070800d008a00540038059012600dc151810b0039001674b80030092003c01f8011000a024c03e40058022002474b8003009200fc002914e80233a5c001801080133a5c00180d6800b000c74b80110199000e00988c106c61784a3e80131a0a003c74b800d1a021a3c0018009002e159400286612906006c0c680de8037003c0098d050bc251f4680868f0006005c343845d001a126c03d8034800b003c0098d050bc251f41b18d010d1e000c0068e970012005c3438121024a001400d868f25fa10ac1f285f30f11006e00194ed0d1e1784a3e861b01b2159404281bf068e02dc05881d5214e007414680e3011200ec0038023012a007c04180e721e50016002915101bd005e2f0933518c6186c2a58121247e454409280de80130b9c0044013801e3a5c006845d0026005c00d801908621c54004c199207240d400480e50049006e00b80130f8a0d6c087800f1d2e) (q (ReplayFast.packedGroup 1 0x19a000c001000f02b4045920b000a00fc2bf86bd2926031a000d20b000a00fc006800b0002003c003800900a1003e07480568017002c00680190092) (ReplayFast.packedGroup 0 0x74b8003000e482c002800100be00fc0104001800e482c0608001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35961 : (runProg 6 (evenMask 217) (s35961,get4 s35961 0) p35961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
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
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h75 h78 h84 h90 h93 h96 h102 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4004,(R (R Z7303 u16 16) u108 108),(R u1 Z3 1)⟩,⟨Z973,(R Z5130 u84 84),Z973,Z973⟩,⟨Z1948,(R Z5610 u96 96),Z1948,Z1948⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6422,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4400 u93 93),(R (R Z7593 u28 28) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5262 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2162,Z5761,Z2162,Z2162⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6620,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u14 Z446 14),Z4688,(R Z7840 u116 116),(R u14 Z446 14)⟩,⟨(R u63 Z1560 63),(R Z5374 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2404 63),Z6012,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3498,Z6807,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),(R Z4864 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1797,Z5489,Z1797,Z1797⟩,⟨Z2629,Z6262,Z2629,Z2629⟩,⟨Z3715,(R Z6949 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4176 u84 84) u117 117),(R (R Z7407 u16 16) u108 108),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R Z5155 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2012 71),(R Z5641 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),Z6468,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4440 u96 96),(R Z7688 u28 28),(R u7 Z306 7)⟩,⟨Z1235,Z5298,Z1235,Z1235⟩,⟨Z2255,Z5821,Z2255,Z2255⟩,⟨(R u63 Z3228 63),(R Z6660 u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4772,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5406 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6054,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3547,(R (R Z6844 u28 28) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z811,(R Z5065 u84 84),Z811,Z811⟩,⟨Z1829,(R Z5522 u93 93),Z1829,Z1829⟩,⟨(R Z2663 u116 116),(R (R Z6309 u16 16) u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3763,(R Z7018 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4272 u90 90) u102 102),(R Z7461 u16 16),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),(R Z5193 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2055 u56 56),Z5680,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6524,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R Z4535 u102 102),(R (R Z7744 u28 28) u108 108),Z334⟩,⟨(R Z1363 u28 28),(R Z5325 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2306,Z5874,Z2306,Z2306⟩,⟨Z3327,Z6708,Z3327,Z3327⟩⟩,⟨⟨(R u75 Z577 75),(R Z4802 u102 102),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u65 Z1703 65),(R Z5433 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R Z6088 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z6874 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z866,(R (R Z5086 u84 84) u90 90),Z866,Z866⟩,⟨(R Z1867 u116 116),(R Z5546 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2723,(R (R Z6344 u16 16) u116 116),Z2723,Z2723⟩,⟨Z3823,(R (R Z7078 u16 16) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z161,Z4323,(R Z7520 u116 116),Z161⟩,⟨Z1129,(R (R Z5231 u93 93) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R Z5712 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6564 u28 28) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4631,Z7770,(R u71 Z370 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5346 u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2348,Z5974,Z2348,Z2348⟩,⟨Z3384,Z6772,Z3384,Z3384⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4834 u96 96) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1754,(R Z5456 u102 102),Z1754,Z1754⟩,⟨Z2585,Z6138,Z2585,Z2585⟩,⟨Z3661,Z6896,Z3661,Z3661⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5108 u84 84) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1919 u102 102),(R Z5579 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6380,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3873,(R Z7148 u108 108),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4036 u117 117),Z7334,(R u1 Z7 1)⟩,⟨Z980,(R (R Z5134 u84 84) u117 117),Z980,Z980⟩,⟨(R u7 Z1981 7),(R Z5615 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z6436 u108 108),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4407 u93 93) u117 117),(R Z7603 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z5270,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u108 108),Z5766,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3199 126),Z6628,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4716 u117 117),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u63 Z1568 63),(R (R Z5378 u90 90) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2415 63),(R Z6022 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3506,(R Z6816 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),Z4884,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u67 67),(R Z5499 u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2634,Z6276,Z2634,Z2634⟩,⟨Z3733,(R Z6961 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4197 u93 93),(R (R Z7440 u16 16) u108 108),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5168 u84 84) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z5655 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z6480 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4452 u96 96),(R Z7714 u108 108),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),Z5305,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R Z5828 u117 117),Z2259,Z2259⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6668 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R (R Z4785 u90 90) u93 93),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨(R u1 Z1668 1),(R (R Z5418 u93 93) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2484,(R Z6062 u28 28),Z2484,Z2484⟩,⟨Z3568,(R Z6852 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5069 u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1833,(R (R Z5528 u93 93) u117 117),Z1833,Z1833⟩,⟨Z2669,(R Z6316 u16 16),Z2669,Z2669⟩,⟨Z3780,(R (R Z7032 u108 108) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4292 u90 90),(R (R Z7472 u16 16) u116 116),(R u65 Z66 65)⟩,⟨Z1108,(R Z5198 u90 90),Z1108,Z1108⟩,⟨(R u120 Z2073 120),Z5687,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6534 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4547 u102 102),(R (R Z7752 u28 28) u116 116),(R u7 Z340 7)⟩,⟨(R u75 Z1370 75),(R (R Z5330 u90 90) u93 93),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2316 u61 61),Z5918,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3341,(R Z6716 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z584,(R (R Z4813 u93 93) u96 96),Z584,Z584⟩,⟨Z1723,(R Z5438 u96 96),Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z6096 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R Z6883 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z877,(R (R Z5091 u84 84) u102 102),Z877,Z877⟩,⟨Z1871,(R Z5560 u93 93),Z1871,Z1871⟩,⟨Z2738,Z6352,Z2738,Z2738⟩,⟨Z3835,(R Z7097 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z165,Z4340,(R Z7548 u108 108),Z165⟩,⟨(R u7 Z1139 7),(R Z5239 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5726 u102 102),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3092 u64 64),Z6580,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4644,(R Z7799 u108 108),(R u1 Z404 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5353 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5984,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3390,(R Z6786 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z657 14),Z4842,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1761 u102 102),(R (R Z5460 u102 102) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2607 u116 116),(R Z6162 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3675,Z6900,Z3675,Z3675⟩⟩,⟨⟨Z940,(R (R Z5113 u84 84) u93 93),Z940,Z940⟩,⟨(R Z1923 u117 117),(R Z5590 u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z2836 63),Z6390,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3877,Z7158,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4136 u84 84) u93 93),(R (R Z7358 u28 28) u108 108),(R u1 Z16 1)⟩,⟨Z989,(R (R Z5142 u84 84) u102 102),Z989,Z989⟩,⟨(R u7 Z1990 7),(R (R Z5628 u96 96) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z6446,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4416 u93 93),(R Z7645 u28 28),(R u14 Z267 14)⟩,⟨Z1196,Z5286,Z1196,Z1196⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5774,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3203 126),(R Z6640 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z481,(R Z4756 u84 84),Z481,Z481⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5393 u90 90) u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u107 Z2432 107),Z6032,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3524,(R Z6829 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z791,Z4896,Z791,Z791⟩,⟨Z1821,(R (R Z5511 u93 93) u96 96),Z1821,Z1821⟩,⟨Z2655,Z6292,Z2655,Z2655⟩,⟨Z3741,(R Z6993 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4232,(R (R Z7447 u16 16) u28 28),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5174 u84 84) u117 117),Z1082,Z1082⟩,⟨Z2024,(R (R Z5659 u102 102) u117 117),Z2024,Z2024⟩,⟨(R u121 Z2959 121),(R Z6493 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4484,(R Z7735 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5315 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2264 u43 43),(R Z5839 u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6680,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z546,(R Z4789 u90 90),Z546,Z546⟩,⟨(R u1 Z1678 1),(R Z5423 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2500,Z6070,Z2500,Z2500⟩,⟨Z3574,(R Z6859 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5076 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R (R Z5535 u93 93) u102 102),Z1837,Z1837⟩,⟨Z2676,(R Z6326 u16 16),Z2676,Z2676⟩,⟨Z3792,Z7062,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4305 u90 90),Z7490,(R u65 Z70 65)⟩,⟨Z1116,(R Z5206 u90 90),Z1116,Z1116⟩,⟨(R Z2078 u102 102),(R Z5694 u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3020 57),(R Z6544 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4568,(R (R Z7757 u28 28) u116 116),(R u71 Z362 71)⟩,⟨Z1376,(R (R Z5335 u90 90) u93 93),Z1376,Z1376⟩,⟨Z2323,Z5942,Z2323,Z2323⟩,⟨Z3355,(R Z6733 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z599,(R Z4819 u93 93),Z599,Z599⟩,⟨Z1734,Z5444,Z1734,Z1734⟩,⟨(R Z2556 u117 117),Z6108,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,Z6888,Z3633,Z3633⟩⟩,⟨⟨Z884,(R Z5097 u84 84),Z884,Z884⟩,⟨Z1877,(R Z5566 u93 93),Z1877,Z1877⟩,⟨(R Z2745 u61 61),Z6360,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3859,(R Z7131 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4372 u93 93) u96 96),(R Z7578 u28 28),(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5247 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,(R (R Z5734 u102 102) u117 117),Z2140,Z2140⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6596 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4660 u117 117),(R Z7819 u108 108),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5359 u90 90) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 Z2365 62),(R Z5992 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,Z6794,Z3443,Z3443⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4847,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1765,Z5467,Z1765,Z1765⟩,⟨(R Z2612 u116 116),(R Z6236 u16 16),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3691,(R Z6934 u16 16),Z3691,Z3691⟩⟩,⟨⟨Z958,(R (R Z5119 u84 84) u96 96),Z958,Z958⟩,⟨Z1928,(R Z5596 u96 96),Z1928,Z1928⟩,⟨(R u120 Z2858 120),Z6398,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3881,(R Z7165 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4160 u84 84),(R Z7366 u108 108),(R u65 Z21 65)⟩,⟨Z1044,(R Z5149 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R (R Z5634 u96 96) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z6456 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4428 u96 96) u102 102),Z7659,(R Z296 u102 102)⟩,⟨(R Z1207 u56 56),Z5292,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 (R u75 Z2235 75) 107),(R Z5784 u117 117),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R u126 Z3207 126),Z6650,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4762 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5399 u90 90) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6044 u16 16),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3531,(R Z6839 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5059 u84 84) u93 93),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1825,(R (R Z5516 u93 93) u96 96),Z1825,Z1825⟩,⟨Z2659,(R Z6302 u16 16),Z2659,Z2659⟩,⟨Z3756,(R (R Z6997 u28 28) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4256 u90 90),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u1 Z41 1)⟩,⟨Z1095,(R Z5181 u84 84),Z1095,Z1095⟩,⟨Z2048,Z5666,Z2048,Z2048⟩,⟨(R u121 Z2963 121),Z6512,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4508,(R Z7740 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5320 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R Z5853 u117 117),Z2295,Z2295⟩,⟨Z3319,(R (R Z6694 u108 108) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4794 u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1695 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2504,Z6080,Z2504,Z2504⟩,⟨Z3593,(R Z6865 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5081 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R (R Z5540 u93 93) u102 102),Z1851,Z1851⟩,⟨Z2686,(R (R Z6334 u16 16) u108 108),Z2686,Z2686⟩,⟨Z3805,(R (R Z7072 u16 16) u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4316 u93 93),Z7501,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,Z5216,Z1125,Z1125⟩,⟨(R u57 Z2102 57),(R Z5703 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),(R Z6552 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4576 u117 117),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u71 Z366 71)⟩,⟨(R u75 Z1384 75),(R (R (R Z5341 u90 90) u96 96) u102 102),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2344,Z5958,Z2344,Z2344⟩,⟨Z3373,(R Z6746 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z609 14),(R Z4824 u93 93),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1741,Z5449,Z1741,Z1741⟩,⟨Z2579,Z6124,Z2579,Z2579⟩,⟨Z3645,Z6892,Z3645,Z3645⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5103 u84 84) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z5572 u93 93),Z1893,Z1893⟩,⟨(R u62 Z2781 62),Z6370,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3863,Z7139,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4384 u93 93),(R Z7589 u28 28),(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),(R Z5254 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2154,(R Z5741 u102 102),Z2154,Z2154⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6608,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4676,(R (R Z7828 u108 108) u116 116),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R Z5366 u90 90) u102 102),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R u126 Z2380 126),Z6002,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z6799,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),Z4860,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u43 43),Z5481,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2620,Z6252,Z2620,Z2620⟩,⟨Z3708,(R Z6940 u16 16),Z3708,Z3708⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5123 u84 84) u96 96) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1939,(R (R Z5602 u96 96) u102 102),Z1939,Z1939⟩,⟨(R u120 Z2914 120),Z6408,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3886,(R (R Z7297 u16 16) u28 28),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4012,(R Z7304 u16 16),(R u1 Z4 1)⟩,⟨Z974,(R Z5131 u84 84),Z974,Z974⟩,⟨Z1949,(R Z5611 u96 96),Z1949,Z1949⟩,⟨(R u120 (R Z2927 u116 116) 120),Z6424,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4403 u93 93),(R Z7594 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5263 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z5762,Z2171,Z2171⟩,⟨(R u126 Z3195 126),(R Z6622 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4696 u117 117),(R (R Z7844 u108 108) u116 116),(R u14 Z452 14)⟩,⟨(R u63 Z1562 63),(R Z5375 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2405,(R Z6014 u108 108),Z2405,Z2405⟩,⟨Z3500,(R Z6808 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),Z4866,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1799 107),(R Z5490 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2631,Z6264,Z2631,Z2631⟩,⟨Z3725,Z6950,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4181 u84 84),(R (R Z7413 u16 16) u28 28),(R u65 Z30 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5165 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R Z5645 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z6470,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4443 u96 96),(R (R Z7693 u28 28) u108 108),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),(R Z5299 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z5823,Z2256,Z2256⟩,⟨(R u63 Z3229 63),Z6662,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u75 Z525 75),Z4774,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1659,(R (R Z5408 u90 90) u117 117),Z1659,Z1659⟩,⟨(R (R Z2479 u16 16) u64 64),Z6056,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3563,(R (R Z6846 u28 28) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),(R Z5066 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,(R Z5524 u93 93),Z1830,Z1830⟩,⟨(R Z2664 u116 116),(R (R Z6310 u16 16) u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3764,(R Z7023 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4276 u90 90),(R (R Z7464 u16 16) u108 108),(R u65 Z63 65)⟩,⟨Z1103,(R (R Z5195 u90 90) u96 96),Z1103,Z1103⟩,⟨Z2061,Z5681,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6528 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4536 u102 102),(R (R Z7746 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R (R Z5327 u90 90) u93 93) u96 96),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2308,Z5878,Z2308,Z2308⟩,⟨Z3328,(R Z6710 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u75 Z578 75),Z4803,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R u65 Z1704 65),(R Z5435 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6090,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z6876 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z869,(R (R Z5088 u84 84) u93 93),Z869,Z869⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5547 u93 93) u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2729,(R Z6346 u16 16),Z2729,Z2729⟩,⟨Z3825,(R Z7079 u16 16),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z162,(R Z4325 u102 102),(R Z7522 u28 28),Z162⟩,⟨(R u7 Z1132 7),(R Z5233 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R (R Z5713 u102 102) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z6568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,Z4632,(R Z7783 u108 108),Z387⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5348 u90 90) u96 96) u117 117),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u62 Z2351 62),Z5976,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,(R Z6777 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4836 u96 96),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1758,(R Z5457 u102 102),Z1758,Z1758⟩,⟨Z2586,Z6146,Z2586,Z2586⟩,⟨Z3663,(R Z6897 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5109 u84 84) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5582 u93 93) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6382,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3874,(R Z7150 u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4044,(R Z7353 u28 28),(R u1 Z10 1)⟩,⟨Z982,(R Z5136 u84 84),Z982,Z982⟩,⟨(R u7 Z1984 7),(R Z5625 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),Z6440,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4408 u93 93) u117 117),(R Z7632 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,Z5271,Z1177,Z1177⟩,⟨(R Z2186 u108 108),Z5768,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3200 126),Z6632,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4751 u84 84),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u63 Z1569 63),(R Z5380 u90 90),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2417 63),(R Z6024 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3517,Z6817,Z3517,Z3517⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4887,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1818,(R Z5504 u117 117),Z1818,Z1818⟩,⟨Z2635,(R Z6280 u108 108),Z2635,Z2635⟩,⟨Z3735,(R Z6972 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4200 u93 93),(R (R Z7444 u16 16) u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1077,(R Z5170 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z5656 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6484,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4456 u96 96) u117 117),(R Z7719 u108 108),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5308 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,Z5830,Z2260,Z2260⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6670,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R Z4786 u90 90) u96 96),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u1 Z1672 1),(R Z5419 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,(R Z6064 u28 28),Z2488,Z2488⟩,⟨Z3569,(R Z6854 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z830 1),(R Z5071 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1834,(R Z5530 u93 93),Z1834,Z1834⟩,⟨Z2670,(R Z6318 u16 16),Z2670,Z2670⟩,⟨Z3782,(R Z7053 u16 16),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4295 u90 90),(R (R Z7475 u16 16) u108 108),(R u65 Z67 65)⟩,⟨Z1110,(R Z5201 u90 90),Z1110,Z1110⟩,⟨Z2074,Z5688,Z2074,Z2074⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4548 u102 102),(R Z7753 u28 28),(R u7 Z341 7)⟩,⟨Z1372,(R (R Z5332 u90 90) u93 93),Z1372,Z1372⟩,⟨(R Z2318 u61 61),Z5926,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3351,(R Z6721 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z586,(R (R Z4815 u93 93) u102 102),Z586,Z586⟩,⟨Z1724,(R (R Z5439 u96 96) u117 117),Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z6098,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,Z6885,Z3618,Z3618⟩⟩,⟨⟨Z878,(R Z5092 u84 84),Z878,Z878⟩,⟨Z1873,(R Z5561 u93 93),Z1873,Z1873⟩,⟨(R Z2740 u61 61),Z6354,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3837,(R Z7118 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z166,(R Z4356 u117 117),(R Z7553 u108 108),Z166⟩,⟨(R u7 Z1141 7),(R Z5241 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z5727 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6584,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4652,(R Z7808 u108 108),(R u1 Z405 1)⟩,⟨Z1459,(R Z5356 u90 90),Z1459,Z1459⟩,⟨(R u62 Z2360 62),Z5986,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3433,(R (R Z6789 u16 16) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u14 Z661 14),Z4843,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1762,(R Z5462 u102 102),Z1762,Z1762⟩,⟨(R Z2608 u116 116),(R Z6164 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3677,Z6918,Z3677,Z3677⟩⟩,⟨⟨Z941,(R (R Z5115 u84 84) u96 96),Z941,Z941⟩,⟨Z1925,(R Z5591 u96 96),Z1925,Z1925⟩,⟨(R u63 Z2839 63),Z6392,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3878,(R Z7159 u108 108),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4140 u84 84) u96 96),(R (R Z7360 u28 28) u116 116),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5143 u84 84) u102 102),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5630 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6448,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,(R Z4423 u96 96),(R (R Z7650 u28 28) u116 116),Z270⟩,⟨Z1199,Z5287,Z1199,Z1199⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z5775 u117 117),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3204 126),Z6644,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4757 u84 84) u102 102),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5395 u90 90),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u107 Z2434 107),Z6040,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3525,Z6830,Z3525,Z3525⟩⟩,⟨⟨Z802,(R Z4899 u117 117),Z802,Z802⟩,⟨Z1822,(R (R Z5513 u93 93) u96 96),Z1822,Z1822⟩,⟨Z2656,(R Z6294 u16 16),Z2656,Z2656⟩,⟨Z3752,(R Z6994 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4239 u117 117),(R (R Z7448 u16 16) u28 28),(R u1 Z38 1)⟩,⟨Z1088,(R Z5176 u84 84),Z1088,Z1088⟩,⟨Z2030,(R Z5661 u102 102),Z2030,Z2030⟩,⟨(R u121 Z2960 121),(R Z6496 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4488,(R Z7736 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5316 u90 90) u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2265 u43 43),Z5841,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨(R u126 Z3302 126),(R Z6684 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z561,(R Z4791 u90 90),Z561,Z561⟩,⟨(R u65 Z1689 65),(R Z5424 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u108 108),Z6074,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3575,(R Z6861 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,(R (R Z5536 u93 93) u102 102),Z1838,Z1838⟩,⟨Z2680,(R Z6328 u16 16),Z2680,Z2680⟩,⟨Z3799,(R Z7064 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4307 u90 90),(R Z7491 u28 28),(R u65 Z71 65)⟩,⟨Z1119,Z5210,Z1119,Z1119⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R Z6546 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4571,(R (R Z7759 u28 28) u108 108),(R u71 Z363 71)⟩,⟨(R u75 Z1377 75),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2332,Z5950,Z2332,Z2332⟩,⟨Z3357,Z6735,Z3357,Z3357⟩⟩,⟨⟨(R u14 Z602 14),(R Z4820 u93 93),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1735,Z5446,Z1735,Z1735⟩,⟨Z2560,(R Z6110 u16 16),Z2560,Z2560⟩,⟨Z3637,Z6889,Z3637,Z3637⟩⟩,⟨⟨Z887,(R (R Z5098 u84 84) u117 117),Z887,Z887⟩,⟨Z1879,(R Z5567 u93 93),Z1879,Z1879⟩,⟨Z2772,(R Z6362 u28 28),Z2772,Z2772⟩,⟨Z3860,(R Z7132 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4376 u93 93),Z7579,(R Z189 u67 67)⟩,⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2147,(R Z5736 u102 102),Z2147,Z2147⟩,⟨(R Z3120 u108 108),Z6600,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z422 65),Z4667,(R Z7821 u116 116),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5361 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5996,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3446,Z6795,Z3446,Z3446⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z4849 u102 102),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R Z1787 u43 43),Z5468,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2613,Z6240,Z2613,Z2613⟩,⟨Z3696,(R (R Z6936 u16 16) u28 28),Z3696,Z3696⟩⟩,⟨⟨Z961,(R (R Z5120 u84 84) u96 96),Z961,Z961⟩,⟨Z1931,(R (R Z5598 u96 96) u102 102),Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),Z6400,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3882,(R (R Z7168 u108 108) u116 116),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u84 84),(R Z7390 u116 116),(R u65 Z22 65)⟩,⟨Z1046,(R Z5150 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z5636 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6460,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4429 u96 96),(R Z7669 u108 108),(R (R Z297 u78 78) u102 102)⟩,⟨(R u120 Z1212 120),Z5293,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5817,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3208 126),Z6652,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4763 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5401 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6046,Z2454,Z2454⟩,⟨Z3534,(R Z6840 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5060 u84 84) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1826,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1826,Z1826⟩,⟨(R Z2660 u116 116),(R Z6304 u16 16),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3759,(R (R Z6999 u28 28) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4260 u90 90) u93 93),(R (R Z7452 u16 16) u28 28),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R (R Z5183 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2052,Z5667,Z2052,Z2052⟩,⟨(R u121 Z2964 121),Z6516,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4516 u102 102),(R Z7741 u28 28),(R u71 Z331 71)⟩,⟨Z1341,(R Z5321 u90 90),Z1341,Z1341⟩,⟨Z2297,Z5855,Z2297,Z2297⟩,⟨Z3321,(R (R Z6696 u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u75 Z573 75),(R (R Z4795 u90 90) u117 117),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u65 Z1698 65),(R Z5429 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u108 108),Z6082,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3594,Z6866,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5082 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,(R Z5543 u93 93),Z1857,Z1857⟩,⟨(R Z2689 u56 56),(R Z6338 u16 16),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3806,(R Z7073 u16 16),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R Z4319 u96 96),Z7506,Z141⟩,⟨Z1126,(R Z5223 u93 93),Z1126,Z1126⟩,⟨(R Z2105 u43 43),(R Z5709 u102 102),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3046 121),(R (R Z6554 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4584,(R (R Z7765 u28 28) u108 108),(R u71 Z367 71)⟩,⟨Z1389,(R (R Z5342 u90 90) u96 96),Z1389,Z1389⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨Z3375,(R Z6764 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z615,(R Z4826 u96 96),Z615,Z615⟩,⟨Z1746,(R Z5450 u117 117),Z1746,Z1746⟩,⟨Z2581,(R Z6130 u28 28),Z2581,Z2581⟩,⟨Z3647,Z6893,Z3647,Z3647⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5104 u84 84) u93 93) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,(R (R Z5573 u93 93) u117 117),Z1894,Z1894⟩,⟨(R u62 Z2789 62),Z6374,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3864,(R Z7141 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z194,(R Z4392 u93 93),(R Z7590 u28 28),Z194⟩,⟨(R u71 Z1163 71),(R Z5258 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2157,(R (R Z5743 u102 102) u117 117),Z2157,Z2157⟩,⟨(R u62 Z3188 62),Z6610,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4679 u117 117),(R Z7833 u108 108),(R u65 Z430 65)⟩,⟨Z1553,(R (R Z5367 u90 90) u102 102),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6004,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,(R Z6804 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),Z4861,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),Z5483,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2622,(R Z6254 u28 28),Z2622,Z2622⟩,⟨Z3710,(R (R Z6942 u16 16) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5125 u84 84) u96 96),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1940,(R (R (R Z5604 u96 96) u102 102) u117 117),Z1940,Z1940⟩,⟨(R u120 Z2920 120),(R Z6410 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨(R Z3918 u93 93),(R Z7298 u16 16),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4024,(R (R Z7305 u16 16) u116 116),(R u1 Z5 1)⟩,⟨Z976,(R Z5132 u84 84),Z976,Z976⟩,⟨Z1950,(R Z5612 u96 96),Z1950,Z1950⟩,⟨(R u120 Z2928 120),Z6428,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4404 u93 93),(R (R Z7595 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5264 u102 102) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z5763,Z2180,Z2180⟩,⟨(R u126 Z3197 126),(R Z6624 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u14 Z453 14),Z4703,(R Z7845 u108 108),(R u14 Z453 14)⟩,⟨(R u63 Z1563 63),(R Z5376 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2409 63),(R Z6016 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3501,Z6809,Z3501,Z3501⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4881,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u107 Z1805 107),Z5492,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2632,Z6268,Z2632,Z2632⟩,⟨Z3726,Z6953,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4184 u84 84),(R (R Z7430 u16 16) u108 108),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5166 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),(R (R Z5648 u96 96) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6472,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4447 u96 96),(R (R Z7695 u28 28) u116 116),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,(R Z5824 u117 117),Z2257,Z2257⟩,⟨(R u63 Z3230 63),Z6664,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4777,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u1 Z1663 1),(R Z5410 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6058,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3564,(R Z6847 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),(R Z5067 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R Z5525 u93 93),Z1831,Z1831⟩,⟨Z2665,(R (R Z6312 u16 16) u28 28),Z2665,Z2665⟩,⟨Z3776,(R Z7025 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4284 u90 90),(R (R Z7466 u16 16) u116 116),(R u65 Z64 65)⟩,⟨Z1105,(R Z5196 u90 90),Z1105,Z1105⟩,⟨(R u120 Z2062 120),Z5682,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6532,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4539 u102 102) u117 117),(R Z7747 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5328 u90 90) u93 93),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2310,Z5898,Z2310,Z2310⟩,⟨Z3333,(R Z6712 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u75 Z580 75),Z4806,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1706,(R Z5436 u96 96),Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z6092,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R (R Z6879 u108 108) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z873,(R (R Z5089 u84 84) u96 96),Z873,Z873⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5549 u93 93),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2731,(R Z6348 u16 16),Z2731,Z2731⟩,⟨Z3830,(R (R Z7080 u16 16) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z163,(R Z4327 u102 102),(R (R Z7529 u28 28) u116 116),Z163⟩,⟨(R u7 Z1135 7),(R (R Z5236 u96 96) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5715 u102 102),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6572,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4635 u117 117),(R Z7791 u108 108),(R u1 Z392 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5350 u90 90) u96 96),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),Z5978,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,(R (R Z6783 u16 16) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4838 u102 102),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1759 u102 102),(R Z5458 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2596,Z6150,Z2596,Z2596⟩,⟨Z3665,Z6898,Z3665,Z3665⟩⟩,⟨⟨Z926,(R (R Z5110 u84 84) u93 93),Z926,Z926⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5587 u96 96) u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 Z2816 126),Z6384,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R Z7154 u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4124 u84 84),(R Z7355 u28 28),(R u1 Z13 1)⟩,⟨Z983,(R (R Z5138 u84 84) u102 102),Z983,Z983⟩,⟨(R u7 Z1986 7),(R Z5626 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2937 57),(R Z6442 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z247,(R Z4413 u93 93),(R Z7643 u28 28),Z247⟩,⟨Z1182,(R Z5273 u117 117),Z1182,Z1182⟩,⟨Z2187,Z5769,Z2187,Z2187⟩,⟨(R u126 Z3201 126),Z6636,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4752 u84 84) u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1574,(R Z5390 u90 90),Z1574,Z1574⟩,⟨(R Z2423 u43 43),Z6028,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3519,(R Z6819 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4889,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1819,(R (R Z5509 u93 93) u96 96),Z1819,Z1819⟩,⟨Z2651,Z6284,Z2651,Z2651⟩,⟨Z3737,Z6976,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R Z4203 u96 96),(R (R Z7445 u16 16) u28 28),Z35⟩,⟨Z1079,(R Z5172 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z5657 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z6488 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4464 u96 96),(R Z7733 u28 28),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R (R Z5313 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,(R Z5833 u117 117),Z2261,Z2261⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6672,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4787 u90 90),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u1 Z1674 1),(R (R Z5420 u93 93) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2489,Z6066,Z2489,Z2489⟩,⟨Z3570,Z6856,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5073 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R (R Z5532 u93 93) u102 102),Z1835,Z1835⟩,⟨Z2674,(R Z6320 u16 16),Z2674,Z2674⟩,⟨Z3783,(R Z7058 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4296 u90 90),(R (R Z7479 u16 16) u108 108),(R u65 Z68 65)⟩,⟨Z1113,(R Z5202 u90 90),Z1113,Z1113⟩,⟨(R u120 Z2075 120),Z5691,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3018,(R Z6538 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4560,(R Z7754 u28 28),(R u7 Z344 7)⟩,⟨(R u75 Z1373 75),(R (R Z5333 u90 90) u93 93),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2319 u61 61),Z5930,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3352,Z6724,Z3352,Z3352⟩⟩,⟨⟨Z589,(R Z4816 u93 93),Z589,Z589⟩,⟨Z1726,(R Z5441 u96 96),Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6100,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z6886 u16 16),Z3619,Z3619⟩⟩,⟨⟨Z879,(R Z5095 u84 84),Z879,Z879⟩,⟨Z1874,(R (R Z5562 u93 93) u117 117),Z1874,Z1874⟩,⟨(R Z2741 u61 61),Z6356,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3854,(R Z7124 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z182,Z4364,(R Z7566 u116 116),Z182⟩,⟨(R u7 Z1143 7),(R (R Z5243 u96 96) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z5730 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6588 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4655,(R Z7810 u116 116),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1461,(R Z5357 u90 90),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z5988,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3434,(R (R Z6791 u16 16) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4844,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R Z1763 u102 102),Z5465,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2610 u116 116),Z6166,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3689,Z6923,Z3689,Z3689⟩⟩,⟨⟨Z942,(R (R (R Z5116 u84 84) u96 96) u102 102),Z942,Z942⟩,⟨Z1926,(R Z5592 u96 96),Z1926,Z1926⟩,⟨(R Z2848 u56 56),(R Z6394 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3879,(R Z7161 u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4148 u84 84) u102 102),Z7362,(R u1 Z18 1)⟩,⟨Z1030,(R (R (R Z5144 u84 84) u102 102) u117 117),Z1030,Z1030⟩,⟨(R u7 Z1993 7),(R Z5632 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6450,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4424 u96 96),Z7655,(R Z294 u78 78)⟩,⟨Z1203,(R Z5288 u117 117),Z1203,Z1203⟩,⟨(R u107 (R u75 Z2233 75) 107),Z5777,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 Z3205 126),(R Z6646 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4758 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5397 u90 90),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u107 Z2438 107),(R Z6041 u16 16),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3528,Z6832,Z3528,Z3528⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5057 u84 84) u90 90),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1823,(R (R Z5514 u93 93) u96 96),Z1823,Z1823⟩,⟨Z2657,(R Z6296 u16 16),Z2657,Z2657⟩,⟨Z3754,(R Z6995 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4240 u117 117),(R (R (R Z7449 u16 16) u28 28) u108 108),(R u1 Z39 1)⟩,⟨Z1089,(R Z5178 u84 84),Z1089,Z1089⟩,⟨Z2031,Z5664,Z2031,Z2031⟩,⟨(R u121 Z2961 121),Z6500,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4495,(R (R Z7737 u28 28) u108 108),(R u71 Z325 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5317 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2266 u43 43),Z5845,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6688,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R (R Z569 u11 11) u16 16) u28 28),(R Z4792 u90 90),(R (R (R Z569 u11 11) u16 16) u28 28),(R (R (R Z569 u11 11) u16 16) u28 28)⟩,⟨(R u65 Z1692 65),(R Z5425 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2502 u108 108),Z6076,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3589,Z6863,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5078 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,(R (R Z5537 u93 93) u102 102),Z1845,Z1845⟩,⟨Z2681,(R Z6330 u16 16),Z2681,Z2681⟩,⟨Z3800,(R Z7069 u16 16),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4308 u90 90),(R Z7499 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1123,(R Z5211 u102 102),Z1123,Z1123⟩,⟨(R u57 Z2089 57),(R Z5698 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6548 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4572,(R (R Z7761 u28 28) u116 116),(R u71 Z364 71)⟩,⟨(R u75 Z1379 75),(R (R Z5338 u90 90) u93 93),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2336,Z5954,Z2336,Z2336⟩,⟨Z3359,(R Z6738 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z603 14),(R Z4821 u93 93),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1736,Z5447,Z1736,Z1736⟩,⟨Z2573,(R Z6112 u16 16),Z2573,Z2573⟩,⟨Z3642,Z6890,Z3642,Z3642⟩⟩,⟨⟨Z897,(R Z5100 u84 84),Z897,Z897⟩,⟨Z1885,(R (R Z5568 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u62 Z2777 62),Z6366,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3861,(R (R Z7133 u28 28) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4377 u93 93) u102 102),(R Z7586 u116 116),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1149 7),Z5252,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2149,(R Z5738 u102 102),Z2149,Z2149⟩,⟨(R (R Z3121 u108 108) u116 116),Z6602,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4668,(R Z7823 u108 108),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5363 u90 90) u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5998,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3451,(R Z6796 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z705,(R Z4851 u102 102),Z705,Z705⟩,⟨Z1788,(R Z5469 u117 117),Z1788,Z1788⟩,⟨Z2617,Z6244,Z2617,Z2617⟩,⟨Z3706,(R Z6937 u16 16),Z3706,Z3706⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5121 u84 84) u96 96),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1934,(R (R Z5600 u96 96) u102 102),Z1934,Z1934⟩,⟨(R u120 Z2908 120),Z6404,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3883,(R Z7294 u16 16),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4171 u84 84),(R (R Z7393 u108 108) u116 116),(R u65 Z23 65)⟩,⟨Z1047,(R Z5151 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2007 71),(R Z5638 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z6462,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4431 u96 96),(R Z7674 u108 108),(R (R Z298 u78 78) u102 102)⟩,⟨(R u120 Z1224 120),(R Z5294 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2253,Z5818,Z2253,Z2253⟩,⟨(R u126 Z3209 126),Z6654,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4766 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5403 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6048,Z2459,Z2459⟩,⟨Z3545,(R Z6841 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5062 u84 84) u102 102),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1827,(R (R Z5519 u93 93) u96 96),Z1827,Z1827⟩,⟨(R Z2661 u116 116),(R Z6306 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3760,Z7003,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4263 u90 90) u96 96),(R Z7455 u16 16),(R u1 Z43 1)⟩,⟨(R Z1100 u30 30),(R Z5185 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2053 u56 56),(R Z5668 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2965,(R Z6518 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z332 71),(R Z4524 u102 102),(R Z7742 u28 28),(R u71 Z332 71)⟩,⟨Z1352,(R Z5322 u90 90),Z1352,Z1352⟩,⟨Z2299,(R Z5858 u117 117),Z2299,Z2299⟩,⟨Z3322,(R Z6700 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u75 Z574 75),(R Z4797 u90 90),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u65 Z1700 65),(R Z5431 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2506 u108 108),Z6084,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3595,(R Z6867 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5083 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5544 u93 93),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2691 u56 56),(R Z6340 u16 16),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3809,(R Z7075 u16 16),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z158,(R Z4320 u96 96),(R Z7512 u28 28),Z158⟩,⟨Z1127,(R (R Z5224 u93 93) u102 102),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5710 u102 102),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6560 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4624,(R (R Z7766 u28 28) u116 116),(R u71 Z368 71)⟩,⟨Z1430,(R (R Z5344 u90 90) u96 96),Z1430,Z1430⟩,⟨Z2346,(R Z5970 u16 16),Z2346,Z2346⟩,⟨Z3380,Z6765,Z3380,Z3380⟩⟩,⟨⟨Z625,(R Z4828 u96 96),Z625,Z625⟩,⟨Z1752,Z5452,Z1752,Z1752⟩,⟨Z2582,Z6134,Z2582,Z2582⟩,⟨Z3649,Z6894,Z3649,Z3649⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5105 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1895,(R Z5575 u93 93),Z1895,Z1895⟩,⟨(R u62 Z2790 62),Z6376,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3866,Z7146,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4396 u93 93),(R Z7591 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5260 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2159,(R Z5745 u102 102),Z2159,Z2159⟩,⟨(R u62 Z3189 62),(R Z6614 u108 108),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4680 u117 117),(R Z7835 u116 116),(R u65 Z431 65)⟩,⟨Z1554,(R (R (R Z5369 u90 90) u102 102) u117 117),Z1554,Z1554⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨Z3458,Z6805,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z733 71),Z4862,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1793 107),Z5486,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2623,(R Z6256 u28 28),Z2623,Z2623⟩,⟨Z3712,(R Z6943 u16 16),Z3712,Z3712⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5127 u84 84) u102 102),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1943,(R (R Z5606 u96 96) u102 102),Z1943,Z1943⟩,⟨(R u120 Z2924 120),(R Z6412 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨(R Z3922 u96 96),(R Z7300 u16 16),(R Z3922 u96 96),(R Z3922 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4032,(R Z7322 u28 28),(R u1 Z6 1)⟩,⟨Z977,(R Z5133 u84 84),Z977,Z977⟩,⟨Z1977,(R (R Z5613 u96 96) u117 117),Z1977,Z1977⟩,⟨(R u120 (R Z2929 u116 116) 120),Z6432,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4405 u93 93) u117 117),(R Z7596 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5266 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u108 108),(R Z5764 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3198 126),Z6626,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z456,Z4704,(R (R Z7849 u108 108) u116 116),Z456⟩,⟨(R u63 Z1566 63),(R Z5377 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2411 63),Z6020,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3505,Z6811,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),Z4883,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1808 107),(R Z5495 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2633,Z6272,Z2633,Z2633⟩,⟨Z3729,(R Z6955 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,(R (R Z7434 u16 16) u28 28),(R u65 Z32 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5167 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R Z5653 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6476,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4448 u96 96),(R Z7703 u116 116),(R u7 Z316 7)⟩,⟨(R u57 Z1244 57),(R Z5303 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,Z5826,Z2258,Z2258⟩,⟨(R u63 Z3231 63),(R Z6666 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4782,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u1 Z1666 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z6060,Z2482,Z2482⟩,⟨Z3566,Z6849,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),(R Z5068 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R Z5526 u93 93),Z1832,Z1832⟩,⟨Z2668,(R Z6314 u16 16),Z2668,Z2668⟩,⟨Z3778,(R Z7029 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4288 u90 90),(R (R Z7470 u16 16) u108 108),(R u65 Z65 65)⟩,⟨Z1107,(R (R Z5197 u90 90) u102 102),Z1107,Z1107⟩,⟨(R u120 Z2064 120),Z5685,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6533 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4540 u102 102) u117 117),(R Z7749 u28 28),(R u7 Z338 7)⟩,⟨(R Z1367 u11 11),(R (R (R Z5329 u90 90) u93 93) u102 102),(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨Z2313,Z5910,Z2313,Z2313⟩,⟨Z3337,Z6713,Z3337,Z3337⟩⟩,⟨⟨Z583,(R Z4809 u117 117),Z583,Z583⟩,⟨Z1712,(R Z5437 u96 96),Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z6094 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z6881 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z875,(R Z5090 u84 84),Z875,Z875⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5559 u93 93),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2735,Z6350,Z2735,Z2735⟩,⟨Z3833,(R Z7081 u16 16),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z164,(R Z4328 u102 102),(R Z7544 u116 116),Z164⟩,⟨(R u7 Z1137 7),(R Z5237 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5725 u102 102),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3071,Z6576,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z396 1),(R Z4636 u117 117),Z7798,(R u1 Z396 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5352 u90 90) u102 102),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u62 Z2356 62),Z5980,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,(R Z6785 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R Z651 u93 93),Z4839,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1760 u102 102),(R Z5459 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2605,Z6158,Z2605,Z2605⟩,⟨Z3672,(R Z6899 u116 116),Z3672,Z3672⟩⟩,⟨⟨Z938,(R (R (R Z5111 u84 84) u93 93) u117 117),Z938,Z938⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5588 u96 96),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2825,(R Z6386 u108 108),Z2825,Z2825⟩,⟨Z3876,(R Z7156 u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4128 u84 84) u90 90),(R Z7357 u28 28),(R u1 Z15 1)⟩,⟨Z986,(R (R Z5141 u84 84) u102 102),Z986,Z986⟩,⟨(R u7 Z1987 7),(R Z5627 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z6444 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4415 u93 93),(R Z7644 u28 28),(R u14 Z262 14)⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨(R Z2188 u108 108),Z5772,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3202 126),(R Z6638 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z470,(R (R Z4754 u84 84) u93 93),Z470,Z470⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5391 u90 90),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u107 Z2428 107),Z6030,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3521,Z6822,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),Z4892,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R (R (R Z5510 u93 93) u96 96) u102 102),Z1820,Z1820⟩,⟨Z2652,(R Z6288 u116 116),Z2652,Z2652⟩,⟨Z3739,(R Z6992 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,(R (R Z7446 u16 16) u28 28),(R u1 Z36 1)⟩,⟨Z1080,(R Z5173 u84 84),Z1080,Z1080⟩,⟨(R u71 Z2023 71),(R Z5658 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6492,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4472 u102 102),(R Z7734 u28 28),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R (R Z5314 u90 90) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z5838,Z2262,Z2262⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6674 u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z4788 u90 90) u102 102),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u1 Z1677 1),(R Z5421 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2495,Z6068,Z2495,Z2495⟩,⟨Z3572,Z6858,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R (R Z5534 u93 93) u102 102),Z1836,Z1836⟩,⟨Z2675,(R Z6324 u16 16),Z2675,Z2675⟩,⟨Z3789,Z7059,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4300 u90 90) u117 117),(R (R Z7485 u16 16) u108 108),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z5204 u90 90) u117 117),Z1114,Z1114⟩,⟨(R u120 Z2076 120),Z5693,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6542 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4564,(R (R Z7755 u28 28) u108 108),(R u71 Z361 71)⟩,⟨(R u75 Z1375 75),(R (R Z5334 u90 90) u93 93),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2320 u61 61),Z5934,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3353,(R Z6729 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z598 u108 108),(R Z4818 u93 93),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1729,(R Z5443 u102 102),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6106,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z6887,Z3620,Z3620⟩⟩,⟨⟨Z882,(R Z5096 u84 84),Z882,Z882⟩,⟨Z1876,(R Z5564 u93 93),Z1876,Z1876⟩,⟨(R Z2744 u61 61),Z6358,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3858,(R Z7128 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4371 u93 93) u96 96),(R Z7568 u28 28),Z185⟩,⟨(R u7 Z1145 7),(R Z5245 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z5732 u102 102),Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),Z6592,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4659 u117 117),(R (R Z7813 u108 108) u116 116),(R u65 Z418 65)⟩,⟨Z1464,(R Z5358 u90 90),Z1464,Z1464⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5990 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3437,Z6793,Z3437,Z3437⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z4845 u117 117),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R Z1764 u102 102),Z5466,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2611,Z6168,Z2611,Z2611⟩,⟨Z3690,(R Z6933 u16 16),Z3690,Z3690⟩⟩,⟨⟨Z943,(R (R Z5117 u84 84) u96 96),Z943,Z943⟩,⟨Z1927,(R (R Z5594 u96 96) u117 117),Z1927,Z1927⟩,⟨(R u120 Z2857 120),(R Z6396 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3880,(R Z7163 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4152 u84 84),Z7364,(R u65 Z20 65)⟩,⟨Z1032,(R (R Z5146 u84 84) u102 102),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5633 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6452,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4427 u96 96) u102 102),(R Z7656 u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1205 u56 56),Z5290,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z5781,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u126 Z3206 126),(R Z6648 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4761 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5398 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u107 Z2440 107),(R Z6042 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3530,(R Z6837 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R Z806 u78 78),(R Z5058 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1824,(R (R Z5515 u93 93) u96 96),Z1824,Z1824⟩,⟨Z2658,(R Z6300 u16 16),Z2658,Z2658⟩,⟨Z3755,(R Z6996 u28 28),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R (R Z7450 u16 16) u28 28),(R u1 Z40 1)⟩,⟨Z1092,(R (R Z5179 u84 84) u117 117),Z1092,Z1092⟩,⟨Z2041,Z5665,Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z6508,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4500 u117 117),(R (R Z7739 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R Z1312 u28 28),(R Z5319 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2267 u43 43),(R Z5848 u117 117),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3318,(R Z6692 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z571 u11 11) u16 16) u28 28),(R Z4793 u90 90),(R (R (R Z571 u11 11) u16 16) u28 28),(R (R (R Z571 u11 11) u16 16) u28 28)⟩,⟨(R u65 Z1694 65),(R Z5426 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u108 108),Z6078,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3591,Z6864,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5080 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1848,Z1848⟩,⟨Z2682,(R Z6332 u16 16),Z2682,Z2682⟩,⟨Z3803,(R Z7070 u16 16),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4313 u93 93),Z7500,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,Z5215,Z1124,Z1124⟩,⟨(R u57 Z2100 57),Z5700,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6550 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4575 u117 117),(R (R Z7763 u28 28) u108 108),(R u71 Z365 71)⟩,⟨(R u75 Z1381 75),(R (R Z5340 u90 90) u96 96),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨Z3372,(R Z6744 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4822 u93 93) u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1740,Z5448,Z1740,Z1740⟩,⟨Z2576,Z6114,Z2576,Z2576⟩,⟨Z3644,(R Z6891 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z909,(R (R (R Z5102 u84 84) u93 93) u96 96),Z909,Z909⟩,⟨Z1888,(R Z5570 u93 93),Z1888,Z1888⟩,⟨(R u62 Z2780 62),Z6368,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3862,(R (R Z7135 u28 28) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4380 u93 93) u102 102),(R Z7588 u28 28),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1158 71),Z5253,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,(R (R Z5739 u102 102) u117 117),Z2151,Z2151⟩,⟨(R (R Z3123 u108 108) u116 116),Z6604,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4675,(R Z7825 u116 116),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5365 u90 90) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6000,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,Z6797,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),(R Z4857 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1789 u43 43),Z5471,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2619,Z6248,Z2619,Z2619⟩,⟨Z3707,(R Z6939 u16 16),Z3707,Z3707⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5122 u84 84) u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1937,(R (R Z5601 u96 96) u102 102),Z1937,Z1937⟩,⟨(R u120 Z2913 120),Z6406,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3885,(R Z7295 u16 16),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4172 u84 84),(R (R Z7401 u16 16) u28 28),(R u65 Z28 65)⟩,⟨Z1049,(R Z5152 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2010 71),(R (R Z5639 u96 96) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2950 121),Z6464,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4432 u96 96),(R Z7676 u116 116),(R u7 Z304 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5296,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2254,(R Z5819 u117 117),Z2254,Z2254⟩,⟨(R u126 Z3210 126),Z6656,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u75 Z522 75),(R Z4768 u90 90),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5404 u90 90) u117 117),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6052,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3546,(R Z6843 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5063 u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1828,(R (R Z5521 u93 93) u102 102),Z1828,Z1828⟩,⟨(R Z2662 u116 116),(R Z6308 u16 16),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3762,(R Z7005 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4264 u90 90) u96 96),(R (R Z7457 u16 16) u108 108),(R u1 Z44 1)⟩,⟨(R Z1101 u30 30),(R (R Z5188 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2054 u56 56),Z5670,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6520 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4532 u102 102),(R Z7743 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1359,(R (R Z5323 u90 90) u117 117),Z1359,Z1359⟩,⟨Z2304,(R Z5864 u117 117),Z2304,Z2304⟩,⟨Z3326,(R Z6704 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u75 Z575 75),Z4801,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u65 Z1701 65),(R (R Z5432 u96 96) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z6086 u108 108),Z2507,Z2507⟩,⟨Z3596,(R Z6872 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z864,(R (R (R Z5084 u84 84) u90 90) u117 117),Z864,Z864⟩,⟨(R Z1866 u108 108),(R Z5545 u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2692 u56 56),(R (R Z6342 u16 16) u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3820,(R Z7076 u16 16),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z160,Z4321,Z7516,Z160⟩,⟨Z1128,(R Z5227 u93 93),Z1128,Z1128⟩,⟨(R u121 Z2115 121),(R Z5711 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R (R Z6562 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4628,(R (R Z7768 u28 28) u116 116),(R u71 Z369 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5345 u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2347,(R Z5972 u16 16),Z2347,Z2347⟩,⟨Z3382,Z6770,Z3382,Z3382⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4830 u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1753,(R Z5454 u102 102),Z1753,Z1753⟩,⟨Z2584,Z6136,Z2584,Z2584⟩,⟨Z3651,Z6895,Z3651,Z3651⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5107 u84 84) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5577 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u62 Z2792 62),Z6378,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3868,Z7147,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4399 u93 93),(R Z7592 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5261 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,(R (R Z5748 u102 102) u117 117),Z2161,Z2161⟩,⟨(R u62 Z3191 62),Z6618,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z440,Z4687,(R (R Z7838 u108 108) u116 116),Z440⟩,⟨(R u63 Z1557 63),(R (R Z5371 u90 90) u102 102),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2403,Z6010,Z2403,Z2403⟩,⟨Z3491,Z6806,Z3491,Z3491⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4863,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u107 Z1796 107),Z5488,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2626,Z6260,Z2626,Z2626⟩,⟨Z3713,(R (R Z6944 u16 16) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z971,(R Z5128 u84 84),Z971,Z971⟩,⟨Z1945,(R Z5609 u96 96),Z1945,Z1945⟩,⟨(R u120 (R Z2925 u116 116) 120),Z6416,(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩,⟨(R Z3988 u90 90),(R Z7301 u16 16),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35961 ok35961)
