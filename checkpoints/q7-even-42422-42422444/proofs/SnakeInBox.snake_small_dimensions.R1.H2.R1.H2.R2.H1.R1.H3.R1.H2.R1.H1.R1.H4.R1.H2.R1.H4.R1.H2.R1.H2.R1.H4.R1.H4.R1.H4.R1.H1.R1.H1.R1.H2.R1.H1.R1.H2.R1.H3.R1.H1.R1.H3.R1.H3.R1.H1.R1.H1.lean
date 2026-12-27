import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s20851 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7527046286976412385308) (lf 90117) (lf 90117)) (node (lf 1053936882281627786) (lf 138001461116940) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 66526426865737) (lf 130854635896942) (lf 66526426865737) (lf 66526426865737)) (lf 3293455)) (node (node (lf 1400971) (lf 15435874362) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925158) (lf 1130534359763107882) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 778329) (lf 3318163)) (node (node (lf 14161240211) (lf 8412670155297269645356) (lf 14161240211) (lf 14161240211)) (node (lf 99135754527527676485877828) (lf 792708305905909768) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742765) (lf 1116978478555529244)) (node (node (lf 253979) (lf 1117009263874179136) (lf 253979) (lf 253979)) (node (lf 14027448525) (lf 972878684648833046) (lf 14027448525) (lf 14027448525)) (lf 8121147447) (lf 16643981336))) (node (node (node (lf 1597575) (lf 1053928081825677340) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 1130496975025029142) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 972891881472720976) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 7527046280383705464964) (lf 128656283091016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362575901) (lf 16845881414) (lf 4362575901) (lf 4362575901)) (lf 15772442819) (lf 3391859)) (node (node (lf 47832447000599) (lf 1035927976698970166) (lf 47832447000599) (lf 47832447000599)) (node (lf 129206375243971) (lf 74773770567688) (lf 129206375243971) (lf 129206375243971)) (lf 61030076833871) (lf 1116987274916986924)) (node (node (lf 532509) (lf 8043744296414825070664) (lf 532509) (lf 532509)) (node (lf 14295916691) (lf 855777398694952996) (lf 14295916691) (lf 14295916691)) (lf 140754200477912) (lf 112155286831128))) (node (node (node (lf 4630814725) (lf 8043699236229295472668) (lf 4630814725) (lf 4630814725)) (node (lf 16040583343) (lf 138001461231642) (lf 16040583343) (lf 16040583343)) (node (lf 6241869853) (lf 114356189265990) (lf 6241869853) (lf 6241869853)) (lf 3522875)) (node (node (lf 1302663) (lf 126459138850916) (lf 1302663) (lf 1302663)) (node (lf 15235375299) (lf 1130517869235929162) (lf 15235375299) (lf 15235375299)) (lf 61029942616135) (lf 3539325)) (node (node (lf 5972893719) (lf 126450682822714) (lf 5972893719) (lf 5972893719)) (node (lf 121510062301387) (lf 855774098549407756) (lf 121510062301387) (lf 121510062301387)) (lf 16040730801) (lf 1117004867103031372)) (node (node (lf 15235113123) (lf 9150639019429028773972) (lf 15235113123) (lf 15235113123)) (node (lf 121510599237781) (lf 91264163282982) (lf 121510599237781) (lf 121510599237781)) (lf 140754267504860) (lf 963886874261880856))) (node (node (node (lf 79791760533807327459983364) (lf 136350985551916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12349489316) (lf 138001461329958) (lf 12349489316) (lf 12349489316)) (lf 6376087631) (lf 3293515)) (node (node (lf 663569) (lf 1116987273641410604) (lf 663569) (lf 663569)) (node (lf 44535120453701) (lf 828744803935240200) (lf 44535120453701) (lf 44535120453701)) (lf 1621361843598295112) (lf 9060171800)) (node (node (lf 8043492070650799079562) (lf 918844280247222336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6375989323) (lf 6493929535256949604372) (lf 6375989323) (lf 6375989323)) (lf 2023635) (lf 1026906483658555416)) (node (node (lf 88859811120685952352403462) (lf 1130500272620437512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9076798002144061571222) (lf 104465954111536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795) (lf 100066027552796)))) (node (node (node (node (lf 286731) (lf 9150359765465805717532) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 1130534357749841932) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286937) (lf 118759604551750) (lf 5973286937) (lf 5973286937)) (lf 3211543)) (node (node (lf 80999653353768227677749252) (lf 14227767360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653868811560468630) (lf 1130514568956166192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1859683) (lf 3490145)) (node (node (lf 46731190542357) (lf 8486529189186280128556) (lf 46731190542357) (lf 46731190542357)) (node (lf 13960290440) (lf 972878683709308936) (lf 13960290440) (lf 13960290440)) (lf 1941739) (lf 11543085067)) (node (node (lf 6375596059) (lf 1035947767908483136) (lf 6375596059) (lf 6375596059)) (node (lf 14027432081) (lf 999903580947988502) (lf 14027432081) (lf 14027432081)) (lf 16712130791) (lf 918828887084204056))) (node (node (node (lf 1597603) (lf 954848888547180572) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 137998776172566) (lf 3154468903) (lf 3154468903)) (node (lf 122610379350219) (lf 122058542219358) (lf 122610379350219) (lf 122610379350219)) (lf 3260715)) (node (node (lf 647179) (lf 126457528238156) (lf 647179) (lf 647179)) (node (lf 12819284126) (lf 16845881448) (lf 12819284126) (lf 12819284126)) (lf 57731139018789) (lf 3424633)) (node (node (lf 84023517546408279781031942) (lf 7896125297933001785398) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8634004080183119200394) (lf 972852292208869384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449927727) (lf 112159514787904)) (node (node (lf 1335331) (lf 8486529204579442917448) (lf 1335331) (lf 1335331)) (node (lf 14698569923) (lf 104465954013220) (lf 14698569923) (lf 14698569923)) (lf 140754200232120) (lf 128649974513688))) (node (node (node (lf 10000375941) (lf 8634103132980131954716) (lf 10000375941) (lf 10000375941)) (node (lf 11879702701) (lf 1130517866014703642) (lf 11879702701) (lf 11879702701)) (node (lf 6241820749) (lf 122052770775110) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 1695903) (lf 136354877866086) (lf 1695903) (lf 1695903)) (node (lf 55530505183301) (lf 1130525566220091472) (lf 55530505183301) (lf 55530505183301)) (lf 131407143526567) (lf 3441023)) (node (node (lf 1269787) (lf 981894675969933370) (lf 1269787) (lf 1269787)) (node (lf 1062970472298815690) (lf 7969759128750899150860) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 140753462198448) (lf 1035947770123173978)) (node (node (lf 125905692565667) (lf 9150566962934502342742) (lf 125905692565667) (lf 125905692565667)) (node (lf 120960574963860) (lf 8191327237512327004198) (lf 120960574963860) (lf 120960574963860)) (lf 25636552798) (lf 1117009263874179096))) (node (node (node (lf 79174032212100) (lf 112162400469046) (lf 79174032212100) (lf 79174032212100)) (node (lf 1499191) (lf 1130517866820010022) (lf 1499191) (lf 1499191)) (lf 778271) (lf 3244369)) (node (node (lf 11879456905) (lf 1026915279751872556) (lf 11879456905) (lf 11879456905)) (node (lf 57729796874311) (lf 8191029983444245594120) (lf 57729796874311) (lf 57729796874311)) (lf 13355938164705535475786) (lf 112159246352408)) (node (node (lf 1286173) (lf 1026930672914726976) (lf 1286173) (lf 1286173)) (node (lf 7449862223) (lf 855774099086278676) (lf 7449862223) (lf 7449862223)) (lf 2056371) (lf 11543085080)) (node (node (lf 1035923583015338118) (lf 1130514566271811592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1777753) (lf 936853187909517360) (lf 1777753) (lf 1777753)) (lf 3211529) (lf 112160655638556)))) (node (node (node (node (lf 548899) (lf 8043600157037493141532) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 1130496974890811412) (lf 97318390292621) (lf 97318390292621)) (node (lf 136903762043093) (lf 114361960628292) (lf 136903762043093) (lf 136903762043093)) (lf 3162395)) (node (node (lf 112710479126669) (lf 15435874368) (lf 112710479126669) (lf 112710479126669)) (node (lf 32439015923739) (lf 1130534360165761072) (lf 32439015923739) (lf 32439015923739)) (lf 7181492323) (lf 3228009)) (node (node (lf 14295408787) (lf 100059853570102) (lf 14295408787) (lf 14295408787)) (node (lf 1663051) (lf 104462732017672) (lf 1663051) (lf 1663051)) (lf 1941733) (lf 13422878792)) (node (node (lf 14966579355) (lf 1117019159478976576) (lf 14966579355) (lf 14966579355)) (node (lf 5839167571) (lf 82470351962134) (lf 5839167571) (lf 5839167571)) (lf 16577781943) (lf 1116987273641295896))) (node (node (node (lf 1409359877) (lf 1035913683047809052) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 1130525562327777302) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029675162) (lf 118753161953348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244337)) (node (node (lf 1187979) (lf 125358553464916) (lf 1187979) (lf 1187979)) (node (lf 175926223011888) (lf 7852589124) (lf 175926223011888) (lf 175926223011888)) (lf 107598678076771388835266596) (lf 3539321)) (node (node (lf 819742003734659206) (lf 8486529194683838267446) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1679437) (lf 936823496263729160) (lf 1679437) (lf 1679437)) (lf 16040943791) (lf 136348502523968)) (node (node (lf 11208532131) (lf 8486457149184428113996) (lf 11208532131) (lf 11208532131)) (node (lf 46734814781461) (lf 972881984123240484) (lf 46734814781461) (lf 46734814781461)) (lf 761917) (lf 963880277192015896))) (node (node (node (lf 73735) (lf 11543248940) (lf 73735) (lf 73735)) (node (lf 1499315) (lf 1130494776941264932) (lf 1499315) (lf 1499315)) (node (lf 14832853197) (lf 1071975465952804952) (lf 14832853197) (lf 14832853197)) (lf 3162439)) (node (node (lf 1140957193) (lf 8412535047308448284716) (lf 1140957193) (lf 1140957193)) (node (lf 97926681079912863791333380) (lf 5682227753418909384712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130857387704486) (lf 1105931)) (node (node (lf 50031738740763) (lf 963882476215304250) (lf 50031738740763) (lf 50031738740763)) (node (lf 1062970472097464460) (lf 972878683977744396) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140753327751344) (lf 1117021359777448042)) (node (node (lf 125905692565637) (lf 137998776573974) (lf 125905692565637) (lf 125905692565637)) (node (lf 48934106488855) (lf 855780697632538666) (lf 48934106488855) (lf 48934106488855)) (lf 3187075) (lf 1117010363385823256))) (node (node (node (lf 109960827576454) (lf 126456051843126) (lf 109960827576454) (lf 109960827576454)) (node (lf 101717107957927) (lf 1130500274902138922) (lf 101717107957927) (lf 101717107957927)) (lf 122610245099679) (lf 3424597)) (node (node (lf 1543675923) (lf 7822320301741961707564) (lf 1543675923) (lf 1543675923)) (node (lf 57729259986953) (lf 738665112659066888) (lf 57729259986953) (lf 57729259986953)) (lf 129207851638955) (lf 125353386082328)) (node (node (lf 1946329101) (lf 963882476215304256) (lf 1946329101) (lf 1946329101)) (node (lf 14966972619) (lf 936853186030469140) (lf 14966972619) (lf 14966972619)) (lf 1126035161941164210) (lf 13422362648)) (node (node (lf 58827831877675) (lf 137997836943368) (lf 58827831877675) (lf 58827831877675)) (node (lf 48934106603545) (lf 96764003139632) (lf 48934106603545) (lf 48934106603545)) (lf 3178765) (lf 125354795368476)))) (node (node (node (node (lf 1335429) (lf 918820090991296540) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907620) (lf 1130534358286712852) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311374647496) (lf 118760007204934) (lf 119311374647496) (lf 119311374647496)) (lf 3162407)) (node (node (lf 112711552835717) (lf 116561655005256) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575931) (lf 138003608961118) (lf 4362575931) (lf 4362575931)) (lf 15369789603) (lf 3285391)) (node (node (lf 14295408773) (lf 918834384642506806) (lf 14295408773) (lf 14295408773)) (node (lf 99740291233317385855918090) (lf 104462732296200) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15906676909) (lf 15436144742)) (node (node (lf 999903581552459926) (lf 8043735289215570313288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6107619411) (lf 972859989864153110) (lf 6107619411) (lf 6107619411)) (lf 1693419988264583272) (lf 4295442456))) (node (node (node (lf 2483134469) (lf 8043681221830785957916) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 1130494776270176282) (lf 12819226795) (lf 12819226795)) (node (lf 1810525) (lf 114356189265988) (lf 1810525) (lf 1810525)) (lf 3424567)) (node (node (lf 1695889) (lf 126458199326806) (lf 1695889) (lf 1695889)) (node (lf 5033746499) (lf 138003608223814) (lf 5033746499) (lf 5033746499)) (lf 15369781412) (lf 3391869)) (node (node (lf 1677910037) (lf 116553870213178) (lf 1677910037) (lf 1677910037)) (node (lf 59928551710733) (lf 1071931485487693832) (lf 59928551710733) (lf 59928551710733)) (lf 16040960209) (lf 1117002667811340360)) (node (node (lf 11476983971) (lf 9150639015030982262860) (lf 11476983971) (lf 11476983971)) (node (lf 102762974726248130400518164) (lf 104464745283622) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2056413) (lf 954875276826345496))) (node (node (node (lf 1122439) (lf 119858310889516) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 1130525563267301412) (lf 12282388627) (lf 12282388627)) (lf 14832738461) (lf 3293511)) (node (node (lf 139273) (lf 918828887084318764) (lf 139273) (lf 139273)) (node (lf 98531217785703672605851654) (lf 7674512142180183867400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755045) (lf 1105944)) (node (node (lf 87421711769747) (lf 1035947767908483130) (lf 87421711769747) (lf 87421711769747)) (node (lf 5436465223) (lf 76970512121868) (lf 5436465223) (lf 5436465223)) (lf 679987) (lf 85766202163224)) (node (node (lf 56628540137507) (lf 1130488177992351752) (lf 56628540137507) (lf 56628540137507)) (node (lf 135804653084887) (lf 104465013702698) (lf 135804653084887) (lf 135804653084887)) (lf 3293443) (lf 1053968763756265496))) (node (node (node (lf 352267) (lf 13690830906) (lf 352267) (lf 352267)) (node (lf 105015642841255) (lf 138000118366250) (lf 105015642841255) (lf 105015642841255)) (lf 122609909481630) (lf 3490135)) (node (node (lf 10403094675) (lf 7896125292435443646508) (lf 10403094675) (lf 10403094675)) (node (lf 48933166948361) (lf 747672311913824264) (lf 48933166948361) (lf 48933166948361)) (lf 9224435015574619766954) (lf 136348502523928)) (node (node (lf 120956816408716) (lf 1117004865827602496) (lf 120956816408716) (lf 120956816408716)) (node (lf 5436465225) (lf 81370840350740) (lf 5436465225) (lf 5436465225)) (lf 2023543) (lf 14630469656)) (node (node (lf 129204361732267) (lf 1130488178260787212) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526426882073) (lf 114361961480272) (lf 66526426882073) (lf 66526426882073)) (lf 3162383) (lf 6715389547731715719196))))) (node (node (node (node (node (lf 155653) (lf 8043555121041219354652) (lf 155653) (lf 155653)) (node (lf 1053937981793255562) (lf 137998105100300) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972287513) (lf 12348604484) (lf 48933972287513) (lf 48933972287513)) (lf 3326223)) (node (node (lf 1663115) (lf 15704342586) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925142) (lf 138001058758704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 778321) (lf 3375457)) (node (node (lf 7748434236364146507923) (lf 8634031084182186917932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 119311039013001) (lf 104465953783816) (lf 119311039013001) (lf 119311039013001)) (lf 7315693645) (lf 1116978478823964700)) (node (node (lf 253975) (lf 981902372551442496) (lf 253975) (lf 253975)) (node (lf 14027448521) (lf 104463671525398) (lf 14027448521) (lf 14027448521)) (lf 974951) (lf 819749693805658136))) (node (node (node (lf 1204363) (lf 1116978477548388380) (lf 1204363) (lf 1204363)) (node (lf 3288719403) (lf 1130500273559961622) (lf 3288719403) (lf 3288719403)) (node (lf 12765570287955625001034) (lf 114361960824912) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326247)) (node (node (lf 7527046286980775231620) (lf 116561923440716) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094009373) (lf 138002266832970) (lf 4094009373) (lf 4094009373)) (lf 15772442787) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 7896107283534492270646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 129207314784459) (lf 1071931485487398920) (lf 129207314784459) (lf 129207314784459)) (lf 7449960527) (lf 128652189450298)) (node (node (lf 204817) (lf 9150548940839411433544) (lf 204817) (lf 204817)) (node (lf 14698602707) (lf 7969759141945038684196) (lf 14698602707) (lf 14698602707)) (lf 140754200477880) (lf 116553870213144))) (node (node (node (lf 9463472261) (lf 8412634117704157593628) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 137999044608026) (lf 1450033) (lf 1450033)) (node (lf 761941) (lf 999917870841004102) (lf 761941) (lf 761941)) (lf 3350935)) (node (node (lf 1433735) (lf 128658162139236) (lf 1433735) (lf 1433735)) (node (lf 124258908455107) (lf 1130525565817438282) (lf 124258908455107) (lf 124258908455107)) (lf 61029942616103) (lf 3359103)) (node (node (lf 1677893641) (lf 128649974513722) (lf 1677893641) (lf 1677893641)) (node (lf 114912724082829) (lf 7969732107153134878732) (lf 114912724082829) (lf 114912724082829)) (lf 15906513073) (lf 981902375571374166)) (node (node (lf 1351717) (lf 8412697199984778100822) (lf 1351717) (lf 1351717)) (node (lf 120960776315090) (lf 91266444984358) (lf 120960776315090) (lf 120960776315090)) (lf 7986864223) (lf 1026937269984591896))) (node (node (node (lf 9740205138888510980100) (lf 12214288438) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12349489300) (lf 137999849914406) (lf 12349489300) (lf 12349489300)) (lf 778331) (lf 3391821)) (node (node (lf 9731940489) (lf 900814488306450476) (lf 9731940489) (lf 9731940489)) (node (lf 48933166964805) (lf 675614715459846152) (lf 48933166964805) (lf 48933166964805)) (lf 1925227) (lf 9060220952)) (node (node (lf 981871590655615114) (lf 954873077803057216) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 7449731147) (lf 855766402504769556) (lf 7449731147) (lf 7449731147)) (lf 2023603) (lf 1035913683047514136)) (node (node (lf 127005875298467) (lf 138001058430984) (lf 127005875298467) (lf 127005875298467)) (node (lf 1108004270019068054) (lf 972878686393663536) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3547567) (lf 10469457948)))) (node (node (node (node (lf 548875) (lf 819740897981153308) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 1130485979774369812) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901657) (lf 122058139484230) (lf 8120901657) (lf 8120901657)) (lf 3227927)) (node (node (lf 81000833945388945089052676) (lf 14362001472) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711622839) (lf 1130517867491098672) (lf 16711622839) (lf 16711622839)) (lf 6913040483) (lf 3514795)) (node (node (lf 10182728842672787832836) (lf 8634103141776224976940) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14497161352) (lf 101164197412872) (lf 14497161352) (lf 14497161352)) (lf 15906726117) (lf 11543863340)) (node (node (lf 6375596055) (lf 1053962166686400576) (lf 6375596055) (lf 6375596055)) (node (lf 14027399313) (lf 104463671820310) (lf 14027399313) (lf 14027399313)) (lf 16712130775) (lf 954857684640038936))) (node (node (node (lf 7158066364012550996100) (lf 963856087936139292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468971) (lf 137998776188950) (lf 7449468971) (lf 7449468971)) (node (lf 121510733439131) (lf 130854635290728) (lf 121510733439131) (lf 121510733439131)) (lf 3309867)) (node (node (lf 385055) (lf 136353133035596) (lf 385055) (lf 385055)) (node (lf 12819218590) (lf 138004682752110) (lf 12819218590) (lf 12819218590)) (lf 107598678076773038304280644) (lf 3449251)) (node (node (lf 100615985488019) (lf 8043699250522946633782) (lf 100615985488019) (lf 100615985488019)) (node (lf 8634058124478226456714) (lf 999873890375745544) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 13503516619794991923246) (lf 117656804573248)) (node (node (lf 2617548835) (lf 8634112164368642523208) (lf 2617548835) (lf 2617548835)) (node (lf 14698569875) (lf 104464611049508) (lf 14698569875) (lf 14698569875)) (lf 2056427) (lf 136347495432216))) (node (node (node (lf 11074117765) (lf 8634112140179386712092) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 1130525562596212762) (lf 11879686289) (lf 11879686289)) (node (lf 6241820701) (lf 1071978764487606342) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 1695919) (lf 136355146301546) (lf 1695919) (lf 1695919)) (node (lf 55531042054213) (lf 138002668781648) (lf 55531042054213) (lf 55531042054213)) (lf 135805726941351) (lf 3506559)) (node (node (lf 32437539397651) (lf 1035937872303685690) (lf 32437539397651) (lf 32437539397651)) (node (lf 990906280989769868) (lf 855780695619272716) (lf 990906280989769868) (lf 990906280989769868)) (lf 130857723101360) (lf 1035947770391609434)) (node (node (lf 15369281699) (lf 9150639020528540401750) (lf 15369281699) (lf 15369281699)) (node (lf 120960776315028) (lf 972868785957175334) (lf 120960776315028) (lf 120960776315028)) (lf 25636487262) (lf 981902372551442456))) (node (node (node (lf 900799099506311300) (lf 116560447045686) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1396180759362289702) (lf 1130525563401519142) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 6376087639) (lf 3342673)) (node (node (lf 14026940553) (lf 1035922479140831276) (lf 14026940553) (lf 14026940553)) (node (lf 44535120453641) (lf 675614717875765256) (lf 44535120453641) (lf 44535120453641)) (lf 13355929156955920744490) (lf 116557292929048)) (node (node (lf 1946378261) (lf 1035937872303685696) (lf 1946378261) (lf 1946378261)) (node (lf 14027448523) (lf 855780696156143636) (lf 14027448523) (lf 14027448523)) (lf 1859795) (lf 12214255640)) (node (node (lf 1035927981061849222) (lf 1130517864806744072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973401685) (lf 972881984928546864) (lf 5973401685) (lf 5973401685)) (lf 3227913) (lf 116558702215196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486322014807327686684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 138001058529300) (lf 95119232770189) (lf 95119232770189)) (node (lf 136903762043081) (lf 118760007204932) (lf 136903762043081) (lf 136903762043081)) (lf 3195163)) (node (node (lf 112711552868493) (lf 15704342592) (lf 112711552868493) (lf 112711552868493)) (node (lf 1414163272303001642) (lf 16845881528) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 15504023779) (lf 3342697)) (node (node (lf 10537312389) (lf 900819985864540214) (lf 10537312389) (lf 10537312389)) (node (lf 58829979623499) (lf 936853185225162760) (lf 58829979623499) (lf 58829979623499)) (lf 1941709) (lf 14228185172)) (node (node (lf 12819095703) (lf 7822338331533634011208) (lf 12819095703) (lf 12819095703)) (node (lf 6107603027) (lf 936831191234428950) (lf 6107603027) (lf 6107603027)) (lf 16577650871) (lf 100059853537304))) (node (node (node (lf 2483101701) (lf 1053928081825726492) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 137998776467478) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029609626) (lf 122052099489860) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309873)) (node (node (lf 1187975) (lf 126458065109076) (lf 1187975) (lf 1187975)) (node (lf 1597507) (lf 138002265882694) (lf 1597507) (lf 1597507)) (lf 107598678076773038304034852) (lf 3187075)) (node (node (lf 963857191810515078) (lf 8634103147273783115830) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 44535388921925) (lf 8191327221019652587528) (lf 44535388921925) (lf 44535388921925)) (lf 16040911055) (lf 963880280480464968)) (node (node (lf 11476967587) (lf 8634031101774372962380) (lf 11476967587) (lf 11476967587)) (node (lf 102762974726248130400632900) (lf 104464611344420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1711431637323710524) (lf 981894675969933336))) (node (node (node (lf 188423) (lf 109962706092076) (lf 188423) (lf 188423)) (node (lf 1466531) (lf 1130496975964553252) (lf 1466531) (lf 1466531)) (node (lf 14832853149) (lf 1071978764487688286) (lf 14832853149) (lf 14832853149)) (lf 3211591)) (node (node (lf 139277) (lf 8633895976193365557292) (lf 139277) (lf 139277)) (node (lf 47834058006599) (lf 630578719320277000) (lf 47834058006599) (lf 47834058006599)) (lf 135255434215590) (lf 126452897726475)) (node (node (lf 50031738707987) (lf 981896874993221690) (lf 50031738707987) (lf 50031738707987)) (node (lf 1062970472298815628) (lf 104463000436748) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 974947) (lf 10469212184)) (node (node (lf 15369281669) (lf 16845881461) (lf 15369281669) (lf 15369281669)) (node (lf 52232641372183) (lf 7969786166841337839658) (lf 52232641372183) (lf 52232641372183)) (lf 3195139) (lf 1035947767908483096))) (node (node (node (lf 1138699) (lf 128655075131446) (lf 1138699) (lf 1138699)) (node (lf 105015777091751) (lf 138001058709546) (lf 105015777091751) (lf 105015777091751)) (lf 122610177982670) (lf 3473749)) (node (node (lf 1812111379) (lf 8412616112101741101100) (lf 1812111379) (lf 1812111379)) (node (lf 57729796874309) (lf 828753600028393480) (lf 57729796874309) (lf 57729796874309)) (lf 9224444023324234498250) (lf 126452897726488)) (node (node (lf 86322065875085) (lf 981896874993221696) (lf 86322065875085) (lf 86322065875085)) (node (lf 16040714443) (lf 972881983049498644) (lf 16040714443) (lf 16040714443)) (lf 991349) (lf 13690830872)) (node (node (lf 58827831894059) (lf 1130534357481406472) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973401673) (lf 8191327243009885143088) (lf 5973401673) (lf 5973401673)) (lf 3195149) (lf 126454307012636)))) (node (node (node (node (lf 1597573) (lf 954848888547131420) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907596) (lf 1130488178931875862) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136354006221012) (lf 122058542137414) (lf 136354006221012) (lf 136354006221012)) (lf 3211559)) (node (node (lf 112711552966797) (lf 117661166649416) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124077) (lf 16845832296) (lf 4094124077) (lf 4094124077)) (lf 15772475619) (lf 3342703)) (node (node (lf 954848892909928580) (lf 954863182198341686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99740291233317385788735498) (lf 74771488866312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15906480301) (lf 15435874315)) (node (node (lf 532511) (lf 8486457146985404858440) (lf 532511) (lf 532511)) (node (lf 14430150867) (lf 999903581216423962) (lf 14430150867) (lf 14430150867)) (lf 1693419988264583256) (lf 109955995090968))) (node (node (node (lf 4630618117) (lf 8412616103305648078876) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 1130496975293464602) (lf 16040452267) (lf 16040452267)) (node (lf 761947) (lf 118754235842628) (lf 761947) (lf 761947)) (lf 3522871)) (node (node (lf 1302667) (lf 136353804124246) (lf 1302667) (lf 1302667)) (node (lf 5570650179) (lf 7852589126) (lf 5570650179) (lf 5570650179)) (lf 129757741858980) (lf 3416479)) (node (node (lf 13745439023113) (lf 117653516058682) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535388872717) (lf 855765302456254476) (lf 44535388872717) (lf 44535388872717)) (lf 16040960177) (lf 963882479503720524)) (node (node (lf 12013854883) (lf 9150548947436481200212) (lf 12013854883) (lf 12013854883)) (node (lf 121510599237843) (lf 936853187238428710) (lf 121510599237843) (lf 121510599237843)) (lf 2105581) (lf 963882476215304216))) (node (node (node (lf 1237127) (lf 125355869110316) (lf 1237127) (lf 1237127)) (node (lf 12416606373) (lf 1130534359360454692) (lf 12416606373) (lf 12416606373)) (lf 995415378645057692) (lf 3342663)) (node (node (lf 3288473609) (lf 954857684640153644) (lf 3288473609) (lf 3288473609)) (node (lf 98531217821735768226848774) (lf 7969660047360073564168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 57731273498697) (lf 196619)) (node (node (lf 120407194837147) (lf 1053962166686400570) (lf 120407194837147) (lf 120407194837147)) (node (lf 6376005711) (lf 76972793839628) (lf 6376005711) (lf 6376005711)) (lf 13651122103079349665842) (lf 900805692213133336)) (node (node (lf 10846928735012479320070) (lf 1130493675550572552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 122610110881943) (lf 104465013719082) (lf 122610110881943) (lf 122610110881943)) (lf 3318163) (lf 1117019159478976536))) (node (node (node (lf 614411) (lf 14227767354) (lf 614411) (lf 614411)) (node (lf 100617327796375) (lf 1130514568553513002) (lf 100617327796375) (lf 100617327796375)) (lf 1004422578034032798) (lf 3359067)) (node (node (lf 14161191059) (lf 8412634126500250615852) (lf 14161191059) (lf 14161191059)) (node (lf 57729259970569) (lf 765686708141637640) (lf 57729259970569) (lf 57729259970569)) (lf 1941613) (lf 136348770959384)) (node (node (lf 990878240020267148) (lf 963886874261880896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436448841) (lf 855774099220496406) (lf 5436448841) (lf 5436448841)) (lf 991351) (lf 15301640216)) (node (node (lf 129204227498147) (lf 1130494775330652172) (lf 129204227498147) (lf 129204227498147)) (node (lf 5973385289) (lf 118760007991384) (lf 5973385289) (lf 5973385289)) (lf 3211535) (lf 774704901707366428))))) (node (node (node (node (node (lf 286725) (lf 8412490002516081475612) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 999876090942701580) (lf 1417261) (lf 1417261)) (node (lf 66526426865689) (lf 118759604551748) (lf 66526426865689) (lf 66526426865689)) (lf 3195157)) (node (node (lf 1155085) (lf 13422362688) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 138001461411888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 729169) (lf 3408225)) (node (node (lf 1220629) (lf 8412697176895033917484) (lf 1220629) (lf 1220629)) (node (lf 14497218761) (lf 101164197117960) (lf 14497218761) (lf 14497218761)) (lf 7315693613) (lf 11543085063)) (node (node (lf 778271) (lf 1035945568885194816) (lf 778271) (lf 778271)) (node (lf 14027432137) (lf 936853186164686870) (lf 14027432137) (lf 14027432137)) (lf 974935) (lf 94562295316504))) (node (node (node (lf 1335443) (lf 900805692213428252) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 138001058545686) (lf 3288719399) (lf 3288719399)) (node (lf 12765570287955625000986) (lf 999917877283504216) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195179)) (node (node (lf 253969) (lf 117661435084876) (lf 253969) (lf 253969)) (node (lf 105015575691422) (lf 138002669486160) (lf 105015575691422) (lf 105015575691422)) (lf 1876069) (lf 3375481)) (node (node (lf 84023517438318590189256710) (lf 8486403093894271664182) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 129207314800843) (lf 909801896486158344) (lf 129207314800843) (lf 129207314800843)) (lf 7449960495) (lf 136348770959418)) (node (node (lf 532505) (lf 8412697192288196706376) (lf 532505) (lf 532505)) (node (lf 14430134467) (lf 855780697229885476) (lf 14430134467) (lf 14430134467)) (lf 1153058410315055288) (lf 117653516058648))) (node (node (node (lf 10000343173) (lf 8486484144393913319452) (lf 10000343173) (lf 10000343173)) (node (lf 1369121227842879504) (lf 137999044624410) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 761933) (lf 118754235842630) (lf 761933) (lf 761933)) (lf 3408193)) (node (node (lf 1695879) (lf 136354743648356) (lf 1695879) (lf 1695879)) (node (lf 55530236715075) (lf 1130534361910591562) (lf 55530236715075) (lf 55530236715075)) (lf 57731273252903) (lf 3383707)) (node (node (lf 5972893717) (lf 954873077803057210) (lf 5972893717) (lf 5972893717)) (node (lf 121509793849485) (lf 855777397084340236) (lf 121509793849485) (lf 121509793849485)) (lf 17248690353) (lf 1026938371845161046)) (node (node (lf 1315075282931302404) (lf 8486484176279750525014) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 990910679573217428) (lf 999890383050162214) (lf 990910679573217428) (lf 990910679573217428)) (lf 210014640652382) (lf 1035944469373550616))) (node (node (node (lf 9740205143287027277830) (lf 12214337590) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11946721428) (lf 137999849930790) (lf 11946721428) (lf 11946721428)) (lf 778327) (lf 3457357)) (node (node (lf 11879456909) (lf 918828887084367916) (lf 11879456909) (lf 11879456909)) (node (lf 57729259987013) (lf 675614715594063880) (lf 57729259987013) (lf 57729259987013)) (lf 61030211084331) (lf 9328656408)) (node (node (lf 981870491076804746) (lf 963880277192015936) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6375989319) (lf 675621314945531924) (lf 6375989319) (lf 6375989319)) (lf 2056419) (lf 1053928081825431576)) (node (node (lf 127005875364007) (lf 138001461084168) (lf 127005875364007) (lf 127005875364007)) (node (lf 1108007568621101206) (lf 104465416355888) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3383707) (lf 10469507100)))) (node (node (node (node (lf 286739) (lf 819740898383806492) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1130488178797658132) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426767385) (lf 12348883014) (lf 66526426767385) (lf 66526426767385)) (lf 3277079)) (node (node (lf 81000834017446539126980612) (lf 14630469696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16644513974) (lf 1130525564072607792) (lf 16644513974) (lf 16644513974)) (lf 7181475939) (lf 3391845)) (node (node (lf 10537312403) (lf 9150611975841031946284) (lf 10537312403) (lf 10537312403)) (node (lf 118761216090248) (lf 1071957875511640072) (lf 118761216090248) (lf 118761216090248)) (lf 15906726093) (lf 1105984)) (node (node (lf 10671579287) (lf 1117012562409111616) (lf 10671579287) (lf 10671579287)) (node (lf 941365585509941392) (lf 82468070260758) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712130743) (lf 1026915279751708696))) (node (node (node (lf 1089541) (lf 981870486714056732) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 1130514567211335702) (lf 7449468967) (lf 7449468967)) (node (lf 121510733373595) (lf 111055641034820) (lf 121510733373595) (lf 121510733373595)) (lf 3178801)) (node (node (lf 647199) (lf 117661971955796) (lf 647199) (lf 647199)) (node (lf 105015575691422) (lf 16844898372) (lf 105015575691422) (lf 105015575691422)) (lf 107598678076773038304280612) (lf 3473785)) (node (node (lf 118209782145171) (lf 8486421108292781178934) (lf 118209782145171) (lf 118209782145171)) (node (lf 8634058123378647646346) (lf 74773770584072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040943847) (lf 126450682822667)) (node (node (lf 2885984291) (lf 7896161338824648720460) (lf 2885984291) (lf 2885984291)) (node (lf 8043744303020015894674) (lf 104464611065892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056411) (lf 918844280247222296))) (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (node (lf 97318457409680) (lf 137999044902938) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241755165) (lf 130849266532422) (lf 6241755165) (lf 6241755165)) (lf 3227973)) (node (node (lf 7600842271574581133446) (lf 819749694074175532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 55531042086981) (lf 138003608305758) (lf 55531042086981) (lf 55531042086981)) (lf 135255904018658) (lf 3539327)) (node (node (lf 50029725442067) (lf 1117002666804314170) (lf 50029725442067) (lf 50029725442067)) (node (lf 1062963875027697804) (lf 7969786150348663422988) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1153052362329948336) (lf 1053962166686400519)) (node (node (lf 11611185285) (lf 8634112174264247173210) (lf 11611185285) (lf 11611185285)) (node (lf 1761367) (lf 999890383721447462) (lf 1761367) (lf 1761367)) (lf 2105593) (lf 1026938369496236056))) (node (node (node (lf 900799099506311300) (lf 117659958689846) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1396180759362289686) (lf 137999850209318) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 6376087583) (lf 3375445)) (node (node (lf 14027202705) (lf 1053936877918748716) (lf 14027202705) (lf 14027202705)) (node (lf 57730333745223) (lf 6125057697579801018376) (lf 57730333745223) (lf 57730333745223)) (lf 131407411962059) (lf 117656804573208)) (node (node (lf 1946378253) (lf 1117002666804314176) (lf 1946378253) (lf 1946378253)) (node (lf 14966989007) (lf 104465953882132) (lf 14966989007) (lf 14966989007)) (lf 1859763) (lf 475160)) (node (node (lf 1035927981531652230) (lf 1130522262853320712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48934106603593) (lf 104465416650800) (lf 48934106603593) (lf 48934106603593)) (lf 3293449) (lf 117658213859356)))) (node (node (node (node (lf 1106053) (lf 85766202408988) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 138001461182484) (lf 97318390243469) (lf 97318390243469)) (node (lf 136903762026697) (lf 12751536196) (lf 136903762026697) (lf 136903762026697)) (lf 3244315)) (node (node (lf 95118293049477) (lf 16643981376) (lf 95118293049477) (lf 95118293049477)) (node (lf 1414163272303001626) (lf 16845832262) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 15772459235) (lf 3391851)) (node (node (lf 117108525670533) (lf 918834384642457654) (lf 117108525670533) (lf 117108525670533)) (node (lf 58829979639883) (lf 972881982244192264) (lf 58829979639883) (lf 58829979639883)) (lf 1941677) (lf 14362402902)) (node (node (lf 14966579351) (lf 8412634141893413404744) (lf 14966579351) (lf 14966579351)) (node (lf 5704933443) (lf 82470351978518) (lf 5704933443) (lf 5704933443)) (lf 2039929) (lf 900819985864507416))) (node (node (node (lf 4630585349) (lf 1116978477548437532) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 1130534358420930582) (lf 16040468655) (lf 16040468655)) (node (lf 9224362949183415074970) (lf 6979895364) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359031)) (node (node (lf 1302673) (lf 136353669906516) (lf 1302673) (lf 1302673)) (node (lf 4765294659) (lf 138002668585030) (lf 4765294659) (lf 4765294659)) (lf 15839568098) (lf 3219847)) (node (node (lf 963870385950048390) (lf 109955995140154) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535388921869) (lf 972852293282758664) (lf 44535388921869) (lf 44535388921869)) (lf 16040911023) (lf 981894678989979720)) (node (node (lf 12013838499) (lf 9150539935839179931724) (lf 12013838499) (lf 12013838499)) (node (lf 102762974726248130400632852) (lf 855780697364103206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105595) (lf 1035937872303685656))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (node (lf 1466515) (lf 1130500274499485732) (lf 1466515) (lf 1466515)) (lf 14832804045) (lf 3227975)) (node (node (lf 3288473613) (lf 94562295431212) (lf 3288473613) (lf 3288473613)) (node (lf 56630687899719) (lf 6493920521460625080328) (lf 56630687899719) (lf 56630687899719)) (lf 135255904018598) (lf 85770966892568)) (node (node (lf 85231410240267290920763402) (lf 963886874261880890) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1695823) (lf 999903580276899852) (lf 1695823) (lf 1695823)) (lf 974931) (lf 774704900767711256)) (node (node (lf 1026915284114751620) (lf 1130480481410842632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103367511432038939215151126) (lf 104465954062378) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3219847) (lf 1117012562409111576))) (node (node (node (lf 106507) (lf 524346) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 138001461362730) (lf 105015777091735) (lf 105015777091735)) (lf 122610177982622) (lf 3490133)) (node (node (lf 1812127763) (lf 8486403088396713525292) (lf 1812127763) (lf 1812127763)) (node (lf 44535120437257) (lf 747672309497905160) (lf 44535120437257) (lf 44535120437257)) (lf 9224444023324234498218) (lf 126450682494987)) (node (node (lf 86321998758028) (lf 1026932871938015296) (lf 86321998758028) (lf 86321998758028)) (node (lf 16040845519) (lf 999903580813770772) (lf 16040845519) (lf 16040845519)) (lf 958565) (lf 14227767320)) (node (node (lf 58827831861283) (lf 1130484879725854732) (lf 58827831861283) (lf 58827831861283)) (node (lf 8120901719) (lf 12752191556) (lf 8120901719) (lf 8120901719)) (lf 3244301) (lf 128653330300956)))) (node (node (node (node (lf 1204359) (lf 963856087936090140) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 1130493676490096662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136354006221000) (lf 12751536198) (lf 136354006221000) (lf 136354006221000)) (lf 3227943)) (node (node (lf 6346382602072256233604) (lf 125357748158536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4094124061) (lf 138004682702958) (lf 4094124061) (lf 4094124061)) (lf 15504007363) (lf 3482023)) (node (node (lf 1237015) (lf 963870381587300406) (lf 1237015) (lf 1237015)) (node (lf 120410416455883) (lf 936823494653018120) (lf 120410416455883) (lf 120410416455883)) (lf 1957999) (lf 16644104312)) (node (node (lf 4362313753) (lf 8634031099575349706824) (lf 4362313753) (lf 4362313753)) (node (lf 14698586323) (lf 84667093516314) (lf 14698586323) (lf 14698586323)) (lf 1693419988130267224) (lf 136347495383064))) (node (node (node (lf 2483200005) (lf 8486403079600620503068) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 1130500273828397082) (lf 12819226791) (lf 12819226791)) (node (lf 6241869909) (lf 130849266532420) (lf 6241869909) (lf 6241869909)) (lf 3359035)) (node (node (lf 1433739) (lf 126458467762266) (lf 1433739) (lf 1433739)) (node (lf 6644392003) (lf 16845176902) (lf 6644392003) (lf 6644392003)) (lf 15839568036) (lf 3441021)) (node (node (lf 48929945346069) (lf 119852807749690) (lf 48929945346069) (lf 48929945346069)) (node (lf 100344827939109294114947140) (lf 6272586616372495335436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17248936145) (lf 981896874993221639)) (node (node (lf 15235080355) (lf 8634103163766457532500) (lf 15235080355) (lf 15235080355)) (node (lf 119311307530389) (lf 104464745562150) (lf 119311307530389) (lf 119311307530389)) (lf 2105565) (lf 1053954470104891416))) (node (node (node (lf 1368199) (lf 126455380754476) (lf 1368199) (lf 1368199)) (node (lf 12416606357) (lf 1130496976098770982) (lf 12416606357) (lf 12416606357)) (lf 1826911) (lf 3457353)) (node (node (lf 5435957257) (lf 1035922479140782124) (lf 5435957257) (lf 5435957257)) (node (lf 98531217821735768159698950) (lf 666607518621007880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500755017) (lf 1138712)) (node (node (lf 120407060603027) (lf 1053967664244621370) (lf 120407060603027) (lf 120407060603027)) (node (lf 7449747535) (lf 936825695286984716) (lf 7449747535) (lf 7449747535)) (lf 2056439) (lf 918820090991050776)) (node (node (lf 10847144907794593103878) (lf 1130494775062216712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108007568621101266) (lf 936853187506864170) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3350935) (lf 1117021358502264856))) (node (node (node (lf 1155211) (lf 14362001466) (lf 1155211) (lf 1155211)) (node (lf 105015642742935) (lf 1130517867088445482) (lf 105015642742935) (lf 105015642742935)) (lf 6376104025) (lf 3391835)) (node (node (lf 10403111059) (lf 8633995055385167888428) (lf 10403111059) (lf 10403111059)) (node (lf 57729796874249) (lf 828759097586614280) (lf 57729796874249) (lf 57729796874249)) (lf 7315742821) (lf 85771235622940)) (node (node (lf 120956816359564) (lf 1026937269984591936) (lf 120956816359564) (lf 120956816359564)) (node (lf 12396576851988690042896) (lf 855780696290361366) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121147495) (lf 15435874328)) (node (node (lf 783720904639398026) (lf 1130496974353940492) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8120901717) (lf 122058542874718) (lf 8120901717) (lf 8120901717)) (lf 3244303) (lf 774704902110019612))))) (node (node (node (node (node (lf 548869) (lf 8633850931400998748188) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1130525561656688652) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120901705) (lf 12348883012) (lf 8120901705) (lf 8120901705)) (lf 3162391)) (node (node (lf 42334217805837) (lf 13690830912) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651826838) (lf 138000521019440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585318752055656528) (lf 3440993)) (node (node (lf 46730922074131) (lf 8486484153190006341676) (lf 46730922074131) (lf 46730922074131)) (node (lf 118761216090248) (lf 101164197134344) (lf 118761216090248) (lf 118761216090248)) (lf 7315497005) (lf 11543830572)) (node (node (lf 2080595991) (lf 1026940568519524416) (lf 2080595991) (lf 2080595991)) (node (lf 114912724066449) (lf 972881983183716374) (lf 114912724066449) (lf 114912724066449)) (lf 974903) (lf 900814488306286616))) (node (node (node (lf 1597587) (lf 918820090991345692) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 138001461198870) (lf 7449485359) (lf 7449485359)) (node (lf 12765570287955624935450) (lf 118760007336024) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244331)) (node (node (lf 385035) (lf 125358016593996) (lf 385035) (lf 385035)) (node (lf 12819284142) (lf 138003609010270) (lf 12819284142) (lf 12819284142)) (lf 59930430971973) (lf 3408249)) (node (node (lf 84023517546408279848181766) (lf 7822338321638029361206) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 129207314768067) (lf 936823494653034504) (lf 129207314768067) (lf 129207314768067)) (lf 7449927759) (lf 109960223064128)) (node (node (lf 532497) (lf 8486484168583169130568) (lf 532497) (lf 532497)) (node (lf 14430134419) (lf 7969786163542802956324) (lf 14430134419) (lf 14430134419)) (lf 136905708208312) (lf 125351036977176))) (node (node (node (lf 11074084997) (lf 9150566931048665137180) (lf 11074084997) (lf 11074084997)) (node (lf 1369129474381430800) (lf 1130514567479771162) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 761885) (lf 1071975465952673862) (lf 761885) (lf 761885)) (lf 3522881)) (node (node (lf 1433759) (lf 128658296356966) (lf 1433759) (lf 1433759)) (node (lf 46734412161093) (lf 1130522267685158992) (lf 46734412161093) (lf 46734412161093)) (lf 61029808136231) (lf 3408255)) (node (node (lf 5972893705) (lf 963880277192015930) (lf 5972893705) (lf 5972893705)) (node (lf 121510062301325) (lf 7453250294686092181516) (lf 121510062301325) (lf 121510062301325)) (lf 140753462198480) (lf 1035945571099918422)) (node (node (lf 11611185315) (lf 8634058128869695373398) (lf 11611185315) (lf 11611185315)) (node (lf 118761551708308) (lf 91266445000742) (lf 118761551708308) (lf 118761551708308)) (lf 25636552814) (lf 1053958868151468056))) (node (node (node (lf 110510650499205) (lf 109963377180726) (lf 110510650499205) (lf 110510650499205)) (node (lf 12349374612) (lf 1130514568285077542) (lf 12349374612) (lf 12349374612)) (lf 778319) (lf 3178833)) (node (node (lf 14026940557) (lf 954857684640202796) (lf 14026940557) (lf 14026940557)) (node (lf 40136939708425) (lf 7674521149379438624776) (lf 40136939708425) (lf 40136939708425)) (lf 61030076604459) (lf 109960223064088)) (node (node (lf 981871590588432522) (lf 981894675969933376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7449731143) (lf 855768601528057876) (lf 7449731143) (lf 7449731143)) (lf 2056403) (lf 1116978477548142616)) (node (node (lf 819750800901554310) (lf 137997836664840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1108007568553951382) (lf 104465416372272) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178761) (lf 109961632350236)))) (node (node (node (node (lf 548883) (lf 7896026204447548293148) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 1130494775867523092) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441764553) (lf 12751257668) (lf 119311441764553) (lf 119311441764553)) (lf 3293463)) (node (node (lf 95118293082253) (lf 15301640256) (lf 95118293082253) (lf 95118293082253)) (node (lf 33539064422427) (lf 138000521297968) (lf 33539064422427) (lf 33539064422427)) (lf 6778806339) (lf 3424613)) (node (node (lf 117108525670547) (lf 9150638997438796218412) (lf 117108525670547) (lf 117108525670547)) (node (lf 118761216090248) (lf 104462732001288) (lf 118761216090248) (lf 118761216090248)) (lf 15906726061) (lf 1138752)) (node (node (lf 12819095707) (lf 1053967664244621376) (lf 12819095707) (lf 12819095707)) (node (lf 1728595) (lf 936831191234412566) (lf 1728595) (lf 1728595)) (lf 16577781975) (lf 1053936877918584856))) (node (node (node (lf 872488965) (lf 1026906483658850332) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 1130517865746268182) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956933029675210) (lf 114354578571332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211569)) (node (node (lf 81605370723245044590002182) (lf 119860995244116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015575691422) (lf 138003205521476) (lf 105015575691422) (lf 105015575691422)) (lf 107598678058756990325784612) (lf 3506553)) (node (node (lf 118209782210711) (lf 8486457137089800208438) (lf 118209782210711) (lf 118209782210711)) (node (lf 8634058124478159274122) (lf 1071931485487415304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040943823) (lf 128652189450304)) (node (node (lf 2886000675) (lf 8043735291414593568844) (lf 2886000675) (lf 2886000675)) (node (lf 1744981) (lf 936853187104210980) (lf 1744981) (lf 1744981)) (lf 892989) (lf 954873077803057176))) (node (node (node (lf 1105927) (lf 11543199788) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 1130534358689366042) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 972891875701358672) (lf 14832853205) (lf 14832853205)) (lf 3342661)) (node (node (lf 1187857) (lf 819749694476828716) (lf 1187857) (lf 1187857)) (node (lf 97926090784102505085681668) (lf 1130534363252768862) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1108016365720846502) (lf 9059893259)) (node (node (lf 50031738724379) (lf 954875276826345530) (lf 50031738724379) (lf 50031738724379)) (node (lf 8707854109071898132620) (lf 104465953816588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140753461969072) (lf 1117012563684425818)) (node (node (lf 15369347237) (lf 8634112179761805312100) (lf 15369347237) (lf 15369347237)) (node (lf 52232775720983) (lf 8781650069469870669862) (lf 52232775720983) (lf 52232775720983)) (lf 3162371) (lf 1035945568885194776))) (node (node (node (lf 109960357789828) (lf 125356540198966) (lf 109960357789828) (lf 109960357789828)) (node (lf 11437512780695877238806) (lf 1130534359494672422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 122610245099727) (lf 3391829)) (node (node (lf 1204243) (lf 1116987273641459756) (lf 1204243) (lf 1204243)) (node (lf 48933166964745) (lf 7969732104954111623176) (lf 48933166964745) (lf 48933166964745)) (lf 131407411765419) (lf 119855827861528)) (node (node (lf 6241361947) (lf 954875276826345536) (lf 6241361947) (lf 6241361947)) (node (lf 16040730831) (lf 104463537307668) (lf 16040730831) (lf 16040730831)) (lf 1728691) (lf 524312)) (node (node (lf 1400875) (lf 1130525561388253192) (lf 1400875) (lf 1400875)) (node (lf 66526426882133) (lf 96764003123248) (lf 66526426882133) (lf 66526426882133)) (lf 3326217) (lf 119857237147676)))) (node (node (node (node (lf 1204357) (lf 900805692213379100) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 1130517865612050452) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1117012018962530504) (lf 114361960628294) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3195173)) (node (node (lf 112710479093893) (lf 112163608428616) (lf 112710479093893) (lf 112710479093893)) (node (lf 1414163272302936090) (lf 138002669437008) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 15369789635) (lf 3441003)) (node (node (lf 14295474325) (lf 900819985864589366) (lf 14295474325) (lf 14295474325)) (node (lf 99739700883462732043010058) (lf 999903580008464392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676941) (lf 15301927012)) (node (node (lf 14966841503) (lf 7896161336625625464904) (lf 14966841503) (lf 14966841503)) (node (lf 5704933395) (lf 8191327228716233981974) (lf 5704933395) (lf 5704933395)) (lf 13872496543863466164312) (lf 1053942375476805656))) (node (node (node (lf 1409392645) (lf 7822320292945868685340) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 1130493676758532122) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956382669815962) (lf 130849266253892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408183)) (node (node (lf 1433745) (lf 119861129461846) (lf 1433745) (lf 1433745)) (node (lf 5033730115) (lf 138003205521478) (lf 5033730115) (lf 5033730115)) (lf 129757741858980) (lf 3375485)) (node (node (lf 963870386419851398) (lf 112155286831162) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 51132458688525) (lf 999873891047030792) (lf 51132458688525) (lf 51132458688525)) (lf 1076488969238724782) (lf 1035937874518523976)) (node (node (lf 15235063971) (lf 8634103159368411021388) (lf 15235063971) (lf 15235063971)) (node (lf 102762974726246480931749908) (lf 104465954029606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056429) (lf 1117002666804314136))) (node (node (node (lf 581639) (lf 117659287601196) (lf 581639) (lf 581639)) (node (lf 12282388643) (lf 138001461313572) (lf 12282388643) (lf 12282388643)) (lf 14832803997) (lf 3260743)) (node (node (lf 5435957261) (lf 900814488306401324) (lf 5435957261) (lf 5435957261)) (node (lf 98530627489893313900199942) (lf 666607516339306504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108016365720846502) (lf 196615)) (node (node (lf 85232590831888008332066826) (lf 981902372551442490) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5436465227) (lf 104463000731660) (lf 5436465227) (lf 5436465227)) (lf 811091) (lf 85765799510040)) (node (node (lf 1368103) (lf 1130485978969063432) (lf 1368103) (lf 1368103)) (node (lf 122610110882003) (lf 972878685991010346) (lf 122610110882003) (lf 122610110882003)) (lf 3252619) (lf 1117018059967332376))) (node (node (node (lf 221195) (lf 13422362682) (lf 221195) (lf 221195)) (node (lf 101717107859607) (lf 138000118349866) (lf 101717107859607) (lf 101717107859607)) (lf 122610177917086) (lf 3539285)) (node (node (lf 10134659219) (lf 7822338316140471222316) (lf 10134659219) (lf 10134659219)) (node (lf 57730333745221) (lf 747672309632122888) (lf 57730333745221) (lf 57730333745221)) (lf 9224444023324234301610) (lf 128652189450264)) (node (node (lf 120956816408724) (lf 1035940071326974016) (lf 120956816408724) (lf 120956816408724)) (node (lf 1712209) (lf 104463537602580) (lf 1712209) (lf 1712209)) (lf 958549) (lf 14362001432)) (node (node (lf 90068884478223274941366282) (lf 1130485979237498892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973401625) (lf 12752191558) (lf 5973401625) (lf 5973401625)) (lf 3326221) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 981870486714007580) (lf 1335431) (lf 1335431)) (node (lf 1062946280693858444) (lf 1130494776001740822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136354006204616) (lf 130854635290694) (lf 136354006204616) (lf 136354006204616)) (lf 3260711)) (node (node (lf 7526974222789667537028) (lf 126457259802696) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362575917) (lf 16845881412) (lf 4362575917) (lf 4362575917)) (lf 15504007331) (lf 3359091)) (node (node (lf 47830836387863) (lf 981884780365217846) (lf 47830836387863) (lf 47830836387863)) (node (lf 120410282221763) (lf 972852292208853000) (lf 120410282221763) (lf 120410282221763)) (lf 7449960551) (lf 900814492534374444)) (node (node (lf 237593) (lf 9150539933640156676168) (lf 237593) (lf 237593)) (node (lf 14295916739) (lf 855775199671664676) (lf 14295916739) (lf 14295916739)) (lf 141303956054201) (lf 109955995140120))) (node (node (node (lf 4630683653) (lf 7822338307344378200092) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 138001058578458) (lf 16040452263) (lf 16040452263)) (node (lf 6241869901) (lf 111057654333510) (lf 6241869901) (lf 6241869901)) (lf 3391803)) (node (node (lf 1695883) (lf 128657491050586) (lf 1695883) (lf 1695883)) (node (lf 14161633475) (lf 138004682096710) (lf 14161633475) (lf 14161633475)) (lf 1892455) (lf 3506557)) (node (node (lf 1677910025) (lf 125351036977210) (lf 1677910025) (lf 1677910025)) (node (lf 100344827939109294114897932) (lf 855768600991186956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17248936113) (lf 981896874993221643)) (node (node (lf 12013887651) (lf 9150621005030519259220) (lf 12013887651) (lf 12013887651)) (node (lf 121510330785941) (lf 1071961176059789350) (lf 121510330785941) (lf 121510330785941)) (lf 1941725) (lf 1117004865827602456))) (node (node (node (lf 9739988966106397196292) (lf 128654404042796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416491669) (lf 1130500274633703462) (lf 12416491669) (lf 12416491669)) (lf 6376087639) (lf 3195211)) (node (node (lf 401425) (lf 1053936877918699564) (lf 401425) (lf 401425)) (node (lf 1646665) (lf 6493929528659879837704) (lf 1646665) (lf 1646665)) (lf 66527500738633) (lf 100064618266648)) (node (node (lf 711654513434574986) (lf 1053968763756265530) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5302214727) (lf 972854492306014220) (lf 5302214727) (lf 5302214727)) (lf 2023651) (lf 963856087935844376)) (node (node (lf 10847144912192639614982) (lf 1130496974085505032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 999917878962176150) (lf 8191327239711350259754) (lf 999917878962176150) (lf 999917878962176150)) (lf 3449251) (lf 94568469331996))) (node (node (node (lf 1269899) (lf 15301640250) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 1130525563669954602) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 778333) (lf 3490139)) (node (node (lf 12013756563) (lf 9150503889449974857772) (lf 12013756563) (lf 12013756563)) (node (lf 57730333745161) (lf 792708305771692040) (lf 57730333745161) (lf 57730333745161)) (lf 7315742797) (lf 900805696441352220)) (node (node (lf 1302559) (lf 1035944469373550656) (lf 1302559) (lf 1302559)) (node (lf 114912858317001) (lf 104465953898518) (lf 114912858317001) (lf 114912858317001)) (lf 8121147479) (lf 15704342552)) (node (node (lf 1053937981860438154) (lf 1130500272888872972) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5973385241) (lf 12752191592) (lf 5973385241) (lf 5973385241)) (lf 3260687) (lf 7379472334386467536924))))))
set_option maxRecDepth 524288 in
private def p20851 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb62675c07700f228ea674c6b30c0d333e0298cce997332e42f34ce7944a2a640298369015d339611e805d19c709cc0f34ce18ad20a9c139826099bf02d41554cd783e2147c4404cc18b56217c28f885c953b16ac0dc820283eb07d454e85d584e60a9a0faccc103e90aa611c82aa83eb29bc1548a910466335c15581f50baa0844540822900f201540cb8acf1966332605785fd0bae18746644cd78baa325406c89f300860f92154c2a914b629bc0d585d500fa07d42db85ab0486086411c8203004a331c527807719ae037c3c64cd7847216ac2ea807d0406007c64a8355196603340cb8ace8f1b089402a80af0bfa175c153861d04d2076a154c5d503ea084c10a8a81152201e411182a902fe065c0c98acf146a32cc02980df015e17f42eb861d0f1a29bc664ccbf196f09a41534a19847a0aaa3c6c05d047a06c43c681e685530aac06182a9143227ca154c2ab047a29bc15385d503ea08545488213150206bc1118269196e0aa250cc5d5009632540344a098d6618622eac5d5017633822eaca0903ea3374069823300ea16dc66f8a81043a335c67080c1032e064c0c78acf146a293c0b685d5027e04e450c45d581ea014c6598cc1199202bc1148a6f03ce09a409186090baa184c231815699c307d466a8cdc943328644f9804d190d335e0fa8cdd04660aac50481f5004a331c527816d19be2a042db821d036229bc11480550052034c66080750b5a16ac064819703260cbc5678a35158a32cc07a842119ad337e50481f519ba034c660823300ea08142d685ab041e080c52d8025005200e46638a4f02da02242f885d10c220aac064819703260cbc5678a35158a03d4210815699bb16dc2d5821b043e020411c8cda992b02d464a4cdb8366080a66cc6b30ca1335e0ab80af0c261ad42fd4cd584660aaa0fac1f51539332607a80531991334e2d6816380fe058a658c5690aba016c02e82851961333e07a80af199317ec2fe85d50bae184c305815708be0492663c18f1219331607b8130996f01540ed86190ba2179c06d8cc1196e04fc001805e996f015409f812303b631ee30686990c3d09d6091805f0c0e1acc2f341f583ea030c13a41f583ea1c2454085b9055602d405d818f049a2a44103820914b6282412f804b02ee027213ac2a704ea28d40fa8709150216ac05b82331522081c1048a5b1412097c0258a1900d227cc09d876d03e21dfa631c6b50c091c262d58081198d1c1e1a1832a8e0b020c63d42798bb618820fac5ad0ace157442c8cc503ea065c567846b07ce215a0fac5ab10be213c3858cc9150207cc0fa8c6304f213f424687050e0e1c242d68859196e0a9c1558269016e08f41198a6f1522076c30e85d70bfa333c05780d501b628244f98cd1808601a2667ccb3062a172c27486c70d2b1aec34a4ccd84ea04c2665c621015e176c3004cbd8b5a32f2664c5ab198f08e40ff4cc5953a330e13a82a6996f05fc65b82aa998305fc2d681810306293c51a807f197932fe0d781da996f05fc2d680bd019632fc65b42a9855228d265fc5ad0316062451a8a4f197b03f40b34cbb815e18b465cc6b30bf132de23b8ace996b012404e4cb386ca2afa658c0c101860aba654c0b5016e0aba64fc1b103cd01be02c806e992f0a2c2d14c95816e0aaa649c57b0b8e317c2cb4c638b6e159425a490d8b5a242603f8166920b15ec631478d84e62a72154c275153909e62d6890508c62b3c0cb8279019611da153c2a9018e0a9a31dc455078509e60cb8279055d178e2f1863a837706ec0de85708b370ed433a859b0bc31784357427984f22434479840b0f1923ce2b98ca908ba179635285e50d861a0e2bd85c887af325431e427984f20f5a2d2c25104c50f5e0cb8c9f055509e613c858d0b9a0a2c2d242798b1a117413c890904a2325c1eb866d0bca1b0c2c185c887af104448084430aee104c479878d07ae0fa41da83b907260b1c48288fb0b5a15c40cf8513100a173464942798b1a1a0c2b6827909a51a0e1eb858d032e117434185710b5a32be23b8cad81960aaa341c4111202110c20988f30f1a0fa465685cb0d8617943418487033e0dec40288fb0b9a144c6494cad8b1a14742e685a304e61352655c5cd0b41325e0828c96995315ec2cd4ca7836a00aa652c39b08223282651c5870b91328608b83c48c6b1b1431a4c9f819611e264ec4870cde1aec3424c9b8ae6166a64cc4510b81311e1f982d5188d325e14582628ce31aac338467b8d8a19ea64ac6c50d49177e2ef863904d9324e2b28c6e9923143422883230691323e2cb8c8d890e1aa43558686991712d42df83c29913161c13543ed8aee0fb41c883b2990f01640748068990b0914641c6190d6618b2640c65718ff1a643064c7d817e031401541b78b661a3c35586bc836b06d40db857098f70dc41974c798b1611ca1f0c55f0ad60f821f2c05900d10f7e1f2856107bd11d64f4842113dd11ce23a80c908e531de1b6847698eb16cc15886b90d761912639c1d3039600aa638c5810816166a637c4590b8131b636286b698d706e40fe4c698ae6166425686a70d1b1aec3464c678ade044c1314c6588761092631c59918c3171c62fc6a518bb1b143614c5b8ad6158426984cd047e079a62cc5730b02166a62bc39f074200aa62ac24f05320a4a491c3f5080e248a2cbc5730b2d) (ReplayFast.packedGroup 6 0x63c66645f39aa227da0b9c3651455029e0c780c7017601442d685ab10b2036409f805f0bce17a435986b50bf2181c2f98173014e08941148a8514ea294c6a88203040a2804012808902d205920b9c18f027e0644553817f00a205cc50a80f1024a0f4c5504173831e03640c88aa702fe032405d80510b5a05cc07c8a0102ca01d40b480af06c20d6c1b285d71545355611481af00f216ac2ff861f015e078425f85210a6e32cc5674cdb99e6185252ac5ab14aa29c40408cda9aa708d429b4d4983663522326c6a30c99354603e85ab042207fa682cd05015d353e11a85468c0b00c402880d902d60184302810a9a9b02046984d4b81ca09326a4c5ab0102083c1004ce5836233926a3c05101a202240308d4581aa17d26a1c0f502450e6621d839908be1092692c05d1a4935060c78cd49a3315cc68c4d3f8a6615942ae84cc9a7b0a641584d3b845e080a698c5ab1a6134e6363863f8d7618fa69bc4630b91330602c8cc09a6b19ac32185f69a1701f407282151a1534ce0e182649a6306e411b82028bb31a042ec4d2f8462079a696c5991a5716cc35386bb0d7132e60578cb900c134a600b804302fa0592693c0b50182337a2cdc5730726101421e859a8bc3178433a4d258462327a68cc57b0b3119f635d867c8d531aac3544d07948233365068a268cf319e434586ca998f16ac66381a50efd19be35d866e998f16ac4494cc181d2337a65ac32f154532161018a74953b161423285c894a701fc2d5820103fe0094063890c941f13646344a0d831a2a720b9c07f0b5a05ca42cc07f0b5a00bc0188a01142a05ce07c817302c9215e127829490ab009400b81d504c9181630286b50bd1008e12185650aba008c0fa8a13099e330223aca3b09ce291a236c47513b111ae0a8846d1495008e12082ab004616b42ae85670326065c1f38a9910b211ac42b47df8446089452e431586ea11da039c0450f19008e121802300e609043b48855062a063c66382af153a005c139878d143e04fc4ee43158b5a216442785b902ee1f7c0a78315141a1c1e071870690ab008c12180730ed216b442c884f048216e44fa8855008a01245068179029e1f7a42ac5ad10b2213c011824300e609043b489f50f1a28340a788550fbd283651c89d904e604fc1578193143527d607c8cc690ab090c0118073020a1da42d688590a3a157408b88550aee10f41c989f5076a19d434586cb08c6172a4fac3e9080a32ac430485f816a02ec65a4315862a27d40b589f8862b05c40b68a0c8047008c68c8a0f0e12090c2dc85670f1a005c0218045198e05e41e480df0ed233ac38483150fbe21540848a108f1b01642da85b700d203ac2a840239a32283c38480df0046005c6638ceb14a61e32011c02310be294e02d81931999217e3848023198e33ac50780df1a321e3618a89df144204fc3b443158482089402a85ab035e1e341aa8537097e321467c4023941e090406f8d19044a075c02a87090b5a15a42d585670046009c69280b50192064c0cb8537065e12fc693818f013a33ac081825f14a616b42d5885910be32ec18a8d069a4f15a42b38159021a040a692ca0f1a3f09041554d19941e09040bf82aa99cf060c5164cc98306060450d4a6d82fe06040c18a3b153a2882507c2431a351b1602a8227199117ae04082390b56080c0d4878c8baf16b42d5832b1a3a0cc4017808a81ab1a8c2f540cf80aa3462039ccc3142601cc0678a1f0306175a039c5ab00e601dc03c8a3914ba063c67340cf819e036c4ee805901a9175e5098a1f00a607d46908227015e17f42eb860b0caa014c6908d1f027e04e44ee8a0f008a0f945328a63016a02e453682b50d8a130416e4d1f9a3e014c2d68125079a11cc2328a6a9a47038c0344d2186ce2992094c053015e33d409440d581b603544ee8cd113f5347e07780f51a3d1b162d683cd07a611ec535463d8d8a18f268fccc7147134762d685ab01060cac5018343156918be312862f0489346e2db85b50a913466018805e9a2f299c2638ab29a2b1ad42f94cbb99760912689c269197d344651c8c6d898e291234fc55b0b6631b434f4d0f8d861722686c5730d061b0e2d98c6d0d85342e025809c9a13015467c4d0794ce27a467c80db190934162fc86b30be11c1e03e8043013901ae02d806b0cb716e4021804502f5180e1b587068bbb0d8c1b38ab28bb7196c05785dd0c05174630c86210ba2176c2f3865919d9340e2fe80ae9a0302bc2fc85fd0ba2175c2f3865519db33b40314cff8d46195267ec05500ae299267dccc3153133e60d781dc8e0f01f42d685ab0e0d33de15c83d305b9339e486823919c300941014cbd8472080a63fc4e70572108418d4a9d80fe32f2509ca9d19ba1c242ea8a7303ea175411e805d00f2338415382ab04d209f405a817f032e063c5128ce718fe04e403480451425338e02f8003024518be35a862e99c317545414cdf808a01a2529c5b902f216b44fe8a53147629ec53f820d02da10844014a9d847a017467081b119c6338411e81f519be28640bf81970326063c1538269153933ce351860a953b01f454e8a8319e6012c02e806899cf089c5128a3f00a603d406f812319ce33d630586a30bf933ce6758a2518ff278c029822701b628fc673813f01ea17fc63f812299e3176c3194cef830e06245184ced800e)) (q (ReplayFast.packedGroup 6 0x3c11185ed032e09d22f6c005014e3534675817f00a22ae4561835f19751486002800f1a9a008c2e1827580a22a9c5548aa1032a0bc45138245027e18cc03286810bd9003e0028d4d014e032405d85b90b5a16d42db85ab04ea0d6c1b08365001e29e42a88ab3157a0cac3018d1d070a05e410d8aad02da082417d87fe84eb16d42db854908ba029c0028d4d19d605fc02882750332170c2908a930baf09dc64f45c39aba29d2290ccbb14ea081c52b4275800a175400281931a9a0a9c1348275044629ca13ac0a7000a3534675817f00a202bc2fc85fd0d661a8c2f386550c1609d409f8d43147d0c6655485d515350a3e6758a3b035e1a7a007c3651489001606480c70b56001429b85650aba134a002c0050326003c0b9caab045a2982007c00503262aac002819313fa2a9c06c800502e6003c147836902fe014403b80af0bf21acc3168193018e02ec2d58a75150a07fc1028244851f00140c980a71481003e0028193014e003c520417386d20364053817f019202ec02885ad0b5605cc6638a39051e33ac23a80af065e17f46888a4505661a8c52186551aad0a3e053817f018e02ec02885ab040635440d489f900ea31b434f417386d203640bf805100ee02bc00785f90d6617c4002819300ee031c05d85ab14ea07fc6a882050a422802007c36901b205fc0288077015e17f4351861d0bf61ad432f86250c2617e435985f1000a064c06480bb0b5a16ac007832b066205cc1bb860306320a3c501816d0bad0c6603b8a6313f600d40b6808a851f01440edc4c719f105ce0028193024d003e03b836902fe16b42d58a610c2a274c551842109ce256c0fb831906360a3c14885c3001d00164fe8005014e05fc06380511436287c51880770c5205cc3008a2103b628d411687df0d3e036c06885f31445076e00280a7143627f451880c90b56031c50f81730c5201dc0bf80510a6e12fc4ff869f044a076c511469f99960772300c00513fa28c40b98a1f0c52029c50d807702fe032406380510b5608a434f8a350a6e12fc0ee86210d02180405789ff81b603745118541145d1a7e0028a1f045227f451881730c52029c50d807713a205fc02885ad0b5627fc516842109ce256c2e1828f0522036405785fb0d6a184c312865f03ee0c6418d800f8a0e003c15d82bd0d3e05bc0ab49ff814e286c03b817f019202ec02885ad0b560cbc51582b3098e28a417382d90caa1a8c2fe8d5893fb00140ca8197144d1f7e2638a2a8c53031c05d85ab035206bc1018a208bff320c12341df822e0f220aac0f500ee077c0aa4005800a09a415385fe8c3f029c52080f5023a066409f80d902fe01442d686288bff17fc0538a4101ea04740cc813f01b205fc02885ad0c3e18a603085e70d66181c054461f806a2a7a30ac0c7017616ac0d481af190917fe550821385ce2a7a0efc5ad0c2a1a8c30580a9824a00b61e68472800b04fc06c80a702fe01440548005147201dc6a186070c1a1acc34c85e70bfe077c057802d14a200cc02f402d81b202d405d805100be00b401789fb1a16027452f82130fbd14860178a5283bf032406385650aba16ac6908a6f001b134c29b4005827e0364053817f0a42001451e81df146e352451d82290019077e09f80d9014e05fc06480c700a216ac0d5800d19c608b43408a4f0c42077a002c17f0a4227f409f80d900a2350c30386b30bce00144ff802f00bd148609f80d9044a0032002c051027e05fc6a1860d0d32187c30386b30bce036406480c70b561484006805f045a0014019862903bf077c25f853694a705b404446299502352452d452180a204fc0bf8d430c1a1a64314861f0bfe01dc06c80c9016a031c2d581af045202bc0f084bf049a14dc10281f71aaa14840cb8aaa815302a42dc80a702f227f6028813f02fe27f46a186070d66179c30686990c3e04fc06c817f0192031c02885ab001a017c1128229045a00140198a5503be354425f8537150127f609f80d9014e05fc063800d044a08a451e8d51147502a62dc80a702f205a409f80d902fe014451c807701ea350c303860b0d661a8c2f3861502ae02a4533860314ca29a453182eb006a0182054c42114d6065c53040a7831e029c530818f1a9a351c4fe80a906ca2a824fec07900ea01ec4fe8a7b0c06294a054cd4d031e02a453a4a53890629f2054ca53027e03640c78d5b1aba351c0bf8051015202ba6aec2231509356e6a3818f02fe014406c80a9015e08ac5558541024f120c55240a98152294c0bf80510bfa1a8c30581269a8f06440c78aa6815306440c780a9154d33de1af8ab88153029c0c780a914c132ce028803505f60182054ca53019202ec2d685ab1a9a33dc054836106d20d6c1b28cb314f22acc55e8ab5065e347409f8541004e00bc5568a8702ca0bec10481691a8d33de529805119ee194435985e71ab600cc06c813f00bd356e134818f193e295a6acc0d9015d33de67b8269031e032406380c1017616b42d581e7005232d267bcd4d198e063c67b84e714e9327e06380c1193d33de529818f0192031c2d58aab0a6e014425f8cf71541355e17382d899db12fc0f442758192031c02885ab0a6e12fc5158a3305e233b20edc541090628ba006c05119c61a0431081db001a001413a4ce380a217b43078ce2999b0da4659412788ca049a053c0a714a7) (q (ReplayFast.packedGroup 6 0x29d412481f1120d084e1598aa514c201dc028836b06de2a8c550817302aa0ae426380af0bfa1a8c32a821305b10ace159860d14c20acc00285ad08ee00b403b837506e22a840aa8aa3098e0ae42ff82db0ca60cd635a865e8657020c19542b385662a8218bc35b1571092e12580cc85b7180418b8a75066a187c50042b380ee01441ac82eb13fa00340b98aa7031202bc2fe86a30caa119416b82db05660ae44fc8d17158927f6175835900ee01445538a61031227f40aa8173098e02bc2fe86a30caa119416d49fd86b200b403b805106e62a8c15c89fd0bfe27fe2628aa893fb194c32a86b50d46197c2fe8317015e0cd411489fb9402187c53a485f815e33d4092402d805a16b4002885f08ed001e05785f90bfa1acc35185e70caa018400382d68c4b039431249f98b5a16ac4abc083065d217e016837506da1a662da85b70a8d189602e8231019900362b2855d0b560032306c5ad000a0d5423b45d78d8e1712006c235001911ae002814d8b5a11da016c14d08c611ac55c860d005a2a9c06e8cfb19dd037656785d704560d9c03b8051035e131c34f402d81a20374016460d88c629fc3068aa688d70364235461f845e3542235c14d08c62b3c5618363154e183453f84e708d6175e2eb8a6a88d705342318acf0c1a29fc03b81490b56184c54686c508d6220a309c00519a9183600282a882a708244fc81528297020c2d685ab06d603b40a5832e82a700bc046414d88c6054c0a645ff86ae014415c82eb05b10536231814c8be717fc65f45218d66199c1be43198b6a16dc2a8415384822a9a0a6c00505562a9a0a5c0210199049e04085ab0476080c01485ad06e60cba054c36f0aca15742d580811a6208ec00640a788ca255a019ca870a822ad2016ca070c062b22002c0d90009003e5188421145900160028197001e2a82002c02d000a029c0cc85d5001e2a52016c00f03262a82007c0a7000a3534675817f00a202a418c800f149e28ec30f822b015d003e05480051a9a16b42d5802d001e256c019819714ea2aac42f84e7154500ce2d6802d0b56003c4ad89fb0152029c2b2855d033207d428f84cd12b1003e01689fb02fe01440078033032e049c513403393f60c6405480a7000a3534675817f00a206640fa85f3015e08ac30680f51441003e4fd83190152053400781970c1a00ca016c14b13f60c6405480a7000a3534675817f00a200b40a980af0d3216b42ae85ab0ace0f9c0cc862503e9054e4fd80a7000a3534675817f0bf61ad4309815701ea1484513402d93f60c6405480a7000a3534675817f00a2054c01680af0c1a1a660cb865794ea08ac555460d800a3534053817f019202ec02885ad0b5606640fa822b144229fc1e984210fbe29ec306832f0d320acc32b82d705ce29da016c17f0b5a17f4351860b0be611740cb8065005a1f7a2f9c5fd0d46182c4fd80a702fe01440cc85f3027e32dc6a145f393f60c6400280c9018e030405d85ad0b5628c42108a2d065e17cc51449fb863202a405380051a9a33ac0bf8051023a064c0328a75155608ac05785fb0d6a197c42f8c7f1545217e05380051a9a33ac18c817f00a202a45558a75045602bc06480c7018202ec2d685ab065e17cc54f414b829e052c00781970152003c0fa8193000a35342d6855d0b56159c1f380330c4b08ac5108a7f07a614944e34033801e064c00285d50632029c6a68ceb02fe014405785fd0d46182c51287df07a62a62007c169063202a400780a7000a3534675817f00a229d4555822b02d605b40578a15140217ec685885f0d6a295c10285d30c4a00ca30fc3190152001405380c9018e030405d85ad0b56187c19785f3148527e6198832a93a704ec09247df80a204fc0924633816a031c126461f800a35340538475998e11d4527460189ce0c6a2f9c5fd0d461954159802900a20b9c67682d88bbb09a40f3431981520d9c0aac1f51555049e09f81548153003c2a080a906ca0d645648197154902a600280a7015229042ea8a3e8153003c06485ab018e150429b84bf02fe02a45548acb0326065c1758a3306322b32054c2f1019216ac0638537097e05fc02885ad024e11740cb8065027e03d42ee82d90cae1a6430680a88bbb001c30f4127800a049c55385d78baa2a62093c2f1001e03242d580c70a8214dc25f817f024e064c2eb831981ea0c622ebc005014e0664290c5d514490c66028813f0631003e00280a702fe032406380510b56003c51e8a850326065c5098a23151a14dc09f80f5097e2a3c54382f106ca0c661e9812519020b6a0d6c2f100a23402019c0051a9a29d40538ceb019202ec02885ad0b5600cc0d6801303ee0acc2738cb484eb177455f835f158901965538195144d003e00780a7000a3534675817f00a216d42db855104ea148411182070412175c18c8197159a281c03286030bce2b0c3598cf70bdb17e405745d7800a17b40ca8a590bae2a6218cc0050be6019418c45f384ea148410482230b6a16dc0028551014e3534675817f00a2179c35985f9015e2a841af8a010c062a8a2f6c13f02862874505825f14490196028806519660bc45564521800a003c6a68a7f032e29d213ac5b50b6e00142a8800f014e3534675817f00a2148410d860304ea29fc53c8a7b032e0d7c2e18cba84eb16d42db80050aa23534290821b0c06) (ReplayFast.packedGroup 6 0x1a2035caa30aba02942b28ceb14ea049c0a984d719fa0db41aa80b9015616ac5308aa101de055415c84c7015e139c2fe803312be1a8c0a7865510960b6416f806a82a72a8c55384210066139c0aa4127800a2792052c0a5001903be0708aa4815b001407089ea815729d41148a60814b0dd401ac541005b1d24552400581de06b407780050b5a16ac1158083005a059c0138cad065d00b6077802d000a00d41548a3a806b049c0168a390456291401a80ad014a02ac0778cc700a215942ae815303ea135c6888cd710ba33e466e85d10c060bac524422b81de00142d685ab045601fc0b38025197a08ac50680ef02a607d401a8cc714da139c673415382a603ba115c0ef000a0aa407780051a3e0cd20f9c375001900d607780d9006a06b60028a18806b06b404180050b5a16ac01a8167004e0cbc06581f2806b06b409380ef005a01442b2855d1472291451e8225006a07d426b8367098e0a3c38d85ea835b03bc0028a1901b203bc00281ad04420aaa0d6c22b01de331c0d6852303e906b611583550b5a06b403f800502ce007466980ef13ea049c1208520845703bc0f98239045601e403d8a7a8457331c09380ef035a07cc11c82410a4a07d402880af0bf21acc2f3822b09ce1b1453341f3800a0aac07741ad824e00b451e8a47147206b41aa836108d6292a0d6c02d148e01ec077800500a202bc2f585fd066a28ec35182410c3a344c15741278c2603be016800500a216b42d58a411a0e01fc506816701b2009401380ef01f207cc551832f065a2a84065835506e60dac1b88331035a080c32b8aa700f2062c09380ae83e700b46838a410b5a01fc002816701f2285409d80ef003a00940f980d9198e01ec13e8a611a9a29d42e184e702aa08fc2ea818300a20c5c05745d586be2a8218bc0510bfa1a8c30585dd024509f60168d07030607cc542802d1a0e29042d6807f000a059c07c8a150276036406785e70d66181c2fc822500f603bc02880af024a0d541b083cd08f62a9a093c0510bf217f435986a30cce182c0938a2f04fa2b22093c2eb06f900d6016800500a20dcc09389f9004e24345218a3d148a28e451d803505ce036c03185e70d66186418b8cf88427084c51a4525951229c42738a908a4316d42db80cd0aa216e4073817c845716b403f800502ce03e45068a111442297409d80ce83e700b4663800500a216b42d581f31482341c0aa807f02ce216401380f9142a04ec29080790456139c551832f15420d541b5837101b22a9455382eb031632e2290c1ad045e29d219ac02d08e9084e2738a2083e700b400285b90b5a08d42a080d914822a9403f8cd302ce007407c8213005a341c52085ad00fe00140b380f9142a04ec42c805106aa0dcc1ba8aa3154e2a8415c81f2862f131452642138426033213ec3d313a6285a109c0e502f907ce17583d300c20b5c0edccd90bcd06b601680050b5a16ac5208a7500fe33840b340a7815e14842fc402d81b200b2019ca6102aa16b42b2855d0b56135c55084c7139900b60168033014e076c0a980a79542029c1aa80050b5a0d944ac40a7806600b405381ad03b707d450985ad0aca15742d588bf0a3e084a0d6c0a702a7001468f414b80a217ca053caa103e606b4053818100ee01440a5803303b635342e180af0bf61ad432f85f90d6617c401685ad0b562a940aa86011546020c301836b02a628020f9c1db1a9a29d20d6c0a7030201dc01981db1a9a170c2d5823f154a0dbc29b84bf154206b455441db9542060403b805103e605cc05785fd0d46187413e8a6103b6055213ec1f302e606040a5807700a216ac5308a7502aa0204263869f035208041028cba83e7060455081f30066357403b8051015e29842fe86a30c3a01444ff8cf883e707cc0548a7483e7029c552414b806600b40a581f3150e284c52f8a910b5a15942ae84c70427135c45e41f38296029c0198a8b000a09041b785ab0a6e0abc2b2855d09a609cc541414b80662a1206ec1ff14e9029e1bb8319006700141218213014e0c5c06e8033199a183455c40dd862e0d54118836501ba052c2a0827481bb16b423b8ac8814f06041098231000a0aac5508699042608c46a6802d000a1d2c15785d504d209f405385ff03ea14940f9814d01b9029e3a58213000a08c4157827d04d21a646a6802d00ee014405381f50a4a07cc06e836d06e229f4560822b066907ce2ae856708ba0f9c0f945258e96084c0028231055e09f434c8d4d005a01dc0288a2f1442052c1158a2d066b02bc30083350bf507ce03b85ad0b5603d41e989c70a4a04a2053c0770b5a15742d5856706ea0dbc4fe83e714fa28bc05380f507a6271c0f981288e971a6410982311a9a00b403b800500a21d2c2a08aa493fb0dd41b78ac88e97195c05785fb0d6a197c53a8aa502aa052c3008aa28d331d2c34c80050b5a120c4acc477154d180615c860081bb037453f40a78b5a029a34cc6990e97084c002823105551a663a583770d31241e0c48aa68e970dd43a4c483154d084e0028cd504250c5e1aa8359029a0c5a2ffc541152d0ace2b98904842700b400282b3154a03b410983550bfd084e1598aa501da00b40028213154e0db42ff421385662a94076802d000a062410985ff8a822a8416dc15514c216b42b2855d0b56131c26b87490e9627344ac80cd045e)))) (q (q (ReplayFast.packedGroup 6 0x150c2e045fb81da09342fcc0cb071917ce28a821c8bdb126c14745eb881e0e6c31d45dd856a0b5a295c52f019910be295842f0c45176624a828e8bab142414745d38676022a2e8c25b0ae1173e2f380ae821700fc08541b5836a07520abc12519b6055a094c2690251170e02383e48b670ad416c459d8a1e08620fbc1af0303088c31781f6824703d40c085f519e6048c13482a4850f01141f2427f84fe158c14341898312333a052c0750149166602a869e829708940a540f381e61812236c1830fbd018e002846c80a30144031405f80a2017a030c05100c112be2ba84ae896315d4258408d80ea02320fbc07903ed055e03b815685b3015c16c408980ea022216bc05705ad0b7602b82dc83bb01540ee412580a60492091c0530245022e03a808a877315dc1dc43b78aee0eda1dac5770769156e2b985988a4b15cc2ce43b38aee0eca259c575096512ae2ba84aa895b15d4256452380b6337a290c6ab0c7113e6355868e865f1aec19744f78d76198a27ac6a30d2113ce35985ec86371acc18d44e78c92191a23ac6490c8111ae3458688886f1a2c33f44358d1619d2219c69d0cc910c634e865c885f190c34d44218c861a4a1abc6430cd50d56321864e80271ad400943398d6a185a19bc6c10b650cd635f85b2865f1ae42d9432d8d6e16ca194c6bd0b65004e2e980128637173c009431980ba34ba18bc4571949028e03e80a2814301f405041e780ba079a16dc08306510af6041832c857716ac27a41eb80ba07aa0f4c05d03d107b602e81ec8407020410141fd810207f20ffc08103fd0ae60408c6a8403020410042918b5a10c2147c5ab09f109f62d6843284eb16b421a42398b5a10ba098c05b026104de02d813680e30164038409f80fa027a04ec07d013904d602d81348267016c099422b8b5613da109c5ab09e501b602c806c82c301fc0b0415f80fe057a0b2c07f02c907d62d68436801f0c4400741f38b1232aa0f0c00513dd06b600289ec835300144f4417f800a279a0b9c00513c1059e00289de82ab00144ee4153800a275a0a8c00513a9053600289d881df00144f840dd80b63312067c4a1005502be06d80ce8157146c10c406b8826162c2d040698a1e086a007c00d1a8200341538069001a003c65880e90ad2337c1314069801e02b2016c3850691003e1348cc7001e003411982ab032e02d406080bb1986332403d802d1a92187c38480af040a0064034800513b211b44ed89d501ea00e40b680d30112055c2f886b30c2100b60068233055602d46618cc9017600b412680c119a216dc019821c805b00144ee89df0452139c01689f2801f003411982ab032e032405a8cc3199201ac121807b0b5a16ac50f8a1b13a218a4518800f06c2093410280ab14420374114898b03ee256c14c86270c560a4415886a30d02191430e86610d76078418d86a10b060aec15e855a8157003466182330556065c50d800f13a2090c2dc85ad0c3e05e44fb816d015620b440f884105320ce419b8c7481bb01ec2d58a21042608a42a08537145e12fc0708ccb03c102ae2dc85b706a102a600985d90c410036006800513ca037405580590b7201a469180b50151037607c8d27121902be2d58d3a815b00144f140ab808a01fc2dc85ad1a5102a60be8cd280d7014c02a8a1e805b01ec02a80050b5608d42a089eb015a0d5c05785fd0d46187401681e1035206bc10189de805b00144f884c513cd0036520800d1a9a33ac0168aa31a362a1406f81811a9a170c2d5823f0baa2a8402b82b9015e17f4351865506320dbc29b84bf15520b641728a9e806b06c40ea402d801a353402e85650aba16dc2d58231005a2a8c53a815509ce2a842668aa903d213040d88a57096e2a7c25489ce805b00b400682310b5615041ba8537097e2a8c2ea8aa501de2a84554805705720ba416c86510d66199c1be8333153d00b60068d4d19d6017400285ad0b56241c4f28aa314ea2a9c0748361084200d40aa865709ce1d3455086010cbe1ad42fd80af01a63344500400d948200345518d1b150a037c530822500aa00144f285ab005a0dd418c80eb015201ac52b81ab029a02ec0638537097e077430c86b30c5a0914102820701b901ae02c806a81530dd42d6855d0ace0c0c23b8473032a0f8a035c04700d900b60c08077154e0d8401680a9150a037c02a8225015e17f4351861d14ea2aa467c84c51541019602180591a4500360068a408067011c643400d80ee01ac0bf80c919fa003413a8173154629840aa8aa10c2a0ae40328a2701ea00cc2738a7513f6352452b80390026174c35a85fb01a602ba019c55d14c2032400681551542131c00289e50aca135c2dc85ab0066257c0a7884b1a4e05da032ca61019200340aa8aa1098e15742b284d70b7216b408e8065084200cc2738a7513f6187c0b68179108901ae00289e500d602042d5822f040603a400f801900d10296682808c80d715942ae85ab00d6029423a8aa314c229d40aa84e709ae2a8401984c702a2257a052ca4103e6241a035ca7500d611d42ae80050aca16ac26b89e515462984550815500b203a426384e7015600ca035ca4100d615742d6856703e60f9c5518aa1154e289c1e98421116d01ae53a80a508ea01ac2ae856509ae049c074805b0b562a8c5308aa102aa0b6c26384e70157257c0a7884b0cb6) (q (ReplayFast.packedGroup 6 0x28e602c8a2313e72c741728b30920b01ec2f343d987b228e226ac2ef18750f661ec805d09a2147413f805b120a0b9c5c88ab109a9241613f805d09a2147402d8abb172a135609f89050df10f6616f827f00b60bfc17d82f1147610746198b8d07b204fc4f984d4947703140608c4308f2163c5094a39947228ec17d827f00b62e3409f86f909ba1bca51dc27f1456016c5ca827f027e1bcc37c85e513c928e613f805d00b60b9c1788b9117862ac409f86f30df2131c4824a378a7a170226ac6f909be1bc2268c4d50abe1342324c4550c911c4e38982fb05ce3032389cc0305e2301a35cc71d0d721c4a514c525091a13f44f34a2394520bd417e8a23186928d61cd8a3388aa0f22518c57b0b8928be1918212945b045c36a4a2b880e102437c4a29944601645968a2785e62c6a512c51b01360d4a2edc5db05b9288e17482eb00b21ba2510c45703bd285e22785c0942b031406080590b5a11dc0f04a0182e205ac568427f940e09fa395cb2d0dd30b84590427f8e56285c2cf827f1442285406280c108ee16b4500837b19321ba250bca210b9a285a510c27f06ee016418486e6943f144425a4a0186f6280250dc43b1a1d285602c8a1518920bf45954a1784fe01642d18a171816285617582e9166d1cae395827f06ee016450d472b8e5609fc50a805916660bac6214a1d87220eca50dc30d0e2127d62c6828b13e91cae242827f8e56285c13f8a13818a030402d8479142611da50cca1907ee10243994a198dce0fcc3764a17818a03042c584788e5709fc50c805b172e1cac50b86d9827e1b6250cc27f0e56285c0a386d8942f016c02c8b3315d20f44595472b80b609fc1ef872b034a1bb250ac0c50182016c23c84770b16284e1d183e294232c240a08ae0941b0f042e04a0b818a02cc289838c84ff09fc503c1a50e19280e5018bcd178a13045e74a03940631242618c4a940713142638c5293f7162434d427f940609fc36f83e9018a030c06082ad17fa328c23c86cb082211ac4fd86ea84ff030c060805d00b60aac13f4a0387d2167c501828b0dbd280e06180c100b209a41568ca3024e1b2c2358487087211142e08a018a261ba24ffcca3056227f627386cc93f7110c24349f788a617024e9c519039e274a4fac05d00b6094414249f380ba13c624984d289df13bc27884cc93e308942cc40e3835608b40ee40438086038a4f7c0b9016e14da4f6c1bb03cd153e16085708a97152c2dd854e93d7114418e846e82af061c07a816b0272055a071c0e300d913b61b984ed05820b6a4f4c1490529279e353868d095527962be859693c70e6c4f0c5930ae1277628189dc93bf011403749dd8592137c25544b1859619821d8c557076212c24edc493096927662c983dc93af09540888264884710ec23184228437146c04d821a8bdb020c04085ec93ab15cc20384470c39274e25b856d04c127462b782628e97093c3a549cf98ba171a4e6c459069d271e19784758d4e149219bc33708ea215a42fc07d0102146442f498b80fa01fc22b811702f5257e2c783e292b72f441068b448c3b187419440bf8416081c5a540bb817e02ec041807f109611e413e4959968208245d24907865222fe3548638917b020c03f844f11790fc61c883f1076922f61ce827490bf073c10e46c38d86171a3a5c29b0e9520b62b6826482db05b441645e38b02178a2efc5df0d91178e1368c9b0bc61ac242cc4350d5e3162425c08300fe21061d182748cd719ac1d946238ae6188a416cb6702e22cfa0b6c16b02da2cea40dc237037207a23efc2fb095222723a6c8b111460b2444c474b8a0207c4196863d052506fe0df81c10ae11d260d881e8863701540d5831a841f08bc10781b303f91cb626e8c511796131c622471b80b60f7a37ac39b1941018603082d68d8b08cc15646c19a8a022235fc50d057503fe07f89088d7b014c42f46bb893a16442b846b98886121c34286870cde1aa41dc83b505ca15542cb46b781ca028235acc5918be172232cc4590cb10cce19984868d6716c434f84650cda1aae62e85c48d47206c15089388d43122c256469f87220fac1da469d88d61b2a338c6710d911a6e2e685a28d3315ec2cd469787460a42349c0f902bd1a4632783c28d1f0e741e1468b85320a5a344c5090b811a0628885508cff17342e0467581ce028225dc56d097519ae21a83348ccf1444332c4b50abe1682331c44f073a0f12330c66f0d1a12ac2ab83b28cbf14442e0465d873a0f2232dc1cf04c9196604d817c8caf164c1f346558b260a0a328c39b078d193e2b584b48c930e6c1e24647892a084a322c451064608e2321c4970969190637a81a50e59109e23184268c7710d43578c9a8c7315ec64d462f822a0f22316c499092e00aa315c39d0471092e124824a8c5314e42e04627822e0992311cd2b0b2d188620a8caa8c3f1aa434b461d8d52326a1b1c48d09d509e602a865919fe09e4004cd030012077203dc07b06c613ca30cc45104e9185e68a865283b7126c109406183b60182237c46f074608e230ac51b06a1184e0c68130811b035c01d833b011914ee29d85c086070c0c0384611832e11e2067c4a3019d183622b85c08c170e6c1e1460784a20982302c2330499180e0ca81308c03143414745d98a1217622ffc495096917f621d8328846b08d412645438a8a) (ReplayFast.packedGroup 6 0x8c40f4404f856a0d6419d803b011a02942fa811f19fe0b5a01fc503095500462be848b13ce156a002c50318d1000e0018011000a0b9c1788a42802b11640be40058006004402c805b0009002602d86d905ce0bac5c740038022005417382eb05e230e4001801502761b3c00882f105ce04f4078810505be0314059805d009e00fc1c683cd146a107c13f8bc303160d9406c80090d7a2fbc1168541187900560018139027a004400182df007e005420f827f05a6117451e4015820a03040598059003a00541cd83c908ae115422786d502c2027c50042d385be01642088a0d0dc61bac50586f3096a1bc416584db164100fe01f841c856f10f41c983b2807f00fc13f41838b8a317c64d40d5835627c2057c18301be1af2004c18301b203c405782250bce03546748a0908da0b541698008848b0b9c61c413d8022135409e421180b60f7c06280c10cc611da09ec0031456004409e83d100b61bb41ef845d04fe101c37c41238a2e31ba085c5610ade0a2203dc0c501660e3201fc3d30dd900c652382f505f63102009c0c301660932008ca230026004462082fb185d004e00981830022016c5ca82fb1719004e0088003028600c416f80c5018202cc00e838d066200fc009807b08b211440b0810b05f6048c2fa81af16b5048e0a180d90062035402f410b8186030402d8b59171a2e740d78123181d01ee198814301b200c402c817f0a8601ec17d805f0bd234540d78b5880f7050c0188b5b17e206bc6a280ae8027031405982df14160e341a1834702860364018805902fe013c2e085430a7a004c116807b05f630b4482805e80f708b40a180d9009e30fc5f8807b0b9d00fe008805d17820bec5e34013986e0bec626401180b2016c57280030022060c0788139024a183c678860905be004c5118b268027016406280b3071a042c009803f1635004e1988d1500b2016c57280f100ba2bdc02781af15a62c6c1a18211164a2bec15b8012842302cc00a809d040a017402c8af704222c0411280df048906be0b883668217318c02c805b15ca04e4078816902162c6a009c079035e004a1b3c0d3011509e62c98288834712d42b583c88023000c1e6805905be2864594841d04fe00442418b2680230f3402c8a191652107413f841900b62b9408280c501660e3422a813908be1974377400385be0314059805906ce13cc0018a3f071a282c0088ad700b22cb402e8af704f214f459784c3034509e602c817f0e61068e02e87188023017402d805906ca068c57a8ae31642062c1e9801115fe15044f98a388023131411280df04f20b74005801113e1068e16f806306ca0314059838d1416017402d8059056a0b9456e8aeb07a6062c57c81a30a7a1cc20d1c05d00b2134451c804f045a131c37986d305ba33fc0d18d02947f000c389c059141a1c4c58d4a0d85d22c841708b308e272c9c1798b2c8dc701742c784d28db3016c02c8ae305c22b9a174c2e9147d018e22e80c50182016c02c8021003a159c2ae85ad02a627e448683e707a6018c3a1400595c60b9457540038db20b7c5248a4505f6000c279871316f20314059838d000a016c5ca813f0dc6167c398ca0d0e611b8e20f86e3145b068451646d9948a0bd4001805b0db22e4a524ca4505f60bd400182df14163102523cc2f05fa30d2522c00300b61b645c647018a22276a001c00305e20b9c02d813f1721000e1b382e705d60bc452183d303160d9461c86cf00ba013c5e1800317de150426887011879290e02d8b908bc317842924a3d80b615ac2af83e6946f118c37747158e2a2c1c17c8c028e2b0bbc1718b048bb715fc64d44f386ce176c51b400381b6089427986bd0bce000c02f45db88ba1c6c2ed805b05fe0bc45cc83d30e2928de1b3845d0e360b7c50c8a2b80b20bde5948b3505ca2c7a176c2ed05ee2c6a2edc2df14310bfe2ed8c3105fe30d22edc2f90bb5135617382f109a916660d78598942b08a4684471d8bca3462380c4c70de51b4659682e31641003e02c8173018a017402c802113f2003c0d446ab8b2e1aac35245db85f631121ecc5e10b2d0d9e02c8a2307b209fc2ed836715b22b6c16f80c501660e3435cc41f146a10721b3c5db142a09fc1ec8a2305be017402c8367164e2ca4505841f07821ae451b87188d73016416f8b29083e016408b870109ba2cb22edc27f14550d9e13f8a2b0d720f6451186d10e3a27cc2ed84c706cd27ce28e805d09821c6626887188e3b0b7c13f80590e3a107c1e08a39147a27ca51fc2e5163928f650a8a0b146d28e659c82e51645176e02e805904be2bb21b3c22d06ce147413f83d905be017402d8059009e2bac59a84d10306107437986d316420f340d182b50bb51b461ec80590da22c2a38ec05904be2bba38bc48d09fa12b2368c05907b20b9458246b987b2288c16f8a1504fe016451c8a0b0da214f438b871d080e2cd450686b88e2f070c1728a3d147e1c7426f87171483124c25b4a3d80ba016457a46d185be28e450580c501660e343688545147928fe2628718947b28542e084550e611cb62b5855f07c51b4616f827f0da228f438e805d09a2101c3968718947b017413f80c30182016c20e828d0b26094451dc2ab05111b4602e805b00b22bcc5708b0d15fa06ac0c18367098e037c36889f08e63007400a8c6f02351c0638081a10e61))) (q (ReplayFast.packedGroup 6 0x298a4a2c40712891aae2c986aa952305740bb4a8f851e14c40fe4a8d896e15b424b849904ca2a2e086802a84b3094c12a802a84af095c12c4a89874625e2206c40d133929de1b7838c84b309640154a6f8a6e152a388c0030e21298611f81e8939b0ff420587ae938315ec53b41838af6060a4dcc48517f1267e23289c8933b29844cf89b8886713fc219498d8b260e9c12c857086cf115c62b802b021e0f120f0c67303c109e61b3847708e6065413c498184ce0994128828c92db026c4e6405f9612017c5a848f18f8225b41fd89808f830ff44e041e1931a23c209dcb8702762c5202bc1e10f81000602b80008caf04bc32b498d88c6263230ac4590c2925ee484817492f3114c11c48f192f226344c08a6f12d91f1e1d582908f0f1e1c1f78787080a1e923c3c97b07f21e8a206c40d080210143c3440d91e210343c5467b87fa267420687c6887b0e4c21e867a8c070f8c30183dc8e3f000c38f44eb83de0c442754a878b22133a33dc67b065929a62c283d50b89296e146826082ff15cc0bf413d893a04f2016c513005919e652d802a87ab19e41ea44258ab210921ccca690731029e07080a68ba715ec2e948af888622ba45fca9d117e1b221d2c3a50d75240e28284fd12051a6e145869a802b025c00a4a858b16104c6554a838b9a163464b4a8188b226622d3c4130b4d29fe23184650f95260e23189829333144c33f48fd888610ec4cc454f822e05f21c3c3730a9e255a1bfc37f070d13a627488fc94fb154453dc0330611265e11f89ec8f831f044cb83f70f5d29e605c84789473140451c4a7798c2326a4cfc409133d29d6064838c93e71a1436389f2939f273c3364a73874a15c233dc67b08491f061f984090f8129c608981d304c929be163837b07f6327415b49f38b0a11944f94a6d8362134a1f6c32f0bad0dc61b882da87b315fc1ec83ec94d70ddc22e848694d305240bb4a678a222902532c511097919ce2218a6488670e4c18983fb058e0dec1d9833d086619ca4d9cc8d193523de47b850709fe240a47bc9b30a0223da532c445087626ba4c9c4451325298e45984dd113129861ff89b8925f16042be892e9383101c4b149b98f6e0fec3e441a9882e06a44e046e786da0c7618e83488d6b000c37342af855e1ad44dc46138886184a4dcc9bb07e6267a30ec5730c39077e22b8511096a15ac0ef47b188160fd420387b0921f326c2c0857f123923fe48784ff0a0223fa487c90f0a0e26e24c1c4651305297e28b89da823f11941fa811e8e0f1c1c184484982620f9a403c8490a0a201a398c4630e612976118854894b7164424f8570908f10ec223884694b3115452bc09706a529561bd848694a7137c44249078ae6241a528c58f0ae1293e27e8501100928ae27e8a2a949b0dcc2a54843888a111c4214a4b889e0e7402683c891f7144447d4a49991a1492248c6f107b9109e27e849109b2109a523c505065d27ce2e289f3090d291628182cd0cd5290e1fd82cb076528fe28f85830b891986166866094730a7c19a4a35870a0082515c50111d128961b98546944711942e24a19849a152a507c48b0afa283a4eac50113a926de28e89b6941b353c2a84a0b9aa61542504c4651a1d28062c58caa8cd715dc33549f386ee14742a349bf8afa26fa051c04b014526de121854a8a9f0afc2a748fb8b9a151a274c4fd11f51246248851f09d1242e076824c91fb242c282850311f9242e4858507136d23ee28084ff11f520fe2218447088a20fa4f8c2430431279e073809e93cb198423a43b187620eca4e1c36b05b526fe26c855a92b3140c008490d859a2872482c58f099912b60db84ac8a9b09042a648c189ba230226bc58f09ad0d7e1af882e8e7306843b2473188ca270a393c4550c5d1c6600187388dff000c393417f8afe05fa379c02512110e1e1c380cc8de315ac26646ef874a00aa1b1c4fd06c51b8e2c385c68db3154c2cb46d38582255a367c2c1096907060e081b3096d1b0624986bd8b1213320f0c3ff03c11ad61fa8407132d1ace1c984228d570e9c2b846a3883e0f720d4c99f137e06a44dd469f874e04b432b469388c61c72323c3e50611187e26f871c8c270ff41dc45d38bca326a26ac385061111ee19786a71a31109e30f89e486bf067c3d3434380061bfa17fc3fb07d62592174c1b9046e080a157c3fb07fa0fac4d141e187f60fac3d841af87ea1f020d4c51f188d05fe1fa861c82ab161c35a401189b2004205fc0bf12b1052e2c286b281b7036c0a5415386ee0d0a0a6c2f105d104a626a82fe81e7035c2e940c58876109a031c14301e500de01b81ae80431164512401f88861a7a00ec0fd0c25003e00f85ab0186080c00e80c1121a33ac02d805902a6053407a817f004216b4062895703520d7c007805d02aa089403181e108f60f340c3800d01be04a4157460f8ae631c2304c50b0c8d0ae611b82b88bd30fac1d940618362079a005c40f0785001e11881ec8003001c000800b00c1179e068808b1a8a01422e7c56d09a513ce24a850b096d11b62b7828486cf0dd40cb847686cb1a8c14c829d10510d1e14c829d10550d0e175803085af0b34165889680bf00bc02f42d3836607520c5c39d052105860c88692827b127c015411f8af61aaa02fc0d10d82017a06cc04105e612a416840b38a1a12841908212814b) (q (ReplayFast.packedGroup 6 0x108628d8c6e80a3158c2b684cc805f00bc2708051084217ba55dc13f16fd2ae617880308e4b07c439245cf8ac6173a2eac08301021752387c70f034a1b7255ac38f15252ac628a867e8bb3020404185d881cb0874072809e844b0a8c223832e83bb08940ee464b99b2192a3e2c40b0f892ab62c8828893e3161c14e86c28b4f169c00385488c330a6462a82b103de27c2047c08f043d058630c8161047128c601481e68a33146425b425784ae00aa50bc5ad142d186e2318a3088bf15fc22f8c8e87ab16141ea85c88673093c14941e1893607820e2c61b06720712554c51709792a8e07c80fb05212a4e22b83c880170e6c00541db8a5a076a18fcbf7098a2eda068c31f058501460688050807f0b2401f4a119422051c09f8b80824b00bc01c8af081eb03d40924a0b837e07f233dca0b0cf62b52548c33b006e03641aac3550bed0c0e075830293d3146425a47638ec60694418483988c620e211bc19518ed06e60dc823703cd20ae07b8d2702611e960308047016e0f920c6c0fd0319142e28581a503421d7a285c7a5033e20aa137c36906ba121a02ac50b13d1014e029805504dd22fe19186188b4f08fc0f6444b8b16169a1dcc3f5117d04262258109077129fe62e8a9c94ef23943c4c1a50f1129d624e84d2858315ac148827505820dc2539c5ad08a619fa3c5c40b07fa1e2a526c49b099d291e1938238943316b464c49c78ae6113415089c68bbf161c2ef8ca29417050c09f8b6093d3125415d418b889e062a4f0c5850bbe2a724ecc24f13d1272e222832e84270c4410949b5891600124cfc51d03051d0e23284630e85264e23286ec8e671194399497b80ba016c2b6855f0509212e209871a8fbb093c13547bf8ae20ef4132468f837e080a0f0c50903c1185604d8614805b1154016434d88a61efa0c4c44f0d1d013e029804e80ef01dc0c4434b869a16fc1a547c78aea291a34ec4870d3a172238cc149022e05da385ca0b0a8d17962f285248de7118c65146bb80fa020c1a846ab80fe020c13a42f782520bda12bc2570d551a2e29989048cf7050c09c8ade881b114c20644cb899615c2327c1970555070622189928123164426940138122004c0e781c082ff11140bf42a98552063c0bc42e985d2133c296853504051516231899e881b212c54d802a8383144410e84b70382125410443878dfe11da1b5c59314e5082610e821f0492080a103c1d31525004e380801282e705f40bc810d040d054612886ba80270824009899d0026151404888f114c63464353863f02a23464353863f0a22125412082b30a3a05e415d81490fb905460bc8149081a19ec12081f10d15008e0b9802302a1004e00982098a8a045c048817c83c314b415d417b854e2fea009ca8f00261c642a280910a2205ec1a8835306d61f1a0bdca8f00261c642a280910a2212d425e864f092e12640e9897b03c205ec13a820780fe00aa0f0c20703c206941c34207888611144da405f8de607f2009c091083e004c5478207086605a4385825f13be2f5c5f18b510412017c38fc1a510a11c2e048854502f9081e28884b70ada125c24c8a71083e0994103810d0e3e1c2c01549c9817e2f445a2820d174125ee15e82db02f631f24bcc54b128b14744e04207840e12da465c3811499081e24c8201040e2f4c5a6820b174d081e4658207041a2d22465cb4304122e8a3eec1ef0d1502f61b68478802715140488511151e059c00987dd0c6605e405e864f002618e42bd86a518ba232c013890912f211742e448cb919612f205ec0b1017a0932465cc73021a05f23eec5110f8f190c041895702f631cc25e417b821a05740bd47bf82ba1f1a0ffc22f03fd1c461d189e082cf032c0b345458e0214442de84590a8a2a3c3694709883e0a345fd46ff816a29d2369ca770d4727bc2a4418d831a04ca33acbe1169e08345d445fb84aa25ea2a2c459151e17ec2de85110e0208d42a3443d992a181211ac9ef0469059e05c824c80471c24011820902cd03ce68a803b01e510ce0d98200870f1f743ea87c90f6e10cc3df42af831e2422120c3fd128902460488457022e0f241e581a98736107209dc23d03d102460488aa90a2212f4229807d0e2231cc0868a9081b7090429b409195522a7c3808511151e299433a8459012212d42b2856d070e17042a2853d0702036c1f482af155a1a8a06dc56d0ad6072c100804300fa04ec1538ab104d2107c4ec81a90dfe31cc086826319ca260c06d41a995620a9c20f89d900fa1c44639810d02ee052436981a9088615dc430829f11962a744e489cb08c6140421e46d38af618e43528c5d0b92069453f413b808601f43888c73021a2a8c07e815908ee1a8c20b813a870f157c2b283490da60e1c0658a1891971b1c1978501119519d6532804b151e2a7c380867501420394559c9ef0a951a8e2af856b0d452ac60cb8cae955b1cb40ca8476955715cc4e34a8f8a2217fa304c4950a22182414781b3151d2aa62888642954f0a6442b4aa584a2278206dcb3317be2fcc06d8bc8954705dc12f841f17f52a8620f89d8953f14440e784bc9537114c1d5815d15360dc413a4a9b88a625e414882db02ba31f20adc15b052129de2a88a770a912a66239813b984a29fc09d8b72952731cc12c8a92952f164412b8570952b14440e78a40952704341314a6387fa) (ReplayFast.packedGroup 6 0x349c09944a384ee1e9215dc50f094607ec15d4a238ae634b250bc61701190f861f084d693cf324453586449347316462f86e28f6f1fdc26c87f28bc30f343d883f70f6d15363d887d10812268a267c5630ada133a290c5050a0629da230c51d040110962c18d36852f07bc14b42958c7e19f414a855918c90ca626f85030651055e26f85e113cd03c623185d2815f118c2124079849e31642f186a70d6204e4078863f09ce315442b82b100f2088c0ab8461015d03d631f852101ea09aa119c2ab0466153250ac1f9045527fe529888e884b053c220842493fb040c09e49e987ca0c2a149c75b034a209207ac857052603d463d8a1485d315b42b185690ade06fc174474d8e9a09d2245c503091506be20581ae93cf110c52147398b0a288a012c0250e7117761ac85dc93bb146c50c47c58b1e1f12011ccdd0045189603e8624938b163c53a49a1881e1942315c44f0c55076e28481da809f0b8402748c18a2a082213cc37504f11ce600b8a9a8e230a6414a46e78b5a1c4236cc4510dcd1a1e26f88c08d0b11944d04187809a329a07ac18701e911b62b0846c821f0454087813c8c4734cc25944f989f2067c0d2883289f31ce43d443298ae60ca431184f90aa6277229fc4070a7e1a14343868d0d521b644ee469d88ca1a72306c5150c1926e609089b89377118c34e46c188ae002a030c5890d8213c4520823f00c126e612789e08cc3161469e89fd0b9112462c7849089171124330447b8b1e0e6c1ee41b78ae611ea01fc57509b6122c28181b7007d26a62d6839d149606d2004c0090e15269e55d8b02838b06ac10680390389269627e850511d926760c285e482b711c40ad46038a0e08921f1c9b917f508f61f180f70c0506ee1418285047a06ea1dfc28b0c0d0df61df85c086ab0d641be42cf80760b3c1aa808a8dd31ba42b588be932b241c4b6c47f0ba525ae205863892d30fd42ed494b832a11e23a1c3eb0e85244e12885708a7f111452a453b8a7e14ea40ac56d143d0de6203837908ce2922212c6830d8e18fc33e842505291fee40a87fd05321fea40ac29f05362052470c2a3053a23823a6c15f02ca064411c42d785ae1d3445340198032009408d474d8e9a0b5c163889c921b044c086813c85af0b5c3a648fd86a611444ab834a91df069449a46ef81f61bba33cc25102a219e2416c62d13d1174602489e6813f012404f44bb8b7e12ec132423b8ba2168a100c50d145d00a601481fd040208ec05941d5804a005c0ea47ff808e01ba277c50903b613bc0f046898b561a22295c5310a5512e641684b88fd707343e4c11304c9195612882610caa0734096802a8f8b127426647b585420a6440f43ff88160ffa3d9c3fd0f890ffe1fb83ff13751ebe23289c48b3306bc3e483eb0fa106be1fe81ae845308a42cc43cf84da0f3c65147ad83e2093c14d82928e8f0fbc3a147458ac228823a1c391059a11241d9473b89be12ca39ac0330aa11cce08681768dd30c8c30040e7839a0464132409d81ce0272365c457012e0d4235dc51b12d91ace2b6855f05011a6e2de817c831f063c0ba41bb837607a22d9c35905c216ca33bc95705b6114414844cb8992132a2ffc0eb00e1177617085dc8baf16fc2a8459980f216622e2c99d080e27322c6c2610b4a14be026811a8853239c1fe88ee82b7114c0ad434988b20d221e9cba104462e921c3cd3506f90cce2c482ff8a5a2932003c0070372078215bc5ab0a12002415b814b82d6052a15bc36d14e62a041c3428f8886111c3f5416b834a067c3f2414b8ede06843a9403188ee02ec06640098a12173400485a10062285c63c40318b9a16ac28485c1001216842c5858d0af2157c2b180310a8e14742a8824308ba31e4539845108520a3c10784f302d60d9413281050382052c4b241c185420a6440b416b8bae19bc0e0816b0b8a0adc35d86cc82d7258c17f816a856f244c4ff8934801314242e6800908e6285c20c416b92ca25844b4890d12c5002628485ff07d200c42e685470a5a14742a8824308ba104400482b70b560ccc28485cd0a8e14b428e85ab11fa0f4c3da87b30b060e4c2e286c70cde19f41da8c6502d62a043ad43d38a1216ac2e6819f034a31bc41243338f5e067c5408836856f0adc33b87ae856f19cc15b8333059a0f4c3d64333934a26544d485830b8a1b1c365867d08d60ccc35943d3859a06944b042b787a61ba415b85c480131c3c0188411192211c428485cd0aa2162c2a3852f04861174004824b0d36147453987350e760694399473b853e0a843ff47358382258c4718961122e24d441285770a0e27c2399c79f13fe1e5233bc1a512c50ade2c1899b134e0adc33b896b0d76252a374c6c70cde0adc0d2896687a71ed43d787b30b061714175c671056d00c60188733029a0bac61c82e716610bae17586e880630f4c399803116591cce28485cd0e2615421e9c5090b9a15441e9871381d201c21e9c03100f7289c59340098a1209fc39a85890b161d0c399807b0bfe1c4c018873b07a6002239dc7470e760dec3a282c909b630e239ac27f08ba016c001873308c60f9c1d187348e8709fc22e85610b1619143a14abd87362942391c57318e91aee2738d3c8be7145c2f94313810601f4040807f010e2d1c59e8313029e1c8a2f9c4550d7517be03e80810be501a603e808100d1))))) (q (q (q (ReplayFast.packedGroup 6 0x135c22e82790ba518be15087fa89af135c3e284d103c60e6c387869f0056052c22b862e89af09e426b845d133e13440f185910de21f142ca870f083e257c13b814b0336169226bc5950e1e094426b864903c61324550856704ae1654550841f07be09dc633814a8c9316543648aa0802b066c00a44d78b2a135c0a581e30f8a1c3c0cd841f0b4a09dc1ef44d78b2a135c2b5841f0c910ea6633858c84f715ac1f3427987d21bb41d4839b04a2194413d8279089e0f0a328c39b0c910ea637683e90f8a1c3c12883a90ca2044409e80c3005519262c883dc87530e6c08c80e7078619242df85bd075109ee264895f025e09ec37383148ddb2734375c4df080222c2370c5bf0b7a1522364c56b0121061e0c383c88d6b11c413c46858a6613422efc0f902c91726088802a8883126c1604367822a0d9a14ac2510e1e044c348829506d3078c048434388ca0fd40c142958d6a2942120c443088e20da111c83d054623d20aac29d0de6118c0a782950d8d02be14e80ae81eb0a8c3e3407780ee07040aa84410482088c07a840b0f3d03d61a1824f0b0206941dc84810e3a17242ef84d90d8e03d43644343834220ea120c1c10c72174c11186a70d4a18fc0c588571072053c0d0896682ab17140aa4223926a068440b4155854e1c2203bc44100ee088c12083430f3e102c4b581550d4a118c0c5896686870da41a145e388c61a121b4c3e908ae1bd413f4343849e115c62c86a70c7e1c64388424180ee115c1a1898b022e1532111c8ef0f3501de22085810482088c03b88f102aa326c1dc845d08c61a9c4b289670c7e114c4ec869680ef05a42e2807684470a6447881550772117423189650dc2259a03bc1a5049e31640aa89a30bc61a9c35883690c7e139c19c87111a7a088c03b42418482174c1dc845d08c6251c4a486e188a61a5c20f801d07bd18f604d845902f1110648b81a50f29062e62e863d0316328a1f0c12113c1062e22e818b10ad0cde2318a1a831705240c5407781be01da136c14f08820cda114c1b909a10616127857b1346316435386a50d6205540c2863f0c6a139c1b4833904d634f406f8228823b161c1978d0f0c6e1b1c22e826b04da171c0eb811d0a3a0f822a6c3c900ba0e841cf81cd038e00aa0e0c1c10a9a24d20d4c3c903520ffa22fc43b08bd1b7e0c6817686870d0c49a829f11ad0afe00c82648003000415f42578002095a0c3c001030d043e000810e8dab000441646558002195235ac0010ddd04f6000813c8d2300044864679800219e2295c0010a5519ae0008a968c5b00043164031800200c2206c001081919760008a8c82e700040b942078002081a1b3c00106cd0966000825886ff00041bf424b8002092a066c001019900ae000802a8c97000462b45e18002316a2a6c299053a2092245c66b0aaa187223ac405075d0906120894c88db0c440ed445b8a36026c10e43d189b2227a1d7c48b08e90d0e14d829911c504060008101148e00aa156c571019f000406742a5859a258a13fc5e10a9908461fa89b2833700040898a8a8187078c543405d80ba0992060c1170c4e15bc549407988b6170202cc44f0cb9000650386b500f21be402c80010d6a01e414686f90b26030422e84cb1425030600086b500f20a3412886f90e3628f41f486e7146e174a03cc27f08ba212c4c9405d8ade0f2202dc11707fd003e04d851b043d000e1fe88590c25000650380010dd60d0c3868003081e28b41084003940e000437580030df21c3437689690d4e003c31f86df00b6115c08b817702922a9c370405b940e1c340d086d48003281c00186f9140e0004007c05b00ba25ec236800f154a01661dc86ec80030a941fe870d140e069c0cd86df18b21a9c352866f18ba18d400086e1053201e42e94001940e1b7c221834305be030c0608059076a15641568ca30dc6119c6448b03045a00045fb42a5875e000c06180c1079a106c15283d08687000c386864b0b760d0c0ce86b48c971ad402d8059083e28422ddc11713a22a4a1e8c05b17ee2dfc1e88bfa800727d43868003089609fc0d289928007030c06082ad00ba000c2e68bff0b46162418f87368b3308042b5864489970fa42e9424585360a74404415382a62cc41228c40896f15b42b185690ade134c4cb805082a7054c39541a38a2e11540d144a3882a16842dd85bd0d210ffe22b83ca8757157c2b0841519150ea62a38549121602dc065838d141906c624c81b1096d0e9605887fe80770cec01d82e1056a16cc32582d086d7285c2d942bf98ae0f2212bc36b04ad09c61ff859882030eac1d4802a816304043d2827b0946011c1f280b70e9202c401981b100b2098c07b8a2700561e341d241018f4a2a0c3d28a4b04e2011c1f280b70e9203ac0588033036201643c68a43008e0f94075805900661e9405880b70e92292c13884cb03621e341828a41020227f20a8c2bf02a1132e3d28a4b04e2011c1f280b70e9203ac058803303620164524878d09960c1462b898d13fb00ac1d2841a931b011c1f280eb016e1d245248305016206c402c80330f1a1e9452582710996315c12f89fd131a106a4fec56b13f9292e3d2804707ca02dc3a480eb016200cc0d8805914921e3418282510996315c13186ef0835292602383e501d600cc2a54a4398ae2906265854a945f12146134a2781ee) (ReplayFast.packedGroup 6 0x190c2e48a930295009600a8a8f002a0c542ca83ad06961444387828903a6072c0f48027014a106c0a5819b004a0634185806502e9009628881e9004e0094096815902761a6c0c7823282b30194186413b8d361cd454c412d871627a2052c0150a220c5414481d3039607a401382ab069620542c983a7025a04ec12f8103029600940ac80a5070611dc34f41e98e1e07a2144ca65002907a631684b48197110c22288a2814b029406581e91475029638782890a96092c052428994c2347c14443bb83d2298452e43ad87fa102c3ba40a5887a029414443a9893207a4359437d87fa23da1a5ca1f092e2a3c1c28aa90a22073c1a5806509a90d2e1a588fd02ce232a1b3c1a10ec50d0e12f8a64862b00542ca82938026052a142c885033a0a4a141c77109ba1df209dc28502760a0a16bc6d908f106c61c48381019904ee0d8813a85571c0400a4295853e0a84402427b91d60a6c4a0427988ee0c541b6854684eb0ff43e142738a06272a138c70f0a2a092c2a84015802a093611b82398ef60694447423789b2056e3be81a5112104be3fd862f053a0a8c46a412b8b2a13643db81a1112103e626c8503115102c61d1815a81231ecc26c840b0ef501e634383d10d0e2272039c64910ed019e1ce844f0e9a03e413a4023816a29e200ac25100e600542c8870f0046019c08c8111027a01e423980910736103c11b895e812309443878119022204f42c8807908e6103c18240678046094403980150b22019c03c84730736103c0954067804601cc00a856b078e0f24207844f08e5008e1288073002a1644387806701220e141c580b10232044408b85d107ca04f418583bd099a15c42a080228163019c128807301620e6c09780e7087a08e41e583ff0dc214741264239812216440398067016215ac2b383bb099a14f4314412f80e6019c38780b1073e0e842b58369005502c612883c707d2098c139827a8123005403980910232191c64a8066812302c40488066825715c42dc83c481230944048827304c502c6039856b078e0f241f485bf0b7a25142a3406784a201cc00a859100ce04bc095807901620ef41e085710b5616dc69f800d04720caa108c51308aa08e2058c12b002a019c2ca8981016202420f2c1a1033e1e820ccc2a1103904ae3878073093e12742e48015025e103c1f480670b2a04ac264854b14f62602095c49b0e1e09442c885950d0a0a240958978825f019c182801480f316b41ce857080cf01e41f4894500cd01e6387801500ce14e429e852d07060e1412880730b220624195800d05ae15c41be80730e1e0b5c1b480730b22094400a8383070a019c296818906560034387853500f20b5c2b8839f074204bc0b28263033209dc0484067802a0e0c1bb80730b221c3c26881e300ce15ec266856b093a07942e483c90872142c232821084af171c36684e705620d0c445424d8686142a11cc30900ca0d4a0c1c183061d07962b5810f1525065e325866a830701141e3412f86ce0ffa058c0b1061101e61c1838b019901ce00a807308ba01e41c184cb060901e6039845d0b22165403c8271025e15b44cf84cc825f165403c841b002a0c142ca8079083609c40c181e303ca01cc22e80150b221c3c1c2838b019a11cc0c885df133e1334097849b027a09e4126412f8dc21104266407984a2005403c8073060a0fa44794079802a060c0f181e500e6164438783850716033409784710322065c277832b001a08e412b84cd0a7a14e403c8295082e012c0ba4239802a0e14039837708ba1cb41f486730af626ca0c1c07303061844128859112960a220c1c0150e1e13442e785350d6a03341c581830c9e2ab20c1c3db060901ce00a85950306106c0398383060901ce2ca8183002a106c03983048257127c12882390c6604ac13c813c847304cc12580f703aa2602039c59109de094400a838b0b2a060c20d82710b221c3c11c82ab03c6135c2a085df075a01cc2c683a9005501ce2b8826300e606b21d6c0150b2a060c20d838507160aac11c870f03ca033426b85df0a7214f4128859104e609dc1d685ad0ae206642d6842b0b810eb6195800d0ae20eb42c6c01b13d1135e2c884cc8557024411cc251002a0e2c2ca818308361c3c24f849d0472177c131819b0b1908e63878183002a0e141c5849d1386127c2b582510b2a106c15581e5099209cc13b80cd0bbe04f413c824d0dc208e426b45df802e27a226bc70f049a1b840cc859509ae05942ef885489af127424f819b02b205f44c0804b02790aae0c1859504e209ee4a284d084f3073413280491181060e00a85910e1e060c06580c907061a2c29986850556152c24f849d04f609e40b34417852a09920c1c41703ca0054033818307bf0fa44a2406783c6079434f870f0f8a2414015856b00cd060e38783df025e060c0664417802a1a7c38784d1012214d42b5813d00cf195c066838b00ce0c2213cc2770ca9060e1c58304802b09e43d88595083a005420b851d03060624328441784f2165420e80150b221c3c26682d78d92052a00ac0150a3a09e426b89c0802b09e426b84d10296078c2ca84170b221c3c266849d0d2226042d2827305ae196400a803485af0b5c60945c982321722364c4570ad6043c1e246518bc6137c39844d78dd6226c1f7889884f3135c28e82791381192626f887e89af)) (q (ReplayFast.packedGroup 6 0x17bc125808f01990e0e150829f0ea9039e0e780e686fb06943cb435f83de0ce20cec19d0ff10d1e221886a865b124c55e43198b2a0a3400c82a717fd0ba60d281ba858b111c55542ab834a1e3a14ac299053e2362141c8e5053624da13dc2a10532202a12cc2a1053e1fe2112c5010449039e4eb82590a3215b4073427587fa0eba131c4df0a7d09861fa845e8187127c061404f81ae013a0b0c45102c1096642f86d4849b116c2758614847b0b1424784aa835f06bc0d0835e835f20bc0d2876083330d1c0cc81ae846708cc473829b127108ce14f829911b506ee0dd82a105321d5a10ac75905461e120f3c80d0546233a0ebc911053a20320ddc759053a1e620d7c3471275068e0d188ed0536250a0d1c29f0532237a0cac195104e0a8c4724195853e0a84400417b82f624dc14e8826830b06144a1829d106506161508299104105ee1508299103103e660e8b1905ce305207bc25f079101e63dc83f9135901ce08b80c11526074c0c24051842a1ada00cc019002a16540ac814a804b15bc2b189ed099d00660288025003228d4039405180a2032c039817b0122095412c8299037603e445384ff1185014601280150b2a01e41c185330466014452d4079803201cc12681cd038e00542ca870f00f20c6407b89c5051a047203cc079004a152c28e81a3138101e60398019004a0e2c12681c7039a1c3c0ca80cd0a6a08f403c83e9061501e61c5870f019a14d42688079023a1f140eb80150af6326c3528635077221b43ee887c832b01cc12681c7002a0a9c1308015018e079c1f481af0506163c0ca85e107b9098600a8073038e031c0f381cd003216543878079023a2fec4e2841a849b00542ca84b714b508f61d284d083470fa4182417b802a16540d14019803203de00a8595051a06bc20d817a803301cc00a85950346093403980150b2a163c25b828d04c6098400c81cd0bc2046c11e80f707d223cc1f3417b802a05ea103c27b053e0a6446e41bb802a18742aa85810afa24bc0dd8a45126101ce03981e98296144400a85950e1e2054538865d03d2009c103426d88c61eba039c0730499096643f84d91101095e14a82ab105d095644784d91121094e3f484ff0fe907fe205827480f3165400a828c80e7005403c807303e316540acc28d0b75029608b805880f3056403c843900e6005438781af0b1e12dc05286730b5a0e8c2b8849d093e1a44206818704c90296012815907d202920cdc0b107460d34424415992da01e2089c26104ce044c12c411d833609641314079823a01e41be859503e2056443a829b085101e608e870109d201e42c081ff0c3908ce119854a8483090414f829911990906488829b119d047608e81ff82b221d40c9c29b10a1056614f8299109d047600a802514be0e140f8811d03260ff40ff407982b2090414d807880e701cc21c8025049e144c1c2870706a5093e22284470fd101ce380807283ff093c0ff8906849f316435884e7134626dc15841ff83fe234427e88d283ff1404282893280e700542ca828d00e507c61d489071a1a14741f481af08ba124208ec9a51456263a039c07307820ef42c08573025e1f8c30e832f049e0fa431b86c7023a0f3c3f6407384a607fc09782e9002a0a9c01281f117aa01cc12a84e9070a02941ef854a84ab093c2bd8573065e0cb4686890704da18dc363818b08ba0fa41e7847b116d07fe00a82a7025e090c12980250af607fc28e8257075217ac27441ff83fe2f54039812f0c66059c1218253004a300412a83c509f613a41c2845506a6342c31284cf04c10f162b9832d0e4609b40c5888c84ab15cc427887518ea1414272895c80e701cc120425384a604bc12a43a98ae615ec36142e988660ba41304255804a07c403c824f04aa13a40c983850a960ff44a242558af615cc30e83e9023a06ba0f8c1a110e901ce03981f102b1094e31980150752094c12a83190262133c1418944875309841d4826280f301cc0ac80790a02088a1e0ca4f100d0ef600a87e08753075429742bf84a60afa1d3ca6d0bc10c5620d830e85070fa40d7858f0e5a134a120c01510c5088e1fe89068377005443441939206240428089bc831b163c2784159802a2132052c385060901e600a886a80e70054439402580e616540dd8315004a01cc03c85730fce063444b88530c061a9c3078282804b00540398079062a064c01280a50afa090442987e71142298c1518158814b090449280a50446266c2c083fd0c390c560398079062a16540dd4079802a165403c81a3851a274a012c4550a26068c532811100490c5626e8073062a0d2e42e82a30fe50c5618a858100e60d2a18ac4dd00e60c521a5c4dd118e21744ea87f2862b005443841bb802601e20c9c07300f1063600a8866830b072c32540738e0201ca0a6c32d18ba12046514073832606ec54a84bf09be06344ff8073080e061203dcab9029a01ea0ddc70103750aae15188e88377101c26f818d18b20f5c0dd4207851a081a144c517143108ce69284d08377216c46187ad00e501de2ca84df00ed064e00a818f8b2a01da0c6c01510dd061614c8184830f012c026817c82b3140430e413b8abe15b42b2856b037603dc09980c703260ea2096c5c9079102964d5850111e90096321870f096a15ac2b2855f030d005600a8511004a287c24c856b0e1e) (q (ReplayFast.packedGroup 6 0xec4309406788a60d3403f4049819a0dfc18e403199260bb42f24025804a0c64114812a804b165400283190a1a16ac252803100ce02ec2f6852d0936076c0f080b305760c440f781f9004a063c0028d190d4e01242d785b1080e12c41b284550b921532012c3850a9600940bf40499a321a9462e86a70c7e01240628c550331031620381a101e22042024cd190d4a3174353867d0632001406280490de624f2062c91f101a24440a780c4817702ec2bd855b0d4a3174018815503ae1bcc3da40bb8af6156c35884e70d4a18d462e86a70c7e019c102803102aa05bc158857b0632138c06f80bb03330684379881e82df15ec2ad86a518ba05bc2ad86a518ba0684212881082ab06640ce815482df06840b74155928220c40aa8988833b10944464199901a067c3c9417f841e296a05dcc5503ee1f72033c319045200c42bd855b0d4a317403380bb053e0d2c1508425100502ee05d857b0ab6019c3528c5d06320014371851d02fe0d9c1538185983a131c5de417f83d6206c0de86be80cf0ffc09781b080630c640028031070a3242018c319000a0c8c0ed819d13ba00c42bd855b0d4a317418c8005030a0014252818f0af6156c357846b0d4a317418c892300ce05fc0cc82a705aa3072033c80d123a111c39c806708c106760ce8319000a15ec2ad86a518ba06120d8c50501ca1f920cec1e7017721940ce8505017506660d08812817703943f040318646114405d850d074627ac4208645032206641a78093006214ac50a41998a1a14f450a81b0830b1b8c1768ca282ff0684407417b88ba1662072c447036d027e30d809f08450206191850d073a17ac31588bf03220b5a033c56b13cd012668c86a70c7e0acc19c851d03de1afa002c4a5000a07943f440058a06001426c8019010208a40724005809205ec0bf83190016071c0e18503141e15ec68c80050d4a122462e81bb0452067c033417f8016070c281844504f905ee00581c30a061114097827c8093140c00581c3107e0122033c5d502de019c02c416f90261bcc42240e584aa0a843f94081863205fc200404984fa15ec2ad86a70d1a12cc1668364801729940d7829d02f60a7400583b90331002e14e82e9030a07040b7829d0102094413281190736164c097800b0b7e16e407281bf00920822040c25104ca04644eb85ab13c6020409741c1853a05bc00a81bb08ea0d920c2c16f0b260a741288265002a10a41cd89d702320ab40dd81c1030a102c1648a28855b0ab4372819f0df910a60b7829d0b6216bc00a82a50f8227943d1819f10510a76214829d03c910a614e8827034a1d7214ec44502de140c0c5c015036d05be0b782e902de1f9414e887482df0c640c5816f09b222a41e883b9114905be0c5842910d216042ad86a70c7e1fa40db816f10ae21e2214c18b10d21604443855b14ca13ec21486b109ce1a9c31f861910f1062e281818b09b20c64532843902ff06843f983d102fe1fb221cc319080309541e8817f1115062e0ec883f089a10fc3f087ef0b021f8c0c5855a83b3140c0db418183b20602194c4070651084e1658212875f04141d743ab8756128a1ecc5851411040614c899480ff01fc080415787fa055a193c5850d3909f61938a2280ff01fc041827c879f152c1a889ee842710041ec409f8a3a084a024c049013d045622b811502f901e603c83cf07de1eea215c0e9043d027e072809f016e080a0cec19d0f0510a6290885b0a0e229a048ca230122241a156c5ab0559105e31381df135110360ea80a182ee05f402580a0881321442808892858316f416043ff8f0a033e0cf87fc8103143c067808101c90c1e1c2830687e70fcc3c083f71175021e3fb88ab010e2182028c04b00a1023e28a808e87f3223c1fac88704ea22221f9c40b07ea1dda1efc0ed07190f763168a1e8337163c0cd413d827a1efa1edc57712f9019e03385c8864f154c19343d18a5a126c48242f983de052437442ef834a1eac0cf883485db117428e859885cf2ddc09c8b8a827f04fc5c142e587a21d9a13fc2ed04fe2b72031c5e300c503e607c82e5161e0bc460742e585f60b94588427b87d2182c13d406396ea2e6c0318b1685c70bbc17182e685df303c58782ef18250b8e17c82e31621062e0c586a4814302840be420b97b22eac1058b528143028405a890887af130c2608bb8878b16b44fb429596ae308c19d8c148053128401483c485070a5414140e581ca0862148c7250e4107d614881f50b7e054c512867687a306843d54383895200ea193c575095908561c1821485cf2c541738c1880cf0c9c03343cf880a01e21e2c3210c010c96192846e878315a41dec7ff13be099208ec217043e143c34741138226071c0e6811c823716e42d685b70b56046c0064245848a238441143b78736288217bc65b039e15b428c4231846227b2176c143027e2d92094c2f702520bb41db43538b7a1b4a1a8c5090aa1017625d805c8683102420387808277124c09d427f82722baa114c52d0452078213dc27f0f6209ea195c45506a1096638a825882a70d044e1411b86a60caa013c0270036046a03dc07b02a50ede09486d0874f15ac2b083a684f710241f987d084cf277c3ff826684b3301458482e71811075e13d81d683cf09640f343af8d1a19bc2558557076d0ea6040807d04390a9616482a4811f) (ReplayFast.packedGroup 6 0xde0d288948047008c050801d006e3304019803b821e00ec0688015095212e44624041984205145b8403b982605145b7403780462fac0a28b6b050e03ac2428be880470194181802300660e945f48b4b17ca2fb45f38bb5098a16cc0cf80f30ca5008e020802306060284032803b17662ebc5a08ba5175a2eac660833b01de2da401b82770bea2e7c67f84c50b65010618180650e26277c038806f17d22d2c5f28b6b016a005c19d8139006e2df42fa813319fe0f342ee8be68077008c18180a1003a00ec6118c11182e2fa400a84a919822dc409c8b8504ee2eec26288c514ce232201dc2df00460c0c050806501c2010403a8cc116962f945f3803909520cec15a803b05a212fc262864d176a17d413b881b009e023203ac01d1301010660a8c1d17da2d5c14a8041056a330403a8b7705ce05c401b8277059e17c45de81070635013e05f895b009d0286011801d0519008e0328b4f01a6008c1818bf917ea0cec0508b6d006e17dc1ab813d17ed02861818bf900ca2d3c5fa833b13be011416f83e517fe2fdc05b8359056a04f43348cff0c9a0b6406c84bf063e1d245d4402397f605140a08b6d16fe148c07583e2803b007405080eb17f2019401180e90cea2d3c5d48bf5011a0cec2fa864d17fe2fdc15a80d8814300740328b4f00462ea41f2804517ea2db40a28bfb06062fe45ff8bf7056a2a42011c01d008e1ffc1f280eb0896008c5fc848317f9007600e80a10e0207cc032804707ca03ac05c811b016a0e942c4859f09a615ac13881b481430a2c05081b10039028606280c9003a02841818589097e01941438cc1016e04d4269849b093e080c07f4135897e01940dc80ff842e013c38f80bf04162f745ed8383168903160f9801c8143007425f806516ae2ecc07f8bed041a03145de80a1026a3072050cc270142050413b8b8a826b01945ab830318460dac60a40ff99820b9c5bb8145184e0a2c06440c5835607140ee401d80ca05ac00e859f06060a2c06480c30826031407f828719820f3a07fc17504ca05f422980ff032207040d28982818b00740b583030b3e0194019825f0bae05f2061c7ff037d0076145816b00ca0314061801d02e9043e5d8814516d103be5b4813916f5013e5d78ba1175a2d045bd8bab07a602fc02740d1984e05145bb40c9826a104c038806f016a005c09840c5850e330405b80b901d617341a88a6e8187030c09c814116e5030e5b18145170d02866138147028a050458c8b7710562e2a03ec1a111d1006603e8019002a08a203ec0c30632164408b807d08ae12942ca8981010607544d480a08107045c4c581da80fb030c03e85ad073a22f4393831901060344335407d80fa020e2b585650ada1c9c4c5810f0cb212940da862680fb01f404180c501920b0c4c587270cd6017a064c07d0186020c062838112ae054402f40c5870a1c9c1c4806d01dd020e03e87270a26020c03e891300bd020e2da80ef190e154203ec51308ae031452c807d00be192c0f184d280fb01f4041834e818b0e7c28980c30702255c36580c51316192a062c36900bd030e11480c5093614b42ea85ab029e030c0648196809b13bc2c88228809706cc169804b009a1a6c0b241b3951e10ca0b2c1b303fa083c21985310a1215220b1c3eb08ca110c1c8873914d21b1c337813907e10036153800c813f1a9c352867d18ba027a09ec2e106a904d609a8137002e02d41f2409d83f20872031c28d013a16240318565054e003435e84d306e608fc51889f880c704f41468063013a05940f28a9302c615ac2cf822e83cb12dc3134063827a08040b280590ffe07943ff8062845f16241d3823a840304f404e81b1896e09920b2c41902c904f6387825f04ba0a3404e858902ca10644eb81190279059614681f3013b02742b483bd02070a9c093409d8e1e0a3404e85cd0206097c0b28a81036218340fdc45703aa016405041b18832040c3ff812903790596081825f02ca1ffc20c805903ca018e03185e3054e11cc0d8801d03832e2409c8b7482cb040c12f87ff03f6198c1e383a102ca0704031c2a700c507ee081825f0ffe015c0e082a7162a2dcc0a181b080c711cc0314103829603040df809d020507de2e682650ac616820edc4570a99040e02b8419020506fe4ef806500e206fc13280b508a617ea08ac115111d058e1e383cb0ac216f42d0415380ca10ac0384103854e309c6098bb10fbe2c5204ec09d03be10640ed409d86860bdc14681db0b3e2a3c25c81d304b6144433f8a1f0ad6125c31681e7013a054c20c832b00b21bfc09b8163020507ae05b85f883cf23ec11a868083cb0a9c07c41db851a075e2e6866683830a9c17141bf80ca05f20dec771034a22120d8c79f03421d6a0cec01505650666148875082ff0f941d28c95050105e6177878082df15d41394155888622d20a7c59103c20ae417f412b887622ba08ac88905962212089c773059a1dd2066c1fb00cd032604a8114818b16ac0a881da81670b2c164896e80d3031c064853680bf009402f8459063216ac2ca80cd0842150c29e806901660312066c02500be0c642ca86bb0642020c062405f894a165402f8385031e137c066405f82260c640128459046e126c0f0852d0a960804319822f1a96017c0bc41138b2a0336153828d17fd031614681128177116452b407f859a)))) (q (q (ReplayFast.packedGroup 6 0x1bcc35884e700be00940d382b10486089c02d873f0e7a32ea02dc4530172061c033404f87a20c62023c4df042500d602782050b2a011c039808308ae129408b817d012e016c01a81a8810701cc027804708ae08142528595022e09443a28981082e1032039c04703e2013a023c0250a0a15ec00a8205025e288c02387e5004a02043528c5d008e14143f1810108fa1a0a027c04f00e60a6c03ec29f10e901ce00a8072809f0c64114804e80e7028428281b6809f017c027857b014214142528090809f129414f804f00db13641fc404f894a25fc4bb825504e9011e0b480250a0a0a8c00a80e48083010401280150a0615ec222812f144501062ca804100fa2012020c5070662210c12b8573065e1a9c3f88041008e088c4584047801626a42bc855b002a00fa020c1a1130e02bc49f403f82f200940d7403b8106052a014c0290eaa06843c24029834a033a00fc57507b5001e281868d08920b341d78622800b00a43b780070f0200143bd805f01021a9462e86a7002a052c00f876d018a1a0c3b4847f0f8d00a60038781003e00143bd85750ee6140c222816f0d4e02043b5814d18b1001e003814b003e00143bd85750aba162c54087770ee6140c22283d8800f00a43b98445000d00a62e6814b003e00143bd857508b2144c34483c50efe1de427e806d15061daa003c76f0296007c002877b0aea1dcc014850302de1df43638a83000e1dac2c38c7519461b8c54e83370486117428e87770ef2152c3e289c3151100a6002877b0ee6140c00f8575007e0cd40de8435150a188465587770eea044c027401f8ede0a643b64005800a011c0a54005808200142e685110076007c3bb806b096a15940de802907d202843ba83b3058e1dcc091814a808300142e6851113b600ec00f8777096a125c2b58a8f0efe1df4532858b00521dd42bb80a10dba19b421a8c5d147e117423183e70ef207d407e80410ede28e43b4404780521dd41c98779000a173428883c48077075c0024029800a00a40168776805303a4002c6dd000a00a41f98341037a00644d040298f0218e435380050f0215cc36e8a65153e072c0e980730ea61da436e8603044a1dcc3bf8029007500163c08005075a02843b98047153e1da2023c7810a0e241c14d876c800b011c1498005070a1ddc05f830e808f106c20f8385017e0c22002c781079a0fcc36d86d705be001405080470662297c3be81e90afe165c357846b023e11944ce85290a4e029c24340478f0229943b983cd000a106c2bf83f303d2165c353866f01a20c2c032804716be0f9419d838b189d0016002818903d21de41308377060903a628885cd003e1992068c77501420e442f440cd8a22018200fc701003e077c0a5401f8a220fa42e680a113e619bc066801f020a0bdc54781e706ee0c9a066c889034a1dd204ec50f013902ee13d85c4813f0c5c03185ba8103005468c402180422aa2027c3e9143900ee22a864b0259001e2e685090a5a0ccc0038548805b104450040218b9a0e140684005882a103c00287d10df6008422b8073022e1f5c02c81db0aea1f543c88505009e0a6c3ce4021800a10541724019822204641ee4005800a00540f48019004a1dea00cc005002a0082002c00514ca0fa400c8525081e033412f805901d10016002840f0f9a0fa407085248033001420783e90632149454786a514fe1f32002c01900be0014010c41502b100660108019005a0c4404083e9081e027c27c85250d4e1a54346871709fa0d8c0e181bb03de0b14055875f0eb21d5c121803a813f14943528c5d0d4e085404f84fd058a2a743af409f8eca1e3c22380f4804300641c28513094a02ec010803588aa103c0608117006a075402c8a330dbe042c1578176803302041f485250d4e1a3404f8019018215ec0e187170f7a26d43ec409f8a4a1a9c346800b03861c5c3de87650a06271c3d4408187d21494207809f010203a607080f10f95038653f86a4813f14241f485250d4a317420780e90032038422b86a70d1a140c06085bb022e070c07b8ab50d4215ac1ce809f0fa503a63528c5d0d4e06ec0b780e1953a1eea06cc5650cbd035e485854681a3144453e40cd943e04ec2d240cb8ffe054a05fc0bf14c9032618f8bfe817f0e940c6804707ca00cc0758a8f1565022e06b83870115028606480bf04d2028418c81548193032c289828f14e604aa050c0cb017e04ac06483230a1a16c4050851d0b3208ac22e81ef194634e419c40bf868e2a0c0aa847f017d0326221887a818b346435386b10c7e139c31e82b10486052414b821a817f005438e40b98a1e087c2ce8095019902b62b4855d05160efc0bf80ac8143161c2d885c70d8e18fc19c82f910ad02364c881a50fb501d621d89ba80db161c19b405585d61bca027c43b066a10dc1cc404b8096078200dc01b0206010c03680b901d632a408d40378516018a011c5110d9e008c54782bc8047008c01b854b09da287a020c1d1039200aa01bc5110d9e299410785ad006e10b429d805505b6073c0b3403b88ca198201bca1f0a221b3c2b5849506e20b040fa40238a222a3c36789c2801314442e68008803b008c01d80a10606308c00a801d006d00ee050801d008203ac1f28287008e00ea020c02300820c144ef4023814200740278a2f003a008c1bb803707d2090c4bc404f802a) (q (ReplayFast.packedGroup 6 0x8cc2bd800705060014202804b040e283c0e182650a260e1408283490b360c4401c84271922068a025c02904660014202812f00b202043538251002a001c14184590af619bc34685b1009609943e48105021a166c1da8039071e16b43558678809704bc0e187170096068a02cc059048100a62528013008200a4060811703f50166134800280a705ec01c4051858e06f2009c00b002501061c28210807b114401c40138026000c11c40398022223201bc00b00c500ce3a18671153900be16581bc805301040ca40018002002a00dc1ff006a1e2a006c00d003634fc4fc40238b4216a42c58036804302841974013951e002c18c8009002605e2004c5cd0012008454180cd153e00a415b851100720a2401740099506033401485cd004600cc47d8375001201ac23c403380462a0c06680290b9a02f41b6806b0011008e54180cd153e173428880c70046016c0194039818e00ce034803c805f00a42e6851104f100260148009056e1734288838d07be1a8a014ca8300a22a7c31986c50b9a165428884a5097a1c045478d25006608d401482df00d6008401c814b14e60164029826d005d014e0238bbf098a30aa014c511151e014454f81670b9a1c043858053097a18cc362803307be116407c802880b713cc54f860880b3307c60d804704d900be5aa8b17005e30a2028c5110b9a014433240538b9a144406c84b480a314442e68549150615441818051082601841b781bd151e036c07c40518b9a14442a48a83019a1544181836f0b2a1294002805105be12f425a8a8f0abe01a429b85a3026e088412f827f0cf6138406f84f50c62069412340519506106404f814a809f1f3c0d28984808f0f5c0c2403d81ae152201cc051097900a61428004801706f401c828b0016159c2dc803d083a107c1db803b0792097c014403d80720a2c00585b901762adc0d68aaf05c217fc563400b807a002c3ff8128801700f400580c30251002e01c828b007a05e4014800b0a36032c094403d80720a2c128841d083e0edc01d89e3007a00a65328028807b107420f87ff04be1ae403d839b079216fc1db81eb121600a4196849506a500e62d2814b022e00e412c8a83083d00e63ff8606805305e4012c029006a06ba00cc871117204841f084650ab20f52000c0e703be000445e85f30e421c0c2ec874f0e82066418940018032077c07389a100b211cc423854500ba072c0e9864b000228cc2df85bd0146276c0468583151e0eec47f80251406147412283ec804b021c5024011834a0012001c0390022000c2bd8025094a063c222850308ae137c164837b0ab61a9c27b833f010a153a01cc03500be29dc01d8011800600e4008827509be06f2008c003094a063c01c82cb02ae155c26f83fd0a4a1a9c34684af00221ac427380a113ca16bc0d386a50c6a0e4c2ac805f0632009401a8a77008e00f426f805f0632009415983790c3e11a41588c890a3a117412180d50576016c39f404780e624aa01ec15709be0ff429286a70d62139c35286350aaa0c64271805f010621e201cc05f114600f426f8038807b000c252818e8073140c00880a1004a05a401a840704c60b241bd83290a4a256402986a70d5a0f3434684f7086208f439d833d067e0c041b080d30072022430b82dc80230284001805f063200d42ca88f1007a25bc48d89630a060a942c0837b0022326c4bf86a709ee11b419e403d80be0c64012803d11ca1ca448c89610a1e160426f81570166011c64d8557072627944b886a712e616bc346863f08a602c419284af049624dc0e1835f043100f6252807704e9000e001803d009e1e1c03380e1121d019e001803d1115013e0f88024807b00940f8800300be013c01e8079114a176c353866f00be02842b9806705320cbc2538a1d1145019e02f8878807b02842b9850300da019c4b486a7007a0cba036c8ad0a060284166887d05320ff424540678afe1d1c1f7863a809f000c2bd855b0d4e028402986a518ba00d40ec805f00ce009418c804f00f21ac4273863509c6174c69e82b308ba090c28e82bb00b601341368a9d010624a2027c05f009d019e54e88f880a7017c14c857b0ab61a9462e805304ea2a744aa40538532013e54e895080070c64027806700da014c1e8800280a7140c4ac82cd09b202840db803d853221ea001c06d009e000c16688b28007028443886410af622cc28183fd000618e44d186a70d4a1a34337863500fe0ecc01e8559072e0e54644805301c606ac054406d8d820092033c0250d82222402780a10a060b34008857b0632138c1fe86390d4e1a94346866f18ba18d403f83b30ab2019c1e8892080cf019c2338ca280cf171c135822d085e038a027c05f004a00d4252804f11ca246401d896f07fa18e43528c5d19461bcc22e8973033601b44bb404f804a1b0401a80a1009e019a041c63f05321f7462a81a703020ac2033c02500be29dc03389b1124e13644df86a70e3a18fc22e8463135e114c34b894f02922a9a033c05f063200941fe86390d4a3174033892d09b201cc212892a80e718e435884e7122a0acc2e98d3d0a3a117412182bb00b5019e1fe86390d4a3174012805f0632268c65186f30a3a117415d80730532254c22980b1064a019c04a81cd013a023a039c31907fa268c28e82bb0c721a9462e8ca308d21174357846b04de) (ReplayFast.packedGroup 5 0x9e542800e802f006415340018002005a00ec00f0002105400bc037002d0066541800e802f003c541800f004e2a1400e8017000a013c1fb8018804f0a9c5fb82a700162c0c01a8bfe802f005c25f81ed054e032200bc2a7018e005c002401d93f6003a00bc01d0075002e133800f0086002c15380370ffe030c4ef806f00e20f04389858b002e02dc05a815f04ca15bc08e8a0b02da272400e87548047003c2de8023001e16fc2de80270aa216842b08183190e0c32013c00f0b7a16a40008037002a0c2a004c009001f0044007400380061cca009c02700a90006016801300020a342dd803e80772c0c4d3814301ba2db2009c013005a0a4a009c02d0095000600980010756002a000c0010027002c360839b0076164c02281190092004a025c6c10025012605681b5077d01164d0800a80830bd40de403985fa06f201ac2f1037900c617981bc80570bec0de4029880606f2013c3fb03790096229803880430e8c01c401b8b5a00e200ac0eb07ca0c0c2e1804503ed000e0ae80388003000c0004013800605e2007c0031129001e26d81bc8007000c0038a9f03be04bc009804103be093c0f481b7151e00140cf8252800f001c001c0030471001e0508a9f001e21ec42783fd002a001c2808a8f110500560078a9f00fa213a007ca9f001e0a640c9400f8af602840f48a23153e2a3c0088408800f07a45554003800600ec00340038006003c008801507e9003e02f80810d4e1a543468015000e004c12880410036003c0108a3509f1008627e848d0e2e070c132824d004d003e02f8251000e005404086a70d1a003c38b81c304ca1a5427e848d049a004c02082bf0036008428d8209013200ac07d8065012616541c2802906220d141b181ef015609240128aa3009211c418a4029820a0584050803903160d9434c81ba804b010438283070d3e106a007c013000e017c00d801501021a9462e84f904a21fac012800f190e116c04d8459055205a416f8331070a00c4014835d06b6172a018cb5d166204942f3402996ae04940454025813611640e381728043001c04086a70d1a005428d83a903861c5c37b81a50e5d006e02f80810d4a317400a819d0d061a4c28e8052800f001c2528024800f00a400d8059000e15cc01889a5004100c601a802900360164003857301420cbc27e82aa805300a401880a5007100c6252801b09d2000c04086a9000e15cc2fe401b8036012c02c8007006a05bc3c4401b8006016c02084a5002a006c01880f10071016e005800280b31a9c04080028097001c0018035010223940b786a680530104009400780b202043538251002a004c01485af025e))) (q (ReplayFast.packedGroup 4 0x4c00f804d0012006c2bb8019111e0074449886510ea015400184fd001a27c400787e48003000400a401f8002028200ec0010229006e0008888802700041f480570076010a007c01b00a1003642888930e9621d2000c001006a008c016803f0ac20f0a001c03102b60044006851d0072011400e888901420a9c0168587001e13ec2df85130a2a004c44580490016000c0a540138aea119401982831a1d000e017801300562c3c00186ff026204fc002400f808a007405082a707d200dc01685490a8e0ddc007832700ea049c4458021009208c434283df007a012a006c045003a028428e83e9045200b401c858700221e9c49f801f131e26e43a5888b11d2012428a800d0a8e17041bb81af00ea009201cc01110c900c600c80410a3e00c41be803880830a9c01684bf0a12169c0234039806200644324007800e3052018c0110a3e224c134803104d2142401684bf0a3a00e2018c02d0a2a00c201cc5a70a92151c0768605008d00c625f85a7054e011a015c039005600c40208b1880572c4c0158c22807330445878039182901460128052802b2224017805112e9003e00a800e80a72ac4007404f9502003a025c999001d0126035800e808b07cc00740439956003a01fc5a1001d00ee2c5800e806f16240074035882a003a016c5cd001d) (q (ReplayFast.packedGroup 1 0x222c00480190006058a000c011000a005c005800d024e0024007804f0002223c0038890801f006c014800d00121f94448801d0212160c01889ce801b) (ReplayFast.packedGroup 0 0x22000400280270036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20851 : (runProg 6 (evenMask 217) (s20851,get4 s20851 0) p20851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h31 h48 h63 h64 h76 h84 h90 h93 h94 h96 h98 h99 h112 h116 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20851 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4926,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u93 93),(R Z6068 u31 31),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2256,(R (R Z7740 u28 28) u31 31),Z2256,Z2256⟩,Z3388⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1389,Z6492,Z1389,Z1389⟩,(R u48 (R u16 Z2461 16) 48),Z3756⟩,⟨⟨(R u65 Z431 65),Z5271,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1839,(R Z6832 u99 99),Z1839,Z1839⟩,(R u62 Z2781 62),Z4114⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5615 u96 96),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u120 Z2059 120),(R Z7253 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3022 57),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4975 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,Z6188,Z1129,Z1129⟩,⟨Z2310,(R Z7787 u31 31),Z2310,Z2310⟩,Z3505⟩,⟨⟨Z296,(R (R Z5134 u20 20) u84 84),Z296,Z296⟩,⟨(R u62 Z1516 62),(R (R Z6576 u31 31) u99 99),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u121 Z2550 121),Z3835⟩,⟨⟨Z503,(R Z5438 u96 96),Z503,Z503⟩,⟨Z1903,(R (R Z6861 u98 98) u116 116),Z1903,Z1903⟩,Z2837,Z4248⟩,⟨⟨(R u48 (R u16 Z774 16) 48),Z5672,(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨(R u121 Z2119 121),(R Z7503 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3118 u116 116) u122 122),(R (R Z4827 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5004,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1175 71),(R Z6260 u31 31),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2358 62),(R (R Z7825 u99 99) u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3596⟩,⟨⟨(R u71 Z327 71),(R (R Z5178 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1704 65),Z6656,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2619,Z3879⟩,⟨⟨(R u16 Z553 16),(R (R Z5516 u93 93) u96 96),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1952,(R Z6950 u31 31),Z1952,Z1952⟩,(R u120 Z2914 120),Z4548⟩,⟨⟨(R u65 Z856 65),Z5784,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2175,(R (R Z7605 u98 98) u99 99),Z2175,Z2175⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4859 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z5071 u20 20) u84 84),Z163,Z163⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z6416 u31 31),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u48 Z2403 48),Z3668⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z5233 u93 93),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1819,(R Z6754 u28 28),Z1819,Z1819⟩,(R (R Z2692 u20 20) u56 56),(R (R Z3994 u76 76) u93 93)⟩,⟨⟨Z647,(R Z5587 u96 96),Z647,Z647⟩,⟨(R u7 Z1992 7),Z7042,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2956 121),(R Z4745 u76 76)⟩,⟨⟨Z943,Z5988,Z943,Z943⟩,⟨Z2238,(R (R Z7688 u28 28) u31 31),Z2238,Z2238⟩,Z3337,(R (R Z4906 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4935,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,Z6100,Z1079,Z1079⟩,⟨(R u48 Z2260 48),(R (R Z7750 u28 28) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3424⟩,⟨⟨Z268,(R (R (R Z5117 u20 20) u84 84) u96 96),Z268,Z268⟩,⟨Z1393,Z6512,Z1393,Z1393⟩,Z2507,Z3762⟩,⟨⟨Z453,Z5298,Z453,Z453⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),(R Z6844 u28 28),(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z5627 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u120 Z2072 120),(R Z7262 u31 31),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3046 121),(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4981 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R Z6204 u98 98),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2323,(R (R Z7794 u31 31) u116 116),Z2323,Z2323⟩,Z3522⟩,⟨⟨(R u7 Z310 7),(R (R Z5143 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z6596 u31 31) u116 116),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,Z2576,Z3860⟩,⟨⟨Z519,Z5455,Z519,Z519⟩,⟨Z1920,(R Z6865 u99 99),Z1920,Z1920⟩,(R u63 Z2843 63),(R Z4428 u96 96)⟩,⟨⟨Z811,Z5693,Z811,Z811⟩,⟨(R u121 Z2126 121),(R (R Z7522 u28 28) u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3123 u116 116) u122 122),(R (R Z4834 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5043,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1212 120),Z6276,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2365 62),(R (R Z7830 u99 99) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3620⟩,⟨⟨(R u71 Z331 71),(R (R Z5185 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1724,Z6680,Z1724,Z1724⟩,Z2652,Z3883⟩,⟨⟨Z599,(R Z5524 u93 93),Z599,Z599⟩,⟨(R Z1971 u98 98),Z6978,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u120 (R Z2926 u116 116) 120),Z4630⟩,⟨⟨Z897,Z5794,Z897,Z897⟩,⟨(R (R Z2187 u98 98) u122 122),Z7627,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5091 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1341,Z6432,Z1341,Z1341⟩,(R u63 (R u48 Z2411 48) 63),Z3691⟩,⟨⟨(R u71 Z366 71),(R Z5241 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1824,Z6761,Z1824,Z1824⟩,(R Z2740 u61 61),(R Z4006 u76 76)⟩,⟨⟨Z652,(R Z5592 u96 96),Z652,Z652⟩,⟨(R u7 Z1997 7),(R Z7086 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2960 121),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z966 u84 84),Z6008,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2242,(R Z7700 u31 31),Z2242,Z2242⟩,Z3352,(R (R Z4910 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4958,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,Z6124,Z1105,Z1105⟩,⟨Z2271,(R (R Z7771 u31 31) u98 98),Z2271,Z2271⟩,Z3441⟩,⟨⟨Z288,(R (R (R Z5122 u20 20) u84 84) u96 96),Z288,Z288⟩,⟨Z1464,Z6532,Z1464,Z1464⟩,(R u57 Z2518 57),Z3795⟩,⟨⟨(R u90 Z476 90),(R (R Z5418 u93 93) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1871,(R (R Z6849 u31 31) u99 99),Z1871,Z1871⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5645 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2086 57),(R (R Z7270 u98 98) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3059 121),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4986 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z6224,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2344,(R (R Z7799 u98 98) u99 99),Z2344,Z2344⟩,Z3547⟩,⟨⟨(R u71 Z318 71),(R (R Z5151 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z6621 u98 98) u116 116),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,Z2585,Z3864⟩,⟨⟨(R Z540 u76 76),Z5494,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1924,(R Z6876 u116 116),Z1924,Z1924⟩,(R u120 Z2855 120),(R Z4462 u96 96)⟩,⟨⟨(R u65 Z840 65),Z5712,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2145,(R Z7535 u31 31),Z2145,Z2145⟩,(R u62 Z3193 62),(R Z4840 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6352,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u126 Z2382 126),(R Z7851 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3642⟩,⟨⟨(R u7 Z335 7),Z5216,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1735,Z6715,Z1735,Z1735⟩,(R (R Z2662 u99 99) u116 116),(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z615,(R Z5533 u93 93),Z615,Z615⟩,⟨(R Z1975 u98 98),(R Z6997 u28 28),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u120 (R Z2930 u116 116) 120),Z4716⟩,⟨⟨Z909,Z5886,Z909,Z909⟩,⟨Z2198,(R Z7634 u31 31),Z2198,Z2198⟩,Z3318,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5097 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1369,Z6452,Z1369,Z1369⟩,Z2440,Z3710⟩,⟨⟨(R u1 Z389 1),Z5248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1828,(R Z6804 u116 116),Z1828,Z1828⟩,Z2764,(R Z4026 u76 76)⟩,⟨⟨(R u16 Z663 16),(R Z5599 u96 96),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u71 Z2018 71),(R Z7140 u31 31),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u121 Z2964 121) u122 122),(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨Z1032,(R Z6024 u116 116),Z1032,Z1032⟩,⟨Z2246,(R (R Z7716 u99 99) u116 116),Z2246,Z2246⟩,Z3372,(R (R Z4915 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4968 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1124 u94 94),Z6168,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R Z7778 u31 31) u99 99),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3498⟩,⟨⟨Z292,(R (R Z5128 u20 20) u84 84),Z292,Z292⟩,⟨(R u62 Z1504 62),(R Z6560 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u121 Z2542 121),Z3823⟩,⟨⟨(R u90 Z486 90),(R Z5432 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1895,(R (R Z6854 u31 31) u116 116),Z1895,Z1895⟩,(R u126 Z2816 126),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R Z754 u80 80),Z5664,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u57 Z2095 57),(R Z7288 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3093 u28 28) u64 64),(R (R (R Z4813 u76 76) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4994,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),Z6244,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2348,(R (R Z7810 u98 98) u116 116),Z2348,Z2348⟩,Z3575⟩,⟨⟨(R u71 Z322 71),(R (R Z5160 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1672 1),(R Z6644 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2610 u98 98) u116 116) u122 122),Z3874⟩,⟨⟨(R u16 Z547 16),(R (R Z5511 u93 93) u96 96),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1934,(R Z6883 u116 116),Z1934,Z1934⟩,(R u120 Z2907 120),Z4506⟩,⟨⟨(R u65 Z849 65),Z5748,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2162,(R (R Z7598 u31 31) u99 99),Z2162,Z2162⟩,(R u126 Z3198 126),(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5065 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1277 121),Z6392,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2394 126),Z3649⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z5224 u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1788,Z6743,Z1788,Z1788⟩,Z2668,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z626,(R Z5561 u93 93),Z626,Z626⟩,⟨(R u7 Z1984 7),(R (R Z7009 u98 98) u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2947 57),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨Z932,Z5968,Z932,Z932⟩,⟨Z2221,(R (R Z7652 u31 31) u98 98),Z2221,Z2221⟩,Z3325,(R Z4894 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1378,(R Z6468 u99 99),Z1378,Z1378⟩,(R (R Z2452 u112 112) u127 127),Z3722⟩,⟨⟨(R u65 Z418 65),Z5259,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1833,(R Z6816 u116 116),Z1833,Z1833⟩,Z2770,(R Z4042 u76 76)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5606 u96 96),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u48 Z2035 48),(R (R Z7156 u99 99) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3018,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨Z1053,Z6040,Z1053,Z1053⟩,⟨Z2252,(R (R Z7736 u28 28) u31 31),Z2252,Z2252⟩,Z3382,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4929,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u93 93),(R Z6076 u99 99),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2257,(R (R (R Z7741 u28 28) u98 98) u99 99),Z2257,Z2257⟩,Z3390⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1390,(R Z6496 u28 28),Z1390,Z1390⟩,(R u48 (R u16 Z2463 16) 48),Z3758⟩,⟨⟨Z436,Z5273,Z436,Z436⟩,⟨Z1862,(R (R Z6839 u28 28) u31 31),Z1862,Z1862⟩,(R u62 Z2789 62),Z4116⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5617 u96 96),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u120 Z2062 120),(R (R Z7257 u31 31) u98 98),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4977 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1132 7),Z6192,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2316 u61 61),(R (R Z7789 u31 31) u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3506⟩,⟨⟨Z298,(R (R Z5138 u20 20) u84 84),Z298,Z298⟩,⟨(R u62 Z1520 62),(R Z6580 u31 31),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2551 121),Z3854⟩,⟨⟨Z514,Z5445,Z514,Z514⟩,⟨Z1905,(R Z6862 u98 98),Z1905,Z1905⟩,(R u63 Z2839 63),(R Z4408 u93 93)⟩,⟨⟨(R u48 (R u16 Z776 16) 48),Z5678,(R u48 (R u16 Z776 16) 48),(R u48 (R u16 Z776 16) 48)⟩,⟨(R u121 Z2121 121),Z7508,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3119 u116 116) u122 122),(R (R Z4828 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5006,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,(R Z6264 u98 98),Z1182,Z1182⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7827 u99 99),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3613⟩,⟨⟨(R u71 Z328 71),(R (R Z5179 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1706 u98 98) u99 99),Z6664,(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,Z2620,Z3880⟩,⟨⟨(R u16 Z557 16),(R (R Z5517 u93 93) u96 96),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1954,Z6955,Z1954,Z1954⟩,(R u120 Z2920 120),Z4590⟩,⟨⟨Z864,Z5790,Z864,Z864⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z7610 u98 98) u116 116),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,(R u63 Z3228 63),(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z6420 u98 98),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u63 (R u48 Z2404 48) 63),Z3672⟩,⟨⟨(R u71 Z361 71),(R Z5235 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1820,(R Z6756 u98 98),Z1820,Z1820⟩,Z2719,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R Z649 u93 93),(R Z5588 u96 96),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u7 Z1993 7),(R Z7044 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2957 121),(R Z4746 u76 76)⟩,⟨⟨Z958,(R Z5992 u28 28),Z958,Z958⟩,⟨(R Z2239 u99 99),(R Z7693 u28 28),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3339,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4952 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,Z6104,Z1082,Z1082⟩,⟨(R u48 Z2261 48),(R (R Z7751 u28 28) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3425⟩,⟨⟨Z269,(R (R (R Z5118 u20 20) u84 84) u96 96),Z269,Z269⟩,⟨(R u90 Z1424 90),Z6516,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u57 Z2509 57),Z3763⟩,⟨⟨(R Z461 u26 26),Z5299,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u116 116),(R (R Z6846 u28 28) u116 116),(R (R (R Z1868 u98 98) u99 99) u116 116),(R (R (R Z1868 u98 98) u99 99) u116 116)⟩,(R u126 Z2803 126),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5628 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u120 Z2075 120),(R (R Z7263 u31 31) u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 Z3047 121),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4982 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1145 7),(R Z6208 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2328,(R (R Z7796 u31 31) u116 116),Z2328,Z2328⟩,Z3524⟩,⟨⟨(R u7 Z314 7),(R (R Z5146 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z6600 u31 31),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2581,Z3861⟩,⟨⟨Z531,Z5456,Z531,Z531⟩,⟨Z1921,(R Z6866 u99 99),Z1921,Z1921⟩,(R Z2848 u56 56),(R Z4434 u96 96)⟩,⟨⟨(R u1 Z814 1),Z5698,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2128 121),(R (R Z7531 u31 31) u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4836 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5047,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1224 120),Z6284,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2367 62),(R Z7831 u99 99),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3632⟩,⟨⟨(R u71 Z332 71),(R (R Z5188 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1726,(R Z6684 u116 116),Z1726,Z1726⟩,Z2657,Z3885⟩,⟨⟨Z605,(R Z5527 u93 93),Z605,Z605⟩,⟨(R Z1972 u98 98),(R Z6983 u31 31),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u120 (R Z2927 u116 116) 120),Z4632⟩,⟨⟨(R u90 Z899 90),Z5812,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z7628 u116 116),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z4868 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5092 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6440,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u63 Z2413 63),Z3696⟩,⟨⟨(R u71 Z367 71),(R Z5242 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1825,(R Z6762 u116 116),Z1825,Z1825⟩,(R Z2744 u61 61),(R Z4010 u76 76)⟩,⟨⟨(R u16 Z653 16),(R Z5593 u96 96),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u71 Z2007 71),(R Z7119 u31 31),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2961 121),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z967 u84 84),Z6012,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u48 Z2243 48),(R Z7701 u31 31),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3353,(R (R Z4911 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4961,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R Z6132 u28 28),Z1108,Z1108⟩,⟨Z2276,(R (R Z7772 u31 31) u98 98),Z2276,Z2276⟩,Z3443⟩,⟨⟨Z289,(R (R (R Z5123 u20 20) u84 84) u96 96),Z289,Z289⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z6536 u28 28) u31 31),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u121 Z2535 121),Z3800⟩,⟨⟨(R u90 Z483 90),(R Z5419 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1879,(R Z6851 u31 31),Z1879,Z1879⟩,(R u126 (R u120 Z2812 120) 126),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),Z5653,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 Z2089 57),(R Z7273 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3060 121),(R (R Z4800 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4987 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),(R Z6228 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2345,(R (R Z7800 u98 98) u99 99),Z2345,Z2345⟩,Z3550⟩,⟨⟨(R u71 Z319 71),(R (R Z5152 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1659,(R Z6632 u99 99),Z1659,Z1659⟩,Z2586,Z3866⟩,⟨⟨(R Z541 u76 76),Z5495,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1925,Z6878,Z1925,Z1925⟩,(R u120 Z2857 120),Z4478⟩,⟨⟨(R u65 Z843 65),Z5713,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2157,(R (R Z7537 u31 31) u116 116),Z2157,Z2157⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4841 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5061 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6356,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u126 Z2384 126),(R Z7852 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3644⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z5218,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1770,(R Z6724 u99 99),Z1770,Z1770⟩,(R (R Z2663 u99 99) u116 116),Z3955⟩,⟨⟨Z618,(R Z5534 u93 93),Z618,Z618⟩,⟨(R Z1976 u98 98),(R (R Z7001 u31 31) u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u57 Z2939 57),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R u90 Z910 90),(R Z5918 u31 31),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2207,Z7639,Z2207,Z2207⟩,Z3319,(R Z4878 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5098 u20 20) u84 84),Z194,Z194⟩,⟨Z1372,(R Z6456 u28 28),Z1372,Z1372⟩,(R (R Z2448 u112 112) u127 127),Z3712⟩,⟨⟨(R u1 Z392 1),Z5252,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1830,(R Z6808 u28 28),Z1830,Z1830⟩,Z2766,(R Z4030 u76 76)⟩,⟨⟨Z683,(R Z5600 u96 96),Z683,Z683⟩,⟨(R u71 Z2019 71),(R Z7141 u31 31),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨Z1038,Z6028,Z1038,Z1038⟩,⟨(R u48 Z2247 48),Z7727,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3373,(R (R Z4916 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4969 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u94 94),Z6172,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7779 u31 31) u99 99),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3500⟩,⟨⟨Z293,(R (R Z5129 u20 20) u84 84),Z293,Z293⟩,⟨(R u62 Z1509 62),(R (R Z6564 u28 28) u116 116),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u121 Z2544 121),Z3825⟩,⟨⟨(R Z488 u76 76),(R Z5433 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1897,(R (R Z6856 u98 98) u99 99),Z1897,Z1897⟩,(R u126 Z2818 126),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u48 (R u16 Z768 16) 48),Z5667,(R u48 (R u16 Z768 16) 48),(R u48 (R u16 Z768 16) 48)⟩,⟨(R u121 Z2112 121),(R Z7367 u31 31),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4814 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4996,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),Z6248,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R (R Z7813 u98 98) u116 116),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3579⟩,⟨⟨(R u71 Z324 71),(R (R Z5163 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u1 Z1677 1),(R (R Z6645 u99 99) u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R Z2611 u98 98) u122 122),Z3875⟩,⟨⟨Z548,(R (R Z5512 u93 93) u96 96),Z548,Z548⟩,⟨Z1937,(R Z6892 u31 31),Z1937,Z1937⟩,(R u120 Z2908 120),Z4518⟩,⟨⟨(R u65 Z851 65),Z5759,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2163,(R Z7600 u31 31),Z2163,Z2163⟩,(R u126 Z3201 126),(R Z4850 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5067 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 Z1316 90),Z6400,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R Z2396 u112 112),Z3651⟩,⟨⟨(R u7 Z340 7),(R Z5225 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1790,Z6744,Z1790,Z1790⟩,Z2669,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨Z629,(R Z5562 u93 93),Z629,Z629⟩,⟨(R u7 Z1986 7),(R (R Z7020 u99 99) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u57 Z2948 57) u61 61),(R Z4739 u76 76)⟩,⟨⟨(R Z938 u20 20),Z5976,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2222,(R (R Z7653 u31 31) u99 99),Z2222,Z2222⟩,Z3326,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1381,Z6472,Z1381,Z1381⟩,(R Z2453 u127 127),Z3733⟩,⟨⟨(R u65 Z422 65),Z5262,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1834,(R Z6822 u99 99),Z1834,Z1834⟩,Z2772,(R Z4044 u76 76)⟩,⟨⟨(R Z703 u94 94),(R Z5608 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u48 Z2041 48),(R Z7206 u31 31),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z1056,Z6052,Z1056,Z1056⟩,⟨(R u48 Z2253 48),(R (R Z7737 u28 28) u31 31),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3384,(R Z4923 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z6089,Z1076,Z1076⟩,⟨Z2258,(R (R Z7744 u28 28) u98 98),Z2258,Z2258⟩,Z3413⟩,⟨⟨Z247,(R (R (R Z5115 u20 20) u84 84) u96 96),Z247,Z247⟩,⟨Z1391,(R Z6500 u31 31),Z1391,Z1391⟩,(R u48 (R u16 Z2472 16) 48),Z3759⟩,⟨⟨Z440,Z5286,Z440,Z440⟩,⟨(R (R (R Z1865 u98 98) u99 99) u116 116),(R (R Z6840 u28 28) u98 98),(R (R (R Z1865 u98 98) u99 99) u116 116),(R (R (R Z1865 u98 98) u99 99) u116 116)⟩,(R u62 Z2790 62),(R (R Z4121 u20 20) u84 84)⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5620 u96 96),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u120 Z2068 120),(R Z7260 u31 31),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4771 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4979 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z6196 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2318 u61 61),(R Z7791 u31 31),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3519⟩,⟨⟨(R u7 Z304 7),(R (R Z5139 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z6584 u31 31),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2560,Z3858⟩,⟨⟨Z515,Z5449,Z515,Z515⟩,⟨Z1911,(R Z6863 u99 99),Z1911,Z1911⟩,(R u63 Z2840 63),(R Z4416 u93 93)⟩,⟨⟨(R u48 (R u16 Z777 16) 48),Z5681,(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨(R u121 Z2123 121),(R Z7513 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3120 u122 122),(R (R Z4829 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5031,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6268 u99 99),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R (R Z7828 u99 99) u116 116),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3615⟩,⟨⟨(R u71 Z329 71),(R (R Z5181 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1715,Z6672,Z1715,Z1715⟩,Z2623,Z3881⟩,⟨⟨(R u16 Z559 16),(R Z5522 u93 93),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1959,(R Z6973 u31 31),Z1959,Z1959⟩,(R u120 Z2924 120),Z4598⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5791,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2185 u122 122),(R Z7615 u99 99),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z6424 u99 99),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u63 (R u48 Z2407 48) 63),Z3675⟩,⟨⟨(R u71 Z363 71),(R Z5236 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1821,(R Z6757 u99 99),Z1821,Z1821⟩,Z2723,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨(R Z650 u93 93),(R Z5589 u96 96),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u7 Z1995 7),(R Z7051 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2958 121),(R Z4747 u76 76)⟩,⟨⟨Z961,(R Z5996 u31 31),Z961,Z961⟩,⟨(R Z2240 u99 99),(R (R Z7697 u31 31) u98 98),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3341,(R (R (R Z4908 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4953 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,Z6108,Z1088,Z1088⟩,⟨Z2262,(R (R (R Z7752 u28 28) u99 99) u116 116),Z2262,Z2262⟩,Z3427⟩,⟨⟨Z270,(R (R (R Z5119 u20 20) u84 84) u96 96),Z270,Z270⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6524,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u57 Z2512 57),Z3776⟩,⟨⟨(R u90 Z472 90),Z5301,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6847 u28 28),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u126 Z2806 126),(R (R (R Z4138 u20 20) u84 84) u96 96)⟩,⟨⟨(R u71 Z742 71),(R Z5630 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z2078 u112 112),(R (R Z7265 u98 98) u99 99),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3048 121),(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4983 u96 96),Z35,Z35⟩,⟨(R u7 Z1148 7),Z6212,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2330,(R (R Z7797 u98 98) u99 99),Z2330,Z2330⟩,Z3545⟩,⟨⟨(R u7 Z315 7),(R (R Z5148 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z6604 u98 98) u99 99),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2582,Z3862⟩,⟨⟨Z535,Z5459,Z535,Z535⟩,⟨Z1922,(R (R Z6867 u99 99) u116 116),Z1922,Z1922⟩,(R u120 Z2852 120),(R Z4451 u96 96)⟩,⟨⟨(R u1 Z817 1),Z5708,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2131,(R (R Z7532 u31 31) u99 99),Z2131,Z2131⟩,(R u126 (R u121 Z3156 121) 126),(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5058 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6288 u116 116),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u62 Z2368 62),(R (R Z7832 u99 99) u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3635⟩,⟨⟨(R u71 Z333 71),(R Z5208 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1729,(R Z6704 u116 116),Z1729,Z1729⟩,(R (R Z2660 u99 99) u116 116),Z3886⟩,⟨⟨Z606,(R Z5530 u93 93),Z606,Z606⟩,⟨(R Z1973 u98 98),Z6988,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u120 Z2928 120),Z4633⟩,⟨⟨(R u90 Z907 90),Z5828,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2189,(R Z7630 u116 116),Z2189,Z2189⟩,(R u126 (R u120 Z3301 120) 126),(R Z4870 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5093 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6444 u116 116),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u63 Z2417 63),Z3707⟩,⟨⟨(R u71 Z370 71),(R Z5243 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1826,Z6793,Z1826,Z1826⟩,Z2757,(R Z4014 u76 76)⟩,⟨⟨(R u16 Z654 16),(R Z5596 u96 96),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u71 Z2012 71),(R (R Z7128 u28 28) u31 31),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2962 121),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨(R Z968 u84 84),Z6016,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2244,(R (R Z7703 u31 31) u116 116),Z2244,Z2244⟩,Z3357,(R (R Z4912 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4966 u93 93) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z6136 u31 31),Z1114,Z1114⟩,⟨Z2282,(R (R (R Z7774 u31 31) u98 98) u116 116),Z2282,Z2282⟩,Z3445⟩,⟨⟨Z290,(R (R (R Z5125 u20 20) u84 84) u96 96),Z290,Z290⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z6544 u28 28) u99 99),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u121 Z2538 121),Z3803⟩,⟨⟨Z484,(R Z5420 u93 93),Z484,Z484⟩,⟨Z1885,(R Z6852 u31 31),Z1885,Z1885⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),Z5657,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z2091 57),(R (R Z7276 u99 99) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3071,(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4989 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),Z6232,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2346,(R (R (R Z7801 u98 98) u99 99) u116 116),Z2346,Z2346⟩,Z3572⟩,⟨⟨(R u71 Z320 71),(R (R Z5155 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1663 1),(R Z6636 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2607 u98 98) u116 116) u122 122),Z3868⟩,⟨⟨(R Z543 u76 76),(R (R Z5509 u93 93) u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1928,(R Z6879 u116 116),Z1928,Z1928⟩,(R u120 Z2858 120),Z4482⟩,⟨⟨(R u65 Z845 65),Z5715,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2159,(R Z7579 u31 31),Z2159,Z2159⟩,(R u126 Z3195 126),(R Z4844 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5063 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6360,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u126 Z2391 126),Z3645⟩,⟨⟨(R u7 Z337 7),(R (R Z5222 u93 93) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1773,Z6737,Z1773,Z1773⟩,(R (R Z2664 u99 99) u116 116),(R Z3974 u76 76)⟩,⟨⟨Z620,(R Z5542 u93 93),Z620,Z620⟩,⟨Z1977,(R Z7006 u31 31),Z1977,Z1977⟩,(R u57 Z2940 57),(R Z4734 u76 76)⟩,⟨⟨(R Z913 u84 84),Z5956,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2212,(R (R Z7643 u28 28) u31 31),Z2212,Z2212⟩,Z3320,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,(R Z6460 u31 31),Z1373,Z1373⟩,(R (R Z2450 u112 112) u127 127),Z3713⟩,⟨⟨(R u1 Z398 1),Z5253,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1831,(R Z6810 u98 98),Z1831,Z1831⟩,Z2767,(R Z4031 u76 76)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5602 u96 96),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u71 Z2023 71),(R Z7142 u31 31),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨Z1041,Z6032,Z1041,Z1041⟩,⟨(R u48 Z2248 48),(R (R (R Z7733 u28 28) u31 31) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3375,(R (R Z4917 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4970 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1127 u94 94),Z6180,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R (R Z7780 u31 31) u99 99) u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3501⟩,⟨⟨Z294,(R (R Z5132 u20 20) u84 84),Z294,Z294⟩,⟨(R u62 Z1510 62),(R Z6568 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u121 Z2547 121),Z3830⟩,⟨⟨Z493,(R Z5434 u96 96),Z493,Z493⟩,⟨Z1899,(R Z6858 u98 98),Z1899,Z1899⟩,Z2825,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u16 Z770 16),Z5668,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u121 Z2115 121),(R (R Z7370 u98 98) u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4997,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),Z6252,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2354 62),(R (R Z7817 u98 98) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3589⟩,⟨⟨(R u71 Z325 71),(R (R Z5167 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1678 1),(R (R Z6648 u99 99) u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R (R Z2612 u98 98) u116 116) u122 122),Z3876⟩,⟨⟨Z550,(R (R Z5513 u93 93) u96 96),Z550,Z550⟩,⟨Z1945,Z6920,Z1945,Z1945⟩,(R u120 Z2912 120),Z4521⟩,⟨⟨(R u65 Z853 65),Z5775,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2166,(R (R Z7603 u31 31) u116 116),Z2166,Z2166⟩,(R u126 Z3202 126),(R Z4855 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5068 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z1317 90),Z6404,(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2401,Z3656⟩,⟨⟨(R u7 Z341 7),(R Z5230 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1791,(R Z6746 u116 116),Z1791,Z1791⟩,Z2674,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨Z632,(R Z5573 u93 93),Z632,Z632⟩,⟨(R u7 Z1987 7),(R Z7029 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2954 121),(R Z4740 u76 76)⟩,⟨⟨(R Z940 u20 20),Z5980,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2236 u99 99),(R Z7655 u31 31),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3328,(R Z4899 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1384,Z6476,Z1384,Z1384⟩,(R u48 Z2455 48),Z3735⟩,⟨⟨(R u65 Z424 65),Z5264,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1837,(R Z6829 u28 28),Z1837,Z1837⟩,(R u62 Z2777 62),(R Z4072 u96 96)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5611 u96 96),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z2053 u56 56),(R Z7239 u31 31),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3020 57),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1070 u93 93),Z6056,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u48 Z2254 48),(R (R Z7738 u28 28) u31 31),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3385,(R Z4924 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4933,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z6092,Z1077,Z1077⟩,⟨(R u48 Z2259 48),(R (R (R Z7746 u28 28) u98 98) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3422⟩,⟨⟨Z267,(R (R (R Z5116 u20 20) u84 84) u96 96),Z267,Z267⟩,⟨Z1392,(R Z6508 u99 99),Z1392,Z1392⟩,(R (R u48 Z2475 48) u64 64),Z3760⟩,⟨⟨Z444,Z5287,Z444,Z444⟩,⟨(R (R Z1866 u98 98) u99 99),(R (R Z6841 u28 28) u99 99),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,(R u62 Z2792 62),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5626 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2069,(R Z7261 u31 31),Z2069,Z2069⟩,(R u63 (R u57 Z3031 57) 63),(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4980 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),(R Z6200 u31 31),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2319 u61 61),(R (R Z7792 u31 31) u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3521⟩,⟨⟨(R u7 Z309 7),(R (R Z5142 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z6592 u31 31),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,Z2572,Z3859⟩,⟨⟨Z518,Z5454,Z518,Z518⟩,⟨Z1914,(R Z6864 u99 99),Z1914,Z1914⟩,(R u63 Z2842 63),(R Z4422 u96 96)⟩,⟨⟨(R u48 (R u16 Z778 16) 48),Z5682,(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨(R u121 Z2125 121),Z7518,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3121 u116 116) u122 122),(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5034,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6272,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7829 u99 99),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3619⟩,⟨⟨(R u71 Z330 71),(R (R Z5183 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1723,Z6676,Z1723,Z1723⟩,Z2632,Z3882⟩,⟨⟨(R u16 Z564 16),(R Z5523 u93 93),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1965,Z6976,Z1965,Z1965⟩,(R u120 (R Z2925 u116 116) 120),Z4602⟩,⟨⟨(R u90 Z895 90),Z5792,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z7616 u99 99) u116 116),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4864 u76 76)⟩⟩,⟨⟨⟨Z180,(R (R Z5090 u20 20) u84 84),Z180,Z180⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6428,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u63 (R u48 Z2409 48) 63),Z3689⟩,⟨⟨(R u71 Z364 71),(R Z5237 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1822,Z6759,Z1822,Z1822⟩,Z2735,(R Z4002 u76 76)⟩,⟨⟨(R Z651 u93 93),(R Z5590 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u7 Z1996 7),(R Z7059 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2959 121),(R Z4749 u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z6004 u99 99),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2241 u99 99),(R (R Z7698 u31 31) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3351,(R (R Z4909 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4957,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,Z6120,Z1103,Z1103⟩,⟨Z2270,(R (R (R Z7769 u31 31) u98 98) u99 99),Z2270,Z2270⟩,Z3428⟩,⟨⟨Z287,(R (R (R Z5121 u20 20) u84 84) u96 96),Z287,Z287⟩,⟨Z1455,(R Z6528 u116 116),Z1455,Z1455⟩,(R u57 Z2515 57),Z3778⟩,⟨⟨Z473,Z5308,Z473,Z473⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z6848 u31 31) u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R u126 Z2807 126),(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5639 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2083,(R Z7267 u98 98),Z2083,Z2083⟩,(R u121 Z3058 121),(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4985 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z6216,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2342,(R (R Z7798 u98 98) u99 99),Z2342,Z2342⟩,Z3546⟩,⟨⟨(R u7 Z317 7),(R (R Z5149 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6616 u98 98),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2584,Z3863⟩,⟨⟨Z538,Z5468,Z538,Z538⟩,⟨Z1923,(R Z6868 u99 99),Z1923,Z1923⟩,(R u120 Z2854 120),(R Z4456 u96 96)⟩,⟨⟨(R u1 Z823 1),Z5709,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2136,(R Z7534 u31 31),Z2136,Z2136⟩,(R u62 Z3192 62),(R Z4839 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5059 u20 20) u84 84) u93 93),Z88,Z88⟩,⟨(R u57 Z1248 57),Z6292,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),(R Z7844 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3641⟩,⟨⟨Z334,(R Z5209 u96 96),Z334,Z334⟩,⟨Z1734,Z6708,Z1734,Z1734⟩,(R Z2661 u116 116),(R Z3895 u76 76)⟩,⟨⟨Z609,(R Z5532 u93 93),Z609,Z609⟩,⟨Z1974,(R (R Z6992 u28 28) u31 31),Z1974,Z1974⟩,(R u120 (R Z2929 u116 116) 120),Z4644⟩,⟨⟨(R u90 Z908 90),Z5853,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2196,Z7631,Z2196,Z2196⟩,Z3317,(R Z4871 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5096 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1365 u28 28),Z6448,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2438,Z3708⟩,⟨⟨Z387,(R Z5245 u96 96),Z387,Z387⟩,⟨Z1827,Z6802,Z1827,Z1827⟩,Z2761,(R Z4018 u76 76)⟩,⟨⟨(R u16 Z656 16),(R Z5598 u96 96),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u71 Z2013 71),(R (R Z7137 u31 31) u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2963 121),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96)⟩,⟨⟨Z1023,Z6020,Z1023,Z1023⟩,⟨Z2245,(R (R Z7710 u98 98) u116 116),Z2245,Z2245⟩,Z3359,(R (R Z4913 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4967 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1123 u94 94),Z6152,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2289 u112 112),(R (R Z7777 u31 31) u99 99),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3489⟩,⟨⟨Z291,(R (R Z5127 u20 20) u84 84),Z291,Z291⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z6552 u28 28),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u121 Z2541 121),Z3805⟩,⟨⟨(R u90 Z485 90),(R Z5431 u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1893,(R Z6853 u31 31),Z1893,Z1893⟩,(R u126 Z2815 126),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),Z5663,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z2093 57),Z7287,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3092 u64 64),(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4992,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),Z6240,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2347,(R (R Z7802 u98 98) u99 99),Z2347,Z2347⟩,Z3574⟩,⟨⟨(R u71 Z321 71),(R (R Z5157 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1666 1),(R Z6640 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2608 u116 116) u122 122),Z3873⟩,⟨⟨(R Z544 u76 76),(R (R Z5510 u93 93) u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1933,(R Z6881 u116 116),Z1933,Z1933⟩,(R Z2877 u127 127),Z4494⟩,⟨⟨(R u65 Z847 65),Z5739,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2161,(R (R Z7588 u28 28) u31 31),Z2161,Z2161⟩,(R u126 Z3197 126),(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5064 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1276 121),(R Z6368 u31 31),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2393 126),Z3647⟩,⟨⟨(R u7 Z338 7),(R Z5223 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1787,(R Z6741 u99 99),Z1787,Z1787⟩,(R Z2665 u99 99),(R (R (R Z3977 u20 20) u76 76) u84 84)⟩,⟨⟨Z621,(R Z5551 u93 93),Z621,Z621⟩,⟨(R u7 Z1981 7),(R (R Z7007 u31 31) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2945 57),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨Z917,Z5964,Z917,Z917⟩,⟨Z2216,(R Z7648 u28 28),Z2216,Z2216⟩,Z3322,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1375,(R Z6464 u98 98),Z1375,Z1375⟩,(R (R Z2451 u112 112) u127 127),Z3715⟩,⟨⟨(R u65 Z415 65),Z5258,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1832,(R Z6811 u99 99),Z1832,Z1832⟩,Z2769,(R Z4036 u76 76)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5603 u96 96),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z2030,(R (R Z7143 u31 31) u116 116),Z2030,Z2030⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4759 u20 20) u76 76) u84 84)⟩,⟨⟨Z1046,Z6036,Z1046,Z1046⟩,⟨(R u48 Z2249 48),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3380,(R (R Z4919 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4971 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1128 u94 94),Z6184,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7781 u31 31) u99 99),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3503⟩,⟨⟨Z295,(R (R Z5133 u20 20) u84 84),Z295,Z295⟩,⟨(R u62 Z1515 62),(R (R Z6572 u31 31) u98 98),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u121 Z2548 121),Z3833⟩,⟨⟨Z500,(R Z5435 u96 96),Z500,Z500⟩,⟨Z1902,(R Z6859 u98 98),Z1902,Z1902⟩,(R u63 Z2836 63),Z4206⟩,⟨⟨(R u48 (R u16 Z771 16) 48),Z5670,(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨(R u121 Z2117 121),(R Z7492 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3116,(R (R Z4826 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5002,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),(R Z6256 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2356 62),(R (R Z7821 u99 99) u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3591⟩,⟨⟨(R u71 Z326 71),(R (R Z5168 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1703 65),(R Z6652 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2613,Z3878⟩,⟨⟨(R u16 Z551 16),(R (R Z5515 u93 93) u96 96),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1950,(R Z6923 u31 31),Z1950,Z1950⟩,(R u120 Z2913 120),Z4523⟩,⟨⟨(R u65 Z854 65),Z5781,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2169,(R Z7604 u31 31),Z2169,Z2169⟩,(R u126 Z3207 126),(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5069 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 Z1328 90),Z6408,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u48 Z2402 48),Z3663⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z5231 u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1818,Z6753,Z1818,Z1818⟩,Z2680,(R Z3990 u76 76)⟩,⟨⟨(R Z646 u93 93),(R Z5577 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u7 Z1990 7),(R Z7032 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2955 121),(R Z4742 u76 76)⟩,⟨⟨(R Z941 u20 20),Z5984,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2237 u99 99),Z7682,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3333,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1388,Z6484,Z1388,Z1388⟩,(R u48 (R u16 Z2458 16) 48),Z3739⟩,⟨⟨(R u65 Z430 65),Z5266,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1838,(R Z6831 u98 98),Z1838,Z1838⟩,(R u62 Z2780 62),Z4074⟩,⟨⟨Z705,(R Z5612 u96 96),Z705,Z705⟩,⟨Z2057,(R (R Z7248 u28 28) u31 31),Z2057,Z2057⟩,(R u57 Z3021 57),(R (R (R Z4764 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1073 u93 93),Z6060,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u48 Z2255 48),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3386,Z4925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20851 ok20851)
