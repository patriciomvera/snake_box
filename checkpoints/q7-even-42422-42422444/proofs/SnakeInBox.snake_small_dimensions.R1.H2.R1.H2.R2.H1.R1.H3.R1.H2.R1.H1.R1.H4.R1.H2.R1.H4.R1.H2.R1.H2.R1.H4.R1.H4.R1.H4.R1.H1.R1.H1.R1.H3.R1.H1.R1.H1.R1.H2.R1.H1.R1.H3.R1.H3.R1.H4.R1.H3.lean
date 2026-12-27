import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s35341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863182198259719) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 8855301945472603127860) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 134703730999304) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 828753600296828940) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 1026943869403299936) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 8265096208204882935862) (lf 26941055082509) (lf 26941055082509)) (node (lf 119860459299010) (lf 134702523662358) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175194349) (lf 101166210678822) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626131) (lf 8264979100320919928860) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 8265060184905422045248) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1103500667102363686) (lf 14698569923) (lf 14698569923)) (lf 17249018081)) (node (node (lf 121506572181645) (lf 7527136367765052981292) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711688377) (lf 8486529211176512684116) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 1103503967650562116) (lf 14832738461) (lf 14832738461)) (lf 3227975))) (node (node (node (lf 1204359) (lf 102263641948218) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 9150539922645040398388) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042021381) (lf 1130494775330652172) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 7453340366678639755276) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 1117018060974129252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 9150593966940080570422) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1130494776672829472) (lf 13758931085) (lf 13758931085)) (node (lf 2023651) (lf 7453340383171314171946) (lf 2023651) (lf 2023651))) (node (node (lf 3691241495) (lf 8265096193911231774748) (lf 3691241495) (lf 3691241495)) (node (lf 1482805) (lf 8412724209487914467392) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 1130525563669954602) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913)) (node (node (lf 12819095703) (lf 8486457131592242069548) (lf 12819095703) (lf 12819095703)) (node (lf 4362592315) (lf 1026940568922259546) (lf 4362592315) (lf 4362592315)) (node (lf 123160269373598) (lf 1103512764146368586) (lf 123160269373598) (lf 123160269373598)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 105562176831552) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1035926877456089140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369543813) (lf 1103512759985618956) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 972878684648833046) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731785) (lf 7084324429206577840156) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 8486367067296275890234) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 137999447556128) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 118759604682840) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757994446996) (lf 8486529180390187106332) (lf 118757994446996) (lf 118757994446996)) (node (lf 34088551858198) (lf 8412670172889455689804) (lf 34088551858198) (lf 34088551858198)) (node (lf 66526963769429) (lf 1130525564072607792) (lf 66526963769429) (lf 66526963769429)) (lf 3227927)) (node (node (lf 123705863954589) (lf 8855464070661142249516) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309471) (lf 1080987063388291168) (lf 105015911309471) (lf 105015911309471)) (node (lf 17248821409) (lf 999881586956746760) (lf 17248821409) (lf 17248821409)) (lf 85769020735499))) (node (node (node (lf 1188959098322862084) (lf 1026937272333533268) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831894059) (lf 7822284278442500816950) (lf 58827831894059) (lf 58827831894059)) (node (lf 14497136836) (lf 1103490770289606676) (lf 14497136836) (lf 14497136836)) (node (lf 7449960495) (lf 828753601907441700) (lf 7449960495) (lf 7449960495))) (node (node (lf 1237139) (lf 810733701947621404) (lf 1237139) (lf 1237139)) (node (lf 106114751783085) (lf 8486511182484352008250) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101173905) (lf 134701181108260) (lf 15101173905) (lf 15101173905)) (lf 2105595)) (node (node (lf 119859250954386) (lf 810742498040643628) (lf 119859250954386) (lf 119859250954386)) (node (lf 12416639157) (lf 9150611993433217990732) (lf 12416639157) (lf 12416639157)) (node (lf 6107578442) (lf 16845832296) (lf 6107578442) (lf 6107578442)) (lf 3326247)) (node (node (lf 2886000675) (lf 7527109350565335220276) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744817) (lf 134700240912392) (lf 141300197744817) (lf 141300197744817)) (node (lf 55531981545509) (lf 6124985642184786214924) (lf 55531981545509) (lf 55531981545509)) (lf 864790093561856052)))) (node (node (node (node (lf 548869) (lf 1008906381149601846) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 8265060178308352278580) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 138003608223752) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 7010528436916257636364) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918820095555379332) (lf 123154362876000) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26391299260428) (lf 8855392018564662329398) (lf 26391299260428) (lf 26391299260428)) (node (lf 5167988804) (lf 1103489670912180246) (lf 5167988804) (lf 5167988804)) (node (lf 17248952497) (lf 7969885243834116915238) (lf 17248952497) (lf 17248952497))) (node (node (lf 12147990677) (lf 9150422815860589019164) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 8265096213702441074752) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 137999850209318) (lf 46734814781461) (lf 46734814781461)) (lf 17248821441)) (node (node (lf 4228128799) (lf 8412580083304722071596) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115755) (lf 1035944469642133588) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338139) (lf 1103492972668338246) (lf 6510338139) (lf 6510338139)) (lf 3195211))) (node (node (node (lf 1597587) (lf 1116994971229945914) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 981883681927544884) (lf 1368103) (lf 1368103)) (node (lf 11953940565911115702276) (lf 134702523580428) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 66528037642341) (lf 7969903243938975268876) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695889) (lf 1117019159478976519) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 9150611981338590085174) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 134702523744288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 1071957878195994672) (lf 2056403) (lf 2056403))) (node (node (lf 819742003734659206) (lf 8855392004271011168284) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557179412) (lf 9150593972437638709312) (lf 3557179412) (lf 3557179412)) (node (lf 6376071239) (lf 1130534359763107882) (lf 6376071239) (lf 6376071239)) (lf 3178765)) (node (node (lf 35736342749213) (lf 8265123224305089069100) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 8855473103149164445786) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1103512765085892696) (lf 1843297) (lf 1843297)) (lf 810733698323546123))) (node (node (node (lf 11074183301) (lf 1116998268757737479) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 1116991671688314932) (lf 12416589989) (lf 12416589989)) (node (lf 125908377182341) (lf 1130491477332590612) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 8191210135125922136086) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 8412490002516081475612) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 9150503897146556252218) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 1130500274499485732) (lf 16040714439) (lf 16040714439)) (node (lf 991336) (lf 7969885257028256448574) (lf 991336) (lf 991336))) (node (node (lf 118759605141652) (lf 1035913683316555804) (lf 118759605141652) (lf 118759605141652)) (node (lf 101717107859607) (lf 9150539935839179931724) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1130534360165761072) (lf 15101272277) (lf 15101272277)) (lf 3211553)) (node (node (lf 12953329821) (lf 1080958476085968940) (lf 12953329821) (lf 12953329821)) (node (lf 864796144299262110) (lf 9150621013826612281444) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181475939) (lf 101166210138120) (lf 7181475939) (lf 7181475939)) (lf 837764092583575563))) (node (node (node (lf 145136608681990) (lf 1080980467862077524) (lf 145136608681990) (lf 145136608681990)) (node (lf 102816082665643) (lf 8486367065097252634678) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 134700107366420) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235982) (lf 1071957877390688292) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1220629) (lf 7084369465202851627036) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 8486529196882861523002) (lf 132504104607919) (lf 132504104607919)) (node (lf 1974417) (lf 1103475378334548006) (lf 1974417) (lf 1974417)) (lf 2105581)) (node (node (lf 2147721236) (lf 7527091331768779194412) (lf 2147721236) (lf 2147721236)) (node (lf 12953526455) (lf 9150666036628746534988) (lf 12953526455) (lf 12953526455)) (node (lf 14967070923) (lf 1103490773108179006) (lf 14967070923) (lf 14967070923)) (lf 3309867)) (node (node (lf 11476967587) (lf 8412553066105004310580) (lf 11476967587) (lf 11476967587)) (node (lf 141300197695649) (lf 134701180551176) (lf 141300197695649) (lf 141300197695649)) (node (lf 55531914428452) (lf 7010429357724455305228) (lf 55531914428452) (lf 55531914428452)) (lf 1026919680147488820)))) (node (node (node (node (lf 548875) (lf 1035927978913873974) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 8855355988668131672116) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 1103463281961631756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 8781415867995595816972) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 1117015861950873696) (lf 385041) (lf 385041)) (node (lf 130303739125901) (lf 8486484158687564480566) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980293) (lf 1103503964563554326) (lf 13758980293) (lf 13758980293)) (node (lf 679987) (lf 999890383721447462) (lf 679987) (lf 679987))) (node (node (lf 14295670933) (lf 8412580074508629049372) (lf 14295670933) (lf 14295670933)) (node (lf 12550840499) (lf 8855392024062220468288) (lf 12550840499) (lf 12550840499)) (node (lf 46734747664404) (lf 134702523826218) (lf 46734747664404) (lf 46734747664404)) (lf 3195139)) (node (node (lf 6375858207) (lf 8265060173910305767468) (lf 6375858207) (lf 6375858207)) (node (lf 3959832618) (lf 1117009263874359380) (lf 3959832618) (lf 3959832618)) (node (lf 6510338127) (lf 1130525565549002822) (lf 6510338127) (lf 6510338127)) (lf 3211625))) (node (node (node (lf 872488965) (lf 981890277923356679) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 8486511179185817124916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289283) (lf 1103489670241091596) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621361844068098148) (lf 7969714097152671875092) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1433759) (lf 131948912394251) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1080963973644107830) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 1103489671583268896) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 909831590682116158) (lf 1728691) (lf 1728691))) (node (node (lf 12416458903) (lf 981870487788011548) (lf 12416458903) (lf 12416458903)) (node (lf 1098979476296319140) (lf 9150611986836148224064) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5570617367) (lf 1130507971886301232) (lf 5570617367) (lf 5570617367)) (lf 3162383)) (node (node (lf 53328528777233) (lf 9150566939844758159404) (lf 53328528777233) (lf 53328528777233)) (node (lf 4228309039) (lf 9150666044325327929434) (lf 4228309039) (lf 4228309039)) (node (lf 6510329888) (lf 134706147213416) (lf 6510329888) (lf 6510329888)) (lf 918820090991050763))) (node (node (node (lf 1105927) (lf 1035940071326973963) (lf 1105927) (lf 1105927)) (node (lf 12349391012) (lf 8043618185729653817398) (lf 12349391012) (lf 12349391012)) (node (lf 13893165251) (lf 1103475377126588436) (lf 13893165251) (lf 13893165251)) (node (lf 62129856929895) (lf 972859989864153110) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1450129) (lf 9150359765465805717532) (lf 1450129) (lf 1450129)) (node (lf 35737416605713) (lf 954865382698156090) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174932173) (lf 1103489671851704356) (lf 16174932173) (lf 16174932173)) (node (lf 141303956054201) (lf 8781623065464292442182) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698127507) (lf 9150666010240467468316) (lf 14698127507) (lf 14698127507)) (node (lf 135801968320663) (lf 8412724216084984234060) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 134703463465030) (lf 16711950553) (lf 16711950553)) (lf 3178789)) (node (node (lf 123708011454621) (lf 7822239241346715402292) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 1080990361923174502) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 130854232637448) (lf 15504023779) (lf 15504023779)) (lf 1008900880973791243))) (node (node (node (lf 1155085) (lf 1008926172358901850) (lf 1155085) (lf 1155085)) (node (lf 95669055742114) (lf 8043699250522946633782) (lf 95669055742114) (lf 95669055742114)) (node (lf 99740291233317385788735498) (lf 1130491477466808342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 828755801064947750) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801187861) (lf 8264961085922410414108) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 1035930175990972474) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 134702523793446) (lf 6107603027) (lf 6107603027)) (lf 1941725)) (node (node (lf 10805813397) (lf 8412535047308448284716) (lf 10805813397) (lf 10805813397)) (node (lf 16711622839) (lf 981901274113589332) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 1103503967247908926) (lf 14832853205) (lf 14832853205)) (lf 3260721)) (node (node (lf 12013854883) (lf 9150422829054728552500) (lf 12013854883) (lf 12013854883)) (node (lf 1153027620231119008) (lf 138000520839176) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008066820260036) (lf 7969660049559096819724) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 98963160465419)))) (node (node (node (node (lf 1106053) (lf 864793387331960843) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 8412670159695316156468) (lf 12148056197) (lf 12148056197)) (node (lf 55531042021443) (lf 1130491476795719692) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720846502) (lf 972878683977744396) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647179) (lf 125351439925259) (lf 647179) (lf 647179)) (node (lf 1062946280693907620) (lf 8412724203990356328502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 1130534358420930582) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 999900283755282474) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283269) (lf 8412634117704157593628) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 8486484164185122619456) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 1130512369530224682) (lf 119311307415701) (lf 119311307415701)) (lf 3293443)) (node (node (lf 14966595743) (lf 8855355984270085161004) (lf 14966595743) (lf 14966595743)) (node (lf 12550824107) (lf 1008926170412744794) (lf 12550824107) (lf 12550824107)) (node (lf 778271) (lf 1103500669518282826) (lf 778271) (lf 778271)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 1026926277217255488) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 8486529193584326639668) (lf 12282355879) (lf 12282355879)) (node (lf 15369609413) (lf 1130514566540247052) (lf 15369609413) (lf 15369609413)) (node (lf 60480320979018) (lf 828753600967917590) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1187857) (lf 1117024658043895920) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 7822284280641524072506) (lf 11879702695) (lf 11879702695)) (node (lf 1695947) (lf 1130514567882424352) (lf 1695947) (lf 1695947)) (node (lf 2007253) (lf 972886383511928902) (lf 2007253) (lf 2007253))) (node (node (lf 14563942549) (lf 8486511165991677591580) (lf 14563942549) (lf 14563942549)) (node (lf 1098979476296204436) (lf 1080969471202246720) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777753) (lf 1103492971191943216) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 10625756950164884652048) (lf 8855446056262632734764) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405471) (lf 9150612004428334268512) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321377) (lf 765688905285599240) (lf 15101321377) (lf 15101321377)) (lf 1026906486007955484))) (node (node (node (lf 581639) (lf 1117004866834595916) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 837769593363054646) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630405) (lf 138001058529300) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 1071957877122252832) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 8043591149838238384156) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 981886980462428218) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843405) (lf 1130514568150859812) (lf 1843405) (lf 1843405)) (node (lf 1121531563521802424) (lf 1071975465952804952) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698373267) (lf 7822230229749414133804) (lf 14698373267) (lf 14698373267)) (node (lf 9076626847213796245654) (lf 9150593979034708475980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 134704671424600) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 1335331) (lf 8486322028001467220020) (lf 1335331) (lf 1335331)) (node (lf 4362469408) (lf 134699569741832) (lf 4362469408) (lf 4362469408)) (node (lf 15504007331) (lf 999917870841004040) (lf 15504007331) (lf 15504007331)) (lf 1116987273641295879))) (node (node (node (lf 81000833945388945089052676) (lf 1080983764853276683) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 918834386655871030) (lf 1417261) (lf 1417261)) (node (lf 120410416439491) (lf 1103475377260806166) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584202856) (lf 891813892429758502) (lf 7584202856) (lf 7584202856))) (node (node (lf 10182981059645083369476) (lf 8855256896282189807644) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16174686353) (lf 1116994970223198266) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 1103489671985922086) (lf 6107586627) (lf 6107586627)) (lf 901182)) (node (node (lf 14832345237) (lf 9150404810258172526636) (lf 14832345237) (lf 14832345237)) (node (lf 1515701) (lf 8486511196778003169364) (lf 1515701) (lf 1515701)) (node (lf 15101305037) (lf 1103512763341062206) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 1351717) (lf 8265006135112823734324) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 138001460477960) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 6272568601973985820684) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1116991672695062580))))) (node (node (node (node (node (lf 90117) (lf 954863185621057590) (lf 90117) (lf 90117)) (node (lf 10773132750418740527108) (lf 9150449850652492824628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161584323) (lf 138002265882632) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 7010510422517748121612) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 1026943867054456843) (lf 112711552835717) (lf 112711552835717)) (node (lf 26391299309604) (lf 8412670160794827784246) (lf 26391299309604) (lf 26391299309604)) (node (lf 119860593516738) (lf 138001058545686) (lf 119860593516738) (lf 119860593516738)) (node (lf 17248952559) (lf 1071957877524906022) (lf 17248952559) (lf 17248952559))) (node (node (lf 117108525670547) (lf 8412553052910864777244) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 8412634137495366893632) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1103503965637296166) (lf 14698569875) (lf 14698569875)) (lf 17249018049)) (node (node (lf 990879889489035404) (lf 7822284272944942678060) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711688377) (lf 1026937270387376212) (lf 16711688377) (lf 16711688377)) (node (lf 8265136760400524181660) (lf 1130525565414785092) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3293511))) (node (node (node (lf 1335431) (lf 102261695397899) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 8265123228703135580212) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953868503918561476612) (lf 1130496974353940492) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129454243941) (lf 8781505939988143390732) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187975) (lf 1117018059967332363) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 8486529194683838267446) (lf 3288719403) (lf 3288719403)) (node (lf 14832738445) (lf 1130496975696117792) (lf 14832738445) (lf 14832738445)) (node (lf 2023635) (lf 8191210146121038413866) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 8412670146501176623132) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 29140480991253) (lf 8486511185782886891584) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 134701583761450) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681)) (node (node (lf 14966579351) (lf 954857686116761644) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 8855464095949909688410) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 1130534361910591562) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 105560230330379) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 8855473082258443518004) (lf 11879637157) (lf 11879637157)) (node (lf 125908377247941) (lf 1130534357749841932) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 999900282413105174) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473609) (lf 7527046286976412385308) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 864793390150582330) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 1130534359092019232) (lf 14966972619) (lf 14966972619)) (node (lf 136356019617974) (lf 1071975470918910040) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 972878685320429716) (lf 1026906484061798428) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 30239925518358) (lf 8486457149184428113996) (lf 30239925518358) (lf 30239925518358)) (node (lf 1549304248956297300) (lf 134701986414640) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3277079)) (node (node (lf 12953329823) (lf 9150611975841031946284) (lf 12953329823) (lf 12953329823)) (node (lf 7084410014100092207262) (lf 1117015860944126048) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9445746397716005191840) (lf 765702099425329160) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1080949679992307723))) (node (node (node (lf 1188959098322862084) (lf 1035944471588290644) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 8043645207327418089526) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 1103492969312894996) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 8191147092427720228900) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 8855247889082935050268) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 1008908578226700346) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174915729) (lf 137999715991588) (lf 16174915729) (lf 16174915729)) (lf 2056429)) (node (node (lf 119859250970770) (lf 8855247897879028072492) (lf 119859250970770) (lf 119859250970770)) (node (lf 12416639157) (lf 8855473095452583051340) (lf 12416639157) (lf 12416639157)) (node (lf 51683154083914) (lf 134706147819630) (lf 51683154083914) (lf 51683154083914)) (lf 3162411)) (node (node (lf 3422871587) (lf 7822257255745224917044) (lf 3422871587) (lf 3422871587)) (node (lf 141300197744801) (lf 137998775795720) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731139018789) (lf 6272559594774731063308) (lf 57731139018789) (lf 57731139018789)) (lf 864790088797028363)))) (node (node (node (node (lf 286727) (lf 1008906378532012043) (lf 286727) (lf 286727)) (node (lf 15369281699) (lf 8412634130898297126964) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 16442523656) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 7305676342096147333132) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918828891648401540) (lf 123152416636939) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292645) (lf 9150539923744552026166) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167988748) (lf 1103490770423824406) (lf 5167988748) (lf 5167988748)) (node (lf 1153054011731837104) (lf 8191246172719034187814) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295474325) (lf 7822284264148849655836) (lf 14295474325) (lf 14295474325)) (node (lf 3691405347) (lf 8412670166292385923136) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 1103512761730449446) (lf 48933972254741) (lf 48933972254741)) (lf 1157561459784024256)) (node (node (lf 6375612447) (lf 864785693569187884) (lf 6375612447) (lf 6375612447)) (node (lf 34088820293674) (lf 8855473099850629562452) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510338127) (lf 1130514570432561222) (lf 6510338127) (lf 6510338127)) (lf 3342667))) (node (node (node (lf 1597603) (lf 1116994970222805003) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8855419039062914973748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758931139) (lf 138001058463756) (lf 13758931139) (lf 13758931139)) (node (lf 1621357445551800420) (lf 8191264172823892541452) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 1035927976967716918) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 138001058627616) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 7453340386469849055280) (lf 2056371) (lf 2056371))) (node (node (lf 10805764245) (lf 9150539909450900865052) (lf 10805764245) (lf 10805764245)) (node (lf 29140413874196) (lf 8486529200181396406336) (lf 29140413874196) (lf 29140413874196)) (node (lf 6376071191) (lf 134702523875376) (lf 6376071191) (lf 6376071191)) (lf 3195149)) (node (node (lf 53328528793629) (lf 8486484153190006341676) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 9150621008329054142554) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018337) (lf 134705073422430) (lf 53332690018337) (lf 53332690018337)) (lf 819740903148535836))) (node (node (node (lf 13221666949) (lf 1116998269764829248) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275492) (lf 9150666023434607001652) (lf 101166882275492) (lf 101166882275492)) (node (lf 8412670172895966150788) (lf 1103472078591655956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906480301) (lf 891795196571336726) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187981) (lf 8486276978811053899804) (lf 1187981) (lf 1187981)) (node (lf 1450033) (lf 8265096210403906191418) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 134702523777060) (lf 16040845519) (lf 16040845519)) (node (lf 991320) (lf 8191246185913173721150) (lf 991320) (lf 991320))) (node (node (lf 12550660253) (lf 9150620974244193681436) (lf 12550660253) (lf 12550660253)) (node (lf 100617327796375) (lf 8265123241897275113548) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 134702926594110) (lf 16711885013) (lf 16711885013)) (lf 3244321)) (node (node (lf 15100813469) (lf 1116987273641803820) (lf 15100813469) (lf 15100813469)) (node (lf 864796144030826654) (lf 1080989262411546724) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 792726996127137800) (lf 7181492323) (lf 7181492323)) (lf 918828891043889196))) (node (node (node (lf 106507) (lf 1080980466318344203) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 864791191127326774) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979639883) (lf 137998642249748) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436235950) (lf 7231979450987862016036) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 29139004465171) (lf 7527091322972686172188) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 1026922976736215098) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069697327248) (lf 1130496976098770982) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2105565)) (node (node (lf 2147721228) (lf 7822239236948668891180) (lf 2147721228) (lf 2147721228)) (node (lf 136902151184567) (lf 8265123246295321624660) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569931) (lf 1130512370872401982) (lf 14698569931) (lf 14698569931)) (lf 3178801)) (node (node (lf 12013838499) (lf 8486340042399976734772) (lf 12013838499) (lf 12013838499)) (node (lf 141300197630113) (lf 134701314785288) (lf 141300197630113) (lf 141300197630113)) (node (lf 57181383196708) (lf 7231790286609372577804) (lf 57181383196708) (lf 57181383196708)) (lf 1026919677798285323)))) (node (node (node (node (lf 286739) (lf 1035927976698888203) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 9150503893848021368884) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 1130484879725854732) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7453277316283856453644) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 1117015860944044043) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 981884781439172662) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738507) (lf 1130525562327777302) (lf 14832738507) (lf 14832738507)) (node (lf 6577340466) (lf 8781650069469870669862) (lf 6577340466) (lf 6577340466))) (node (node (lf 99516339626117) (lf 864776897476165660) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 9150539929242110165056) (lf 12148170915) (lf 12148170915)) (node (lf 48384216432660) (lf 138001058709546) (lf 48384216432660) (lf 48384216432660)) (lf 3219847)) (node (node (lf 1319071) (lf 8412634126500250615852) (lf 1319071) (lf 1319071)) (node (lf 105015911276715) (lf 9150666041026793046100) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338079) (lf 134703462809670) (lf 6510338079) (lf 6510338079)) (lf 3228009))) (node (node (node (lf 1409359877) (lf 981890277923356683) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1008905279691817012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311491) (lf 1103490769752735756) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076801099) (lf 828753600833699860) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695903) (lf 136348502524010) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1116992771199942710) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 1103490771094913056) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 972881985465417790) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563942551) (lf 8855419025868775440412) (lf 14563942551) (lf 14563942551)) (node (lf 1098979476296319124) (lf 1035933474525855808) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6375923735) (lf 1103489672657010736) (lf 6375923735) (lf 6375923735)) (lf 3211535)) (node (node (lf 53330676293661) (lf 8412724198492798189612) (lf 53330676293661) (lf 53330676293661)) (node (lf 96111964126363120197550110) (lf 8486529217773582450784) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510280736) (lf 666609712007053320) (lf 6510280736) (lf 6510280736)) (lf 954848888546885643))) (node (node (node (lf 73735) (lf 112157300195339) (lf 73735) (lf 73735)) (node (lf 12349472934) (lf 8264979114614571089974) (lf 12349472934) (lf 12349472934)) (node (lf 15503777987) (lf 1130496974890811412) (lf 15503777987) (lf 15503777987)) (node (lf 7584211051) (lf 8781623039076013375510) (lf 7584211051) (lf 7584211051))) (node (node (lf 1204243) (lf 6715425576528734748700) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8855392020763685584954) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843407) (lf 1103490771363348516) (lf 1843407) (lf 1843407)) (node (lf 1153058410315284696) (lf 999907975907491910) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698373277) (lf 6715425585324827770924) (lf 14698373277) (lf 14698373277)) (node (lf 7010591510958326464662) (lf 8486511192379956658252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843417) (lf 138001998348358) (lf 1843417) (lf 1843417)) (lf 3195173)) (node (node (lf 12953329809) (lf 8043600170231632674868) (lf 12953329809) (lf 12953329809)) (node (lf 4362584112) (lf 1117019159479009382) (lf 4362584112) (lf 4362584112)) (node (lf 15369789635) (lf 999903577189629960) (lf 15369789635) (lf 15369789635)) (lf 1026915279751708683))) (node (node (node (lf 42333143932933) (lf 1008926169741606923) (lf 42333143932933) (lf 42333143932933)) (node (lf 102266259734699) (lf 8265060179407863906358) (lf 102266259734699) (lf 102266259734699)) (node (lf 113813212455107) (lf 1130493676490096662) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 828759099599880230) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801122309) (lf 8412535038512355262492) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030833297) (lf 8855473085556978401338) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933443) (lf 138001058676774) (lf 5704933443) (lf 5704933443)) (lf 1153058959936815324)) (node (node (lf 10805813389) (lf 8486322023603420708908) (lf 10805813389) (lf 10805813389)) (node (lf 12953526453) (lf 8855419056655101018196) (lf 12953526453) (lf 12953526453)) (node (lf 14832853197) (lf 1130525565012131902) (lf 14832853197) (lf 14832853197)) (lf 3309873)) (node (node (lf 12013887651) (lf 7527136372163099492404) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231053472) (lf 16443179016) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008066820260004) (lf 8191020978444014092300) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1080962875676033076)))) (node (node (node (node (lf 1204357) (lf 1026922976333217803) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 8486457135990288580660) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 1103472078054785036) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 1071957875780075532) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647175) (lf 1080989263955099748) (lf 647175) (lf 647175)) (node (lf 1062946280693907596) (lf 8486511180285328752694) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871693) (lf 1103472079396962336) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 1071957877793341482) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957683957892) (lf 8486421093999130017820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 981890278997311552) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1130514568553513002) (lf 121510330671253) (lf 121510330671253)) (lf 3318163)) (node (node (lf 1302679) (lf 9150503889449974857772) (lf 1302679) (lf 1302679)) (node (lf 1126004372998078634) (lf 8855446081551400173658) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025195679) (lf 1103503968053215306) (lf 123710025195679) (lf 123710025195679)) (lf 3309935))) (node (node (node (lf 2483134469) (lf 1026926274868150283) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1026919678201331764) (lf 15503581351) (lf 15503581351)) (node (lf 13758931077) (lf 1130525561656688652) (lf 13758931077) (lf 13758931077)) (node (lf 60480320978986) (lf 7305658333195195957270) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1140957193) (lf 1117024657037197323) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 8043645209526441345082) (lf 12819243183) (lf 12819243183)) (node (lf 1695943) (lf 1103503965234642976) (lf 1695943) (lf 1695943)) (node (lf 2007221) (lf 999907981276201030) (lf 2007221) (lf 2007221))) (node (node (lf 14564139157) (lf 1008892085552283676) (lf 14564139157) (lf 14564139157)) (node (lf 1499191) (lf 1116998268758081600) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 1130514568956166192) (lf 6510288981) (lf 6510288981)) (lf 3326223)) (node (node (lf 87046201075363972919820304) (lf 9150593961442522431532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691372719) (lf 1035951066711900256) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304993) (lf 792710503452475400) (lf 15101304993) (lf 15101304993)) (lf 1026906483658555403))) (node (node (node (lf 1237127) (lf 1117004865827602443) (lf 1237127) (lf 1237127)) (node (lf 58827026571307) (lf 8855274924974350483510) (lf 58827026571307) (lf 58827026571307)) (node (lf 14564253893) (lf 1103486372243030036) (lf 14564253893) (lf 14564253893)) (node (lf 7449960551) (lf 8191246169420499304480) (lf 7449960551) (lf 7449960551))) (node (node (lf 1220755) (lf 8264952078723155656732) (lf 1220755) (lf 1220755)) (node (lf 11216124826914795126800) (lf 8855419042361449857082) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1974477) (lf 1103500666968145956) (lf 1974477) (lf 1974477)) (node (lf 1153058410180837560) (lf 1071978764487688286) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 102265185861778) (lf 8264952087519248678956) (lf 102265185861778) (lf 102265185861778)) (node (lf 9076653869361651826838) (lf 8486529206778466173004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905995) (lf 134705074077790) (lf 52232909905995) (lf 52232909905995)) (lf 3227943)) (node (node (lf 2617548835) (lf 819754095341912116) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 137998104625160) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 5534689831825006821388) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1116987274648551468))) (node (node (node (lf 81000834017446539126980612) (lf 1117012562409111559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 8855355989767643299894) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982156300482) (lf 1130496975025029142) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129789796400) (lf 909828290939273254) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10537312403) (lf 9150404801462079504412) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607889) (lf 9150666026733141884986) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698586323) (lf 1103490771497566246) (lf 14698586323) (lf 14698586323)) (lf 770110)) (node (node (lf 14832345229) (lf 7084387488397454164012) (lf 14832345229) (lf 14832345229)) (node (lf 16711622837) (lf 1008922871877861460) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 1130534361105285182) (lf 15101304989) (lf 15101304989)) (lf 3195205)) (node (node (lf 29140078338083) (lf 8412580087702768582708) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033730115) (lf 134703328296968) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7453160222693544607756) (lf 1892455) (lf 1892455)) (lf 1116991671687872523))))) (node (node (node (node (node (lf 155653) (lf 954863182198259723) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 7822338320538517733428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 134704670638088) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 8191102043237306908684) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 1035951068658057312) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299309580) (lf 8486457137089800208438) (lf 26391299309580) (lf 26391299309580)) (node (lf 1679437) (lf 1103486372377247766) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 8191210143922015158310) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136283283) (lf 837755299711893532) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 9150503900445091135552) (lf 3557187619) (lf 3557187619)) (node (lf 981901281160872082) (lf 1130525563401519142) (lf 981901281160872082) (lf 981901281160872082)) (lf 17248952545)) (node (node (lf 1302559) (lf 8043645201829859950636) (lf 1302559) (lf 1302559)) (node (lf 2039993) (lf 8855464092651374805076) (lf 2039993) (lf 2039993)) (node (lf 1826911) (lf 134703328591940) (lf 1826911) (lf 1826911)) (lf 3342663))) (node (node (node (lf 1597575) (lf 1080966172666970123) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 8412697181293080428596) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940561512599404548) (lf 1103478675124649996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500755045) (lf 8191246158425383026700) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 126450951569419) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1026920777712959542) (lf 3288719399) (lf 3288719399)) (node (lf 15906480269) (lf 1103478676466827296) (lf 15906480269) (lf 15906480269)) (node (lf 2023603) (lf 8781505956480817807402) (lf 2023603) (lf 2023603))) (node (node (lf 12282159251) (lf 8486457122796149047324) (lf 12282159251) (lf 12282159251)) (node (lf 29140413874196) (lf 1008911876761583680) (lf 29140413874196) (lf 29140413874196)) (node (lf 9003002018649834291348) (lf 138000118644778) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293449)) (node (node (lf 14966841503) (lf 8855392013067104190508) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 9150612001129799385178) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269275294) (lf 1103503968992739416) (lf 123160269275294) (lf 123160269275294)) (lf 136348502523915))) (node (node (node (lf 11074117765) (lf 1080969472745799744) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 9150620987438333214772) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289221) (lf 1130485979774369812) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 7305766419586253045782) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 7822194192156302082076) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 9150449853951027707962) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 1130496975964553252) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 130854232637544) (lf 2039929) (lf 2039929))) (node (node (lf 118759605059732) (lf 8855464061865049227292) (lf 118759605059732) (lf 118759605059732)) (node (lf 105015777091751) (lf 954875278302806092) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 138000521297968) (lf 15101272277) (lf 15101272277)) (lf 3293463)) (node (node (lf 15100813471) (lf 1035922479409578028) (lf 15100813471) (lf 15100813471)) (node (lf 864796144299327662) (lf 9150666047623862812768) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1859683) (lf 792723697592205320) (lf 1859683) (lf 1859683)) (lf 1116978478555529244))) (node (node (node (lf 1188959098322862084) (lf 1035944469373550603) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 8265006136212335362102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829174317131) (lf 1130514567077117972) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192058063) (lf 999900283352629284) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1466515) (lf 9150395794262824747036) (lf 1466515) (lf 1466515)) (node (lf 12953460911) (lf 8855446063959214129210) (lf 12953460911) (lf 12953460911)) (node (lf 1974497) (lf 1103512761596231716) (lf 1974497) (lf 1974497)) (lf 2056413)) (node (node (lf 1286173) (lf 9150395803058917769260) (lf 1286173) (lf 1286173)) (node (lf 136901614297269) (lf 9150621000632472748108) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733439179) (lf 138004682702958) (lf 121510733439179) (lf 121510733439179)) (lf 3195179)) (node (node (lf 6644097059) (lf 8043618184630142189620) (lf 6644097059) (lf 6644097059)) (node (lf 106115288670369) (lf 134700912082952) (lf 106115288670369) (lf 106115288670369)) (node (lf 57181383442500) (lf 6493920523659648335884) (lf 57181383442500) (lf 57181383442500)) (lf 954862086109429812)))) (node (node (node (node (lf 155659) (lf 1026920779659116598) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 8486421107193269551156) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 134706147213320) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 7453250294686092181516) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918828892453732493) (lf 1080987064931844192) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292621) (lf 8265123229802647207990) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336164282380) (lf 1130512368188047382) (lf 42336164282380) (lf 42336164282380)) (node (lf 811091) (lf 8191327237512327004198) (lf 811091) (lf 811091))) (node (node (lf 12147925125) (lf 8043645193033766928412) (lf 12147925125) (lf 12147925125)) (node (lf 3959840787) (lf 8486457142587358347328) (lf 3959840787) (lf 3959840787)) (node (lf 48384216547396) (lf 1130534359494672422) (lf 48384216547396) (lf 48384216547396)) (lf 3162371)) (node (node (lf 4228112407) (lf 9150449846254446313516) (lf 4228112407) (lf 4228112407)) (node (lf 4161232946) (lf 9150621005030519259220) (lf 4161232946) (lf 4161232946)) (node (lf 794719) (lf 1103500669249847366) (lf 794719) (lf 794719)) (lf 3277145))) (node (node (node (lf 873787397950718084) (lf 954868683179196480) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 9150566944242804670516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295802051) (lf 1103486371706159116) (lf 14295802051) (lf 14295802051)) (node (lf 1621361843598311524) (lf 8781559983183671934988) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1433735) (lf 1117019159478976523) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 8855473083357955145782) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1103486373048336416) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 8191210149419573297200) (lf 1859795) (lf 1859795))) (node (node (lf 12416376981) (lf 8265123215508996046876) (lf 12416376981) (lf 12416376981)) (node (lf 3557064724) (lf 1026926275271098432) (lf 3557064724) (lf 3557064724)) (node (lf 5973270551) (lf 138001058758704) (lf 5973270551) (lf 5973270551)) (lf 3244301)) (node (node (lf 53330676293663) (lf 981879283881033772) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341815) (lf 1080983764853407834) (lf 4228341815) (lf 4228341815)) (node (lf 6510329944) (lf 1103512765488545886) (lf 6510329944) (lf 6510329944)) (lf 819740897712504843))) (node (node (node (lf 13221798021) (lf 1116998268757737483) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275492) (lf 7527109351664846848054) (lf 101166882275492) (lf 101166882275492)) (node (lf 1630279) (lf 1103473178103300116) (lf 1630279) (lf 1630279)) (node (lf 1080994217999302828) (lf 8781541974282720559126) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11879587985) (lf 774704904928591900) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 8412670162993851039802) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695949) (lf 1103486373316771876) (lf 1695949) (lf 1695949)) (node (lf 8121024600) (lf 8191327250706466537534) (lf 8121024600) (lf 8121024600))) (node (node (lf 14698143901) (lf 1080949679992946716) (lf 14698143901) (lf 14698143901)) (node (lf 105015642742935) (lf 8855419052257054507084) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777877) (lf 138001461477438) (lf 1777877) (lf 1777877)) (lf 3277089)) (node (node (lf 106113677893777) (lf 9150666019036560490540) (lf 106113677893777) (lf 106113677893777)) (node (lf 860289795624386718) (lf 1117018059967381604) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181459523) (lf 108863999754248) (lf 7181459523) (lf 7181459523)) (lf 1008900880973791239))) (node (node (node (lf 352267) (lf 1117009264881107028) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 9150449851752004452406) (lf 102816082649251) (lf 102816082649251)) (node (lf 99739700883462732043010058) (lf 1130534358286712852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 8191210142822503530532) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801122323) (lf 7822239228152575868956) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 8855464078357723643962) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1103478676869480486) (lf 1728595) (lf 1728595)) (lf 2007277)) (node (node (lf 1946320908) (lf 8043600165833586163756) (lf 1946320908) (lf 1946320908)) (node (lf 1515703) (lf 8412697198885266473044) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675210) (lf 1130514569895690302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211569)) (node (node (lf 15235063971) (lf 837768493851426868) (lf 15235063971) (lf 15235063971)) (node (lf 869299194036617376) (lf 138000118136840) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 125909316706469) (lf 7305577262904345001996) (lf 125909316706469) (lf 125909316706469)) (lf 1035926877187244043)))) (node (node (node (node (lf 548899) (lf 1080963975187660854) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 8043735278220454035508) (lf 11611185285) (lf 11611185285)) (node (lf 46734412128323) (lf 1103464381473275916) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805189808295) (lf 855785093665898508) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253963) (lf 1035953265466703883) (lf 253963) (lf 253963)) (node (lf 130304007577741) (lf 8855419040162426601526) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480331) (lf 134700241584150) (lf 15906480331) (lf 15906480331)) (node (lf 2023669) (lf 855785095679164458) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 9150449837458353291292) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 8265123235300205346880) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1103486373719425066) (lf 119311307530437) (lf 119311307530437)) (lf 3227907)) (node (node (lf 10805829783) (lf 8486421102795223040044) (lf 10805829783) (lf 10805829783)) (node (lf 12819325107) (lf 8412724223781565628506) (lf 12819325107) (lf 12819325107)) (node (lf 778331) (lf 1103512763877933126) (lf 778331) (lf 778331)) (lf 3309929))) (node (node (node (lf 2483101701) (lf 1008911878707740736) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 8855446060660679245876) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182403) (lf 1130512367516958732) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 1071957876316946452) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 136347495776267) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 9150666024534118629430) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 1130512368859136032) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 999903583229689918) (lf 2040053) (lf 2040053))) (node (node (lf 14564139159) (lf 9150566931048665137180) (lf 14564139159) (lf 14564139159)) (node (lf 9002839869819446395028) (lf 8855473088855513284672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51682952757270) (lf 1103490772168654896) (lf 51682952757270) (lf 51682952757270)) (lf 3244303)) (node (node (lf 53330676293649) (lf 8486511174787770613804) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691405495) (lf 1026943867457142880) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321433) (lf 738667307118723080) (lf 15101321433) (lf 15101321433)) (lf 981870486713761803))) (node (node (node (lf 188423) (lf 1080976068271767563) (lf 188423) (lf 188423)) (node (lf 12349472932) (lf 8412553067204515938358) (lf 12349472932) (lf 12349472932)) (node (lf 15503843527) (lf 1103478675661520916) (lf 15503843527) (lf 15503843527)) (node (lf 7584211047) (lf 828753601639006240) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 7527082315773431414812) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 9150539925943575281722) (lf 62125695672337) (lf 62125695672337)) (node (lf 1974479) (lf 1130512369127571492) (lf 1974479) (lf 1974479)) (node (lf 1153058410315284664) (lf 8781650087062056714310) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550660243) (lf 7084360466799689891884) (lf 12550660243) (lf 12550660243)) (node (lf 9076653869361651925158) (lf 1008918473831350348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 134703731900490) (lf 16711950553) (lf 16711950553)) (lf 3227941)) (node (node (lf 15101075617) (lf 8264961099116549947444) (lf 15101075617) (lf 15101075617)) (node (lf 4362584096) (lf 9150666050922397696102) (lf 4362584096) (lf 4362584096)) (node (lf 15369789603) (lf 1071961172301299720) (lf 15369789603) (lf 15369789603)) (lf 1035922479140667399))) (node (node (node (lf 42334217805837) (lf 1035947767908483083) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266125508770) (lf 8412634131997808754742) (lf 102266125508770) (lf 102266125508770)) (node (lf 120410416455883) (lf 1103473178237517846) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 855785095410728998) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931262867980292) (lf 8486322014807327686684) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 9150620990736868098106) (lf 12953460881) (lf 12953460881)) (node (lf 5704933395) (lf 1103486373450989606) (lf 5704933395) (lf 5704933395)) (lf 7449862207)) (node (node (lf 14832378013) (lf 819749697295401004) (lf 14832378013) (lf 14832378013)) (node (lf 12953526453) (lf 9150566961834990714964) (lf 12953526453) (lf 12953526453)) (node (lf 14832853149) (lf 134702925938750) (lf 14832853149) (lf 14832853149)) (lf 3244351)) (node (node (lf 15235113123) (lf 7822284277342989189172) (lf 15235113123) (lf 15235113123)) (node (lf 1153027619828400288) (lf 16845832200) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099004218327990436) (lf 666609717644263436) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1080962874132037643)))) (node (node (node (node (lf 1335429) (lf 1035930175722176523) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 954862084163272756) (lf 15369281669) (lf 15369281669)) (node (lf 46734412128261) (lf 1130493675819008012) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108012517094375590) (lf 7231979437793722482700) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647199) (lf 1080989262411497483) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 1008906379203444790) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832738501) (lf 1130493677161185312) (lf 14832738501) (lf 14832738501)) (node (lf 2007219) (lf 7231979454286396899370) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 918820093004709916) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 8855419045659984740416) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406084) (lf 1103500667370799146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178761)) (node (node (lf 1564831) (lf 8265096202707324796972) (lf 1564831) (lf 1564831)) (node (lf 1564735) (lf 9150593986731289870426) (lf 1564735) (lf 1564735)) (node (lf 123160269373646) (lf 1130525565817438282) (lf 123160269373646) (lf 123160269373646)) (lf 3342703))) (node (node (node (lf 4630618117) (lf 1035933476472012864) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 8855464075059188760628) (lf 15503646887) (lf 15503646887)) (node (lf 15369674949) (lf 134699570495500) (lf 15369674949) (lf 15369674949)) (node (lf 60480320782378) (lf 855785094336987158) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 2214731789) (lf 6641602571436743295004) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 8265006138411358617658) (lf 16040468655) (lf 16040468655)) (node (lf 1827023) (lf 1130525562998865952) (lf 1827023) (lf 1827023)) (node (lf 16712130791) (lf 1071965575314260038) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139169) (lf 8855446047466539712540) (lf 14564139169) (lf 14564139169)) (node (lf 34638307581975) (lf 9150666030031676768320) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 1103500667773452336) (lf 8120901717) (lf 8120901717)) (lf 3195157)) (node (node (lf 10625756967207516225552) (lf 8486529189186280128556) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691372703) (lf 8855473106447699329120) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101272225) (lf 101164465094664) (lf 15101272225) (lf 15101272225)) (lf 1035913683047514123))) (node (node (node (lf 1368199) (lf 1008922871206674439) (lf 1368199) (lf 1368199)) (node (lf 58826892337187) (lf 9150422830154240180278) (lf 58826892337187) (lf 58826892337187)) (node (lf 1777863) (lf 1130507970007253012) (lf 1777863) (lf 1777863)) (node (lf 61030076833839) (lf 8191327234213792120864) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 8412526031313100505116) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 9150566947541339553850) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1679505) (lf 1103503965503078436) (lf 1679505) (lf 1679505)) (lf 2056411)) (node (node (lf 119857371906194) (lf 8412526040109193527340) (lf 119857371906194) (lf 119857371906194)) (node (lf 9076653868811560468630) (lf 1026932872340865100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51683154083914) (lf 138003608961118) (lf 51683154083914) (lf 51683154083914)) (lf 3260711)) (node (node (lf 2885984291) (lf 8855256909476329340980) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 134700106678280) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 5903624713299868942348) (lf 1876069) (lf 1876069)) (lf 1116987273641295883))) (node (node (node (lf 95118293082253) (lf 1117012563415990362) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 9150503894947532996662) (lf 26941055131661) (lf 26941055131661)) (node (lf 113263389532354) (lf 1103478675795738646) (lf 113263389532354) (lf 113263389532354)) (node (lf 7584202800) (lf 972878685722574886) (lf 7584202800) (lf 7584202800))) (node (node (lf 12147925139) (lf 7084387479601361141788) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497320592) (lf 7822338327135587500096) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916739) (lf 1130512369261789222) (lf 14295916739) (lf 14295916739)) (lf 7382745150)) (node (node (lf 88521223348365) (lf 837764095804915756) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 8855446078252865290324) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 1103490773510832196) (lf 14832804045) (lf 14832804045)) (lf 3342661)) (node (node (lf 55528894275619) (lf 8486367063997741006900) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 134703462531080) (lf 5033746499) (lf 5033746499)) (node (lf 57731273482279) (lf 8781325796003048243212) (lf 57731273482279) (lf 57731273482279)) (lf 837769590141796363))))) (node (node (node (node (node (lf 286725) (lf 1008906378532012039) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 8043699249423435006004) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 134705073340424) (lf 13624729795) (lf 13624729795)) (node (lf 495452590436827174) (lf 828755799320117260) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 774704907479523460) (lf 1035951066443415563) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 24741830492172) (lf 954863183674900534) (lf 24741830492172) (lf 24741830492172)) (node (lf 42336231399437) (lf 1130507970141470742) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177905) (lf 8781505954281794551846) (lf 16175177905) (lf 16175177905))) (node (node (lf 10537312389) (lf 8855274910680699322396) (lf 10537312389) (lf 10537312389)) (node (lf 3557187603) (lf 8043735284817523802176) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 134701315325990) (lf 1744981) (lf 1744981)) (lf 17248952513)) (node (node (lf 2214846487) (lf 8265006130714777223212) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 9150611997831264501844) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 1103512763743715396) (lf 6510338139) (lf 6510338139)) (lf 3162443))) (node (node (node (lf 1335443) (lf 1116994970222804999) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 8486484157588052852788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 1130500272888872972) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642343) (lf 8781541968785162420236) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433745) (lf 1080990361923141643) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 8855464076158700388406) (lf 4228259887) (lf 4228259887)) (node (lf 130305886822541) (lf 1130500274231050272) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 909828291610361904) (lf 2056419) (lf 2056419))) (node (node (lf 12282224791) (lf 954848890023739420) (lf 12282224791) (lf 12282224791)) (node (lf 3557179428) (lf 8855446067257749012544) (lf 3557179428) (lf 3557179428)) (node (lf 6376071251) (lf 1103512761998884906) (lf 6376071251) (lf 6376071251)) (lf 3326217)) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 4362592311) (lf 1035947768177016922) (lf 4362592311) (lf 4362592311)) (node (lf 122610177917086) (lf 134704670769240) (lf 122610177917086) (lf 122610177917086)) (lf 774704900767711243))) (node (node (node (lf 13221601413) (lf 1080969471201902603) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 1080962874132480052) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311429) (lf 1103469879568367636) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 7969849206241004863510) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 8264916049926136627228) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 8265060181606887161914) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 1103478676735262756) (lf 14966972615) (lf 14966972615)) (node (lf 8121024600) (lf 7453376422963449479230) (lf 8121024600) (lf 8121024600))) (node (node (lf 118759605141654) (lf 9150611967044938924060) (lf 118759605141654) (lf 118759605141654)) (node (lf 105015777091735) (lf 8855392030659290234956) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930389) (lf 1103512762401538096) (lf 136904298930389) (lf 136904298930389)) (lf 3178785)) (node (node (lf 10805813393) (lf 9150620983040286703660) (lf 10805813393) (lf 10805813393)) (node (lf 864796144299327646) (lf 1035953265735155812) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6913040483) (lf 999889283538255880) (lf 6913040483) (lf 6913040483)) (lf 1116978477548142603))) (node (node (node (lf 145136138895364) (lf 116557293109332) (lf 145136138895364) (lf 145136138895364)) (node (lf 90068884532267569981440010) (lf 8412580088802280210486) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829040083011) (lf 1103503964429336596) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192058031) (lf 101166076461092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1728659) (lf 6863008536317934354460) (lf 1728659) (lf 1728659)) (node (lf 16174686383) (lf 9150593969139103825978) (lf 16174686383) (lf 16174686383)) (node (lf 1843345) (lf 1130534359360454692) (lf 1843345) (lf 1843345)) (lf 2105589)) (node (node (lf 18143888187405) (lf 6863008545114027376684) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526455) (lf 1117004865827848268) (lf 12953526455) (lf 12953526455)) (node (lf 14832853195) (lf 1103489673596534846) (lf 14832853195) (lf 14832853195)) (lf 3244331)) (node (node (lf 11208532131) (lf 8264979113515059462196) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695665) (lf 137999446966280) (lf 141300197695665) (lf 141300197695665)) (node (lf 57181383442468) (lf 828743704692031500) (lf 57181383442468) (lf 57181383442468)) (lf 1008905281637974068)))) (node (node (node (node (lf 286731) (lf 1035927976698888199) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 918833287144243252) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 138004682096648) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 8191120057635816423436) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 1080987063388209163) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 8412697182392592056374) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167939596) (lf 1130514567211335702) (lf 5167939596) (lf 5167939596)) (node (lf 811059) (lf 8781623047872106397734) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 8265006121918684200988) (lf 14295408773) (lf 14295408773)) (node (lf 12282405043) (lf 954868681233039424) (lf 12282405043) (lf 12282405043)) (node (lf 48384216547348) (lf 1130500274902138922) (lf 48384216547348) (lf 48384216547348)) (lf 3187075)) (node (node (lf 6375596055) (lf 7822338316140471222316) (lf 6375596055) (lf 6375596055)) (node (lf 4161232938) (lf 1080980466318524500) (lf 4161232938) (lf 4161232938)) (node (lf 6510338079) (lf 1103503967784779846) (lf 6510338079) (lf 6510338079)) (lf 3318163))) (node (node (node (lf 1089541) (lf 954868679756480523) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 8412724202890844700724) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369543875) (lf 1130507969470382092) (lf 15369543875) (lf 15369543875)) (node (lf 1621361844068098150) (lf 8781650055176219508748) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1695879) (lf 131950455947370) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 9150620988537844842550) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 1130507970812559392) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 891817192172601406) (lf 1859763) (lf 1859763))) (node (node (lf 14563860629) (lf 8412697168098940895260) (lf 14563860629) (lf 14563860629)) (node (lf 101716973625493) (lf 8855464081656258527296) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376022039) (lf 1103486374122078256) (lf 6376022039) (lf 6376022039)) (lf 3260685)) (node (node (lf 35736342732817) (lf 8855419034664868462636) (lf 35736342732817) (lf 35736342732817)) (node (lf 4228341791) (lf 1117012562409242714) (lf 4228341791) (lf 4228341791)) (node (lf 53332622901280) (lf 1130534363252768862) (lf 53332622901280) (lf 53332622901280)) (lf 864776894657298443))) (node (node (node (lf 882795696851353733) (lf 1026932871938015243) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11812520100) (lf 7822257256844736544822) (lf 11812520100) (lf 11812520100)) (node (lf 12027736546106338197510) (lf 1130494775867523092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 8191327228716233981974) (lf 1957999) (lf 1957999))) (node (node (lf 1319057) (lf 8855211860285916020764) (lf 1319057) (lf 1319057)) (node (lf 62125695688749) (lf 8486457139288823463994) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101190349) (lf 1130507971080994852) (lf 15101190349) (lf 15101190349)) (node (lf 141303956299993) (lf 972886378143219782) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12550643859) (lf 1116978477548781596) (lf 12550643859) (lf 12550643859)) (node (lf 135802505322663) (lf 9150566957436944203852) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 134703329247300) (lf 16711885013) (lf 16711885013)) (lf 3293473)) (node (node (lf 123705863938193) (lf 7527091336166825705524) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 9150666049822886068324) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 118759604551688) (lf 7181459491) (lf 7181459491)) (lf 1008900883591462956))) (node (node (node (lf 614411) (lf 1117009263874179083) (lf 614411) (lf 614411)) (node (lf 837765199746654370) (lf 7822338321638029361206) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 99740291179273090748661770) (lf 1103469879702585366) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436039342) (lf 8781505953182282924068) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 29139004465157) (lf 8043600157037493141532) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686381) (lf 9150611983537613340730) (lf 16174686381) (lf 16174686381)) (node (lf 696403) (lf 1130500274633703462) (lf 696403) (lf 696403)) (lf 2007261)) (node (node (lf 17594132365324) (lf 8264961094718503436332) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711622839) (lf 8486484175180238897236) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1103500668712976446) (lf 15101305051) (lf 15101305051)) (lf 3244337)) (node (node (lf 11476983971) (lf 8855274923874838855732) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231119024) (lf 134701985955848) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307497435301) (lf 7453151215494289850380) (lf 130307497435301) (lf 130307497435301)) (lf 98965107064884)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992772206690358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 8265096207105371308084) (lf 15369347237) (lf 15369347237)) (node (lf 55530505150531) (lf 1130485979237498892) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720846534) (lf 909828289194442764) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385035) (lf 125353386131556) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 9150566945342316298294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980237) (lf 137998776467478) (lf 13758980237) (lf 13758980237)) (node (lf 2056437) (lf 909828291207708714) (lf 2056437) (lf 2056437))) (node (node (lf 117110136348821) (lf 8265060165114212745244) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 8412697187890150195264) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1130507971483648042) (lf 117112149942421) (lf 117112149942421)) (lf 3252619)) (node (node (lf 12819112095) (lf 918828889097732140) (lf 12819112095) (lf 12819112095)) (node (lf 12819325099) (lf 8486511200076538052698) (lf 12819325099) (lf 12819325099)) (node (lf 778319) (lf 1130534361642156102) (lf 778319) (lf 778319)) (lf 3342697))) (node (node (node (lf 4630585349) (lf 1008911876090232843) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 9150593965840568942644) (lf 15503515811) (lf 15503515811)) (node (lf 14295867589) (lf 1103492968776024076) (lf 14295867589) (lf 14295867589)) (node (lf 58830516477995) (lf 8191075027137100775446) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 927837191354318982) (lf 1117024657037197319) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 7527136375461634375738) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 1103492970118201376) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 1071964475802632260) (lf 2007269) (lf 2007269))) (node (node (lf 12416458901) (lf 8412724189696705167388) (lf 12416458901) (lf 12416458901)) (node (lf 1098977826827436180) (lf 9150620994035402981440) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48384015122454) (lf 1130512369932877872) (lf 48384015122454) (lf 48384015122454)) (lf 3260687)) (node (node (lf 10625612834976808796176) (lf 1008900881645305900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405487) (lf 8855464099248444571744) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179297) (lf 747674506507681800) (lf 123710025179297) (lf 123710025179297)) (lf 1008892084880637963))) (node (node (node (lf 319495) (lf 1117004865827602439) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8486340043499488362550) (lf 1400875) (lf 1400875)) (node (lf 1035941177349128326) (lf 134702523645972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 909828290536620064) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422740499) (lf 7822230220953321111580) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446929) (lf 8412697184591615311930) (lf 62126769446929) (lf 62126769446929)) (node (lf 16175079631) (lf 1103492970386636836) (lf 16175079631) (lf 16175079631)) (node (lf 9445854497302812229816) (lf 8781650096957661364312) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698373279) (lf 7527082324569524437036) (lf 14698373279) (lf 14698373279)) (node (lf 9076653869361651925142) (lf 8855446073854818779212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040025) (lf 138002266783818) (lf 2040025) (lf 2040025)) (lf 3162407)) (node (node (lf 8265006124671624773776) (lf 8412535051706494795828) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738289045536) (lf 1117024657037197418) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504007363) (lf 999907975236206600) (lf 15504007363) (lf 15504007363)) (lf 94565113888779))) (node (node (node (lf 80999653353768227677749252) (lf 119853881704459) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102266259726498) (lf 8486421108292781178934) (lf 102266259726498) (lf 102266259726498)) (node (lf 120410282221763) (lf 1130494776001740822) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913457) (lf 882806693175001126) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981046450943836164) (lf 819740901202378780) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16174817457) (lf 1080966172667363386) (lf 16174817457) (lf 16174817457)) (node (lf 745555) (lf 1130507971215212582) (lf 745555) (lf 745555)) (lf 901214)) (node (node (lf 10537312397) (lf 8855256905078282829868) (lf 10537312397) (lf 10537312397)) (node (lf 136902151184565) (lf 8412724220483030745172) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305045) (lf 138001460822078) (lf 15101305045) (lf 15101305045)) (lf 3309887)) (node (node (lf 8338730055520019054755) (lf 8043645206227906461748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 134702925594632) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 8781316788803793485836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116991671687872519)))) (node (node (node (node (lf 1597573) (lf 102261695397895) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 8855392017465150701620) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505150469) (lf 1103473177566429196) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365720617126) (lf 7305766414088694906892) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647215) (lf 1117018059967332359) (lf 647215) (lf 647215)) (node (lf 1062946280693858444) (lf 8855446061760190873654) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480325) (lf 1103473178908606496) (lf 15906480325) (lf 15906480325)) (node (lf 2056439) (lf 7305766430581369323562) (lf 2056439) (lf 2056439))) (node (node (lf 3691175955) (lf 9150503880653881835548) (lf 3691175955) (lf 3691175955)) (node (lf 12550824083) (lf 9150566950839874437184) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406036) (lf 1103503965905731626) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211529)) (node (node (lf 1826975) (lf 8412670155297269645356) (lf 1826975) (lf 1826975)) (node (lf 35738356244535) (lf 8486529214475047567450) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708908190) (lf 134703731245130) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 1035933474257109003) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 9150611980239078457396) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295801989) (lf 137998105378828) (lf 14295801989) (lf 14295801989)) (node (lf 58830449360938) (lf 891813891356016662) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 3288473613) (lf 6715389547731715719196) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 8412580091001303466042) (lf 11745452199) (lf 11745452199)) (node (lf 1958095) (lf 134700912672800) (lf 1958095) (lf 1958095)) (node (lf 16712130743) (lf 999917876880851032) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165808402580) (lf 9150593952646429409308) (lf 101165808402580) (lf 101165808402580)) (node (lf 34088551858214) (lf 8265096220299510841420) (lf 34088551858214) (lf 34088551858214)) (node (lf 8120967257) (lf 1103503966308384816) (lf 8120967257) (lf 8120967257)) (lf 3162391)) (node (node (lf 10805829789) (lf 1026915280154820652) (lf 10805829789) (lf 10805829789)) (node (lf 105015911309487) (lf 9150621011627589025888) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345441441) (lf 101165136265224) (lf 141302345441441) (lf 141302345441441)) (lf 85770967531548))) (node (node (node (lf 1630343) (lf 1008922873824018516) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 7527136373262611120182) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777861) (lf 1103489670777962516) (lf 1777861) (lf 1777861)) (node (lf 7449960527) (lf 8781650066171335786528) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 8486313007608072929308) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 8412724206189379584058) (lf 11879702701) (lf 11879702701)) (node (lf 16175079629) (lf 1130525563267301412) (lf 16175079629) (lf 16175079629)) (lf 2056379)) (node (node (lf 119859250970780) (lf 8486313016404165951532) (lf 119859250970780) (lf 119859250970780)) (node (lf 106115288719541) (lf 8855464088253328293964) (lf 106115288719541) (lf 106115288719541)) (node (lf 6308978770) (lf 16443179112) (lf 6308978770) (lf 6308978770)) (lf 3309863)) (node (node (lf 6644080675) (lf 9150404814656219037748) (lf 6644080675) (lf 6644080675)) (node (lf 106115691323553) (lf 137998641561608) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139264549) (lf 6051198665889813790732) (lf 57731139264549) (lf 57731139264549)) (lf 819754097288069172))) (node (node (node (lf 95118293049477) (lf 1117012562409111563) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 8043735279319965663286) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860593524939) (lf 1130500273559961622) (lf 119860593524939) (lf 119860593524939)) (node (lf 7584153648) (lf 999900283486847014) (lf 7584153648) (lf 7584153648))) (node (node (lf 14295408787) (lf 8043618171436002656284) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 8043699256020504772672) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1130514568285077542) (lf 14295916691) (lf 14295916691)) (lf 17249018097)) (node (node (lf 121506840682645) (lf 9150422824656682041388) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581241) (lf 9150593983432754987092) (lf 1581241) (lf 1581241)) (node (lf 14832803997) (lf 1103500669115629636) (lf 14832803997) (lf 14832803997)) (lf 3162439)) (node (node (lf 29140078338053) (lf 864790091615698996) (lf 29140078338053) (lf 29140078338053)) (node (lf 13356277955) (lf 138001997414408) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 7453205258689818394636) (lf 61029942616135) (lf 61029942616135)) (lf 864791188308672523))))))
set_option maxRecDepth 524288 in
private def p35341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf547d74feb9e9a026c1a68fdf18ee0154258806f05521b7c062818701421cc4387876b1a1219dc16e83cf1fd30db41e24f7d8dbe1aac34f81971efa0d641e64fe799fe18146c54fe58f461caa7abcf5705b53f8e19d83c5079e195416e4fe1808a021a7efc1a11ec53f760618bec9fb701b402b81e11f8209943ac87a30ec93eae7d5875a9fb307441fa4fd780ae3f027eac7310f421ca27e9c6df0ca62bc27e8c0c3017e2f6a6a2c4b91a893f3e25884b51b151c6e3ab875f0e1e1c6c38e87831f493f3639a80a09f97028439887350e1e1c5c38e87811f4b3e940324fc98f3e1e027e3c1d904ed3f060f0822c8edb12f43b64d458dba3db21a6cd45069a3f045f880c11a593e9e7d3875c9f8335140cb8ca701822fc26b0c6e10dbe1aac34f835907ea0f126a2c19d069a026c6778f4d1f8235846a24fc581361b7c355869f07920f341b38f6306b13f0636f806d1a1e3d3c1608f97804e09da6a2cd3b0566015c36f80a10e6a1c5c3ad8f9706760f341608d0f03c235127cbc0570dbe08ac7af81d91a1e3e2e16082769ac33e5c696cf91194d0d367a68d3b013633bc15980570dbe1b747c68c271ec201ac687834d078a34b47c58d6101420f3405a8f97194e3d8c63f818f1efe35047d1c1d10b453e5e0c38f6318fd3e2e0f082b300ae1cd438b875b1a8b08b43008d449a5b0d3436f83c5184e02f465383dd1a590d3604d8cef1f1a3d8468781e1184e3d3469d82b300ae0cec115875b0e2e1cd41a68d6180d606140cb80a1017a329a1a6ccef1f1a3d8468781e10566015c19d822b0eb61c5c39a8c2700d634ec1a680a1017a35846534d3b8dba12c425a8d3b1e3634da6b0cc2700d61b7477e8d41096e028405d8bf0869b3d8c1a6476d8dba169a1a6c18518fe061c0c78f7f194e3e2c6a0409b9e9a1b7c1628fa31f82026c0c283c9079a0d9c69686e107ea0f3c0c2808f055e01b402e8c2b04fa0b643b5876d0e1e1c4c3b1872b019e02dc7bf81710972059403b80070072099431a8c6481373d347e08fa31f1a3d84162805d0dbe026c0cb8f7d07920f341a68d2d18560f3c00584ab019e02da04dc2c50dc21b7c04d83f5078a0f241a681a51a5a0abc0368c2b04fa02fc6ae8c83096e015405087310e1e1dac16d86771ac1026e157806d1f1a3d8416286df048a0d141e283cd079e06940d0809b1f2e002c60c8c17183a3e745ed4f97994e33245f88f9d18fd002e036827d017e002a04dc6dd013612c425b84b51f2e3f0e78d8d909f833e8c7c68f61058a1b7c68983451f7f06741e64fbd8e82048a7ddc061000a048a7dcc07705b21cac7dbc7a30ed93ed625c80b69f673eb40504fa99f5202827d8c79f0e813ebe59c865b16693eb63a08fab8f3e1cd27d4c7371f4f3c4409147738e361dca7d2c009089d002e15486dd05b23d643b5800b00aa01643878c7b191a1d8c78d82650c6a323a7d1c2c50dc21b7c0ce83c9079a0d147c883f49f43196c4af4f9f8f421cfa7cec055006a03047cdc0611f3302847aacf550e393e5e157806d1a76336465c8d9d04f6031425b8f589f2b1b7c0f782769f273d7c1e7833b07893dd67ba87569f2305cc7bf4c6d80c200cc6364f8f8f421d5a7c6c6e30dbe0a6c14f82c103d209da7c5c1970dbe1b742d3859d016a07441e44f898f421dfa7c3c7a30e653e160cb86df05763e0e1ef83c89f031d1c0dc4f7f8dbe1b740af4f7d8dbe065c1ee83c89ef706747a74f79824601847bbc73f1eeb1e8438e4f738e923dc63d1873c9ec31b7c7b04f6f897a02da7b6c49708fd3dae3a281e104563da638d875e9ecf172431c4f658ebe028438d87389ec71b7c36e8f5a9ec30b041394f5f83c208aa7aec5a71b5d3d6e07081629eb30b647abc0a10ed63d563d087309ea71b7425984af1b2e3c6c6d14f5184363c627a7c6df0dba058a1e3c4c70b4d0f161e380b107893d361ce86f89e971b8c37083bb05ee3d2634584bf0ce5393635c84370afa1472725ce4d1c761804725432581d207e41924f3d8d763cf27a3c4e9016d3d1616583d29e8714fc3654f41819e075a79fc4ef0a1d3cf618783329e771afc35a870306d61b5a79cc6b50dfe1b52369c6b50dfe1b4a79bc6b506e21b620f5c1eb00593cd62c286fa9e67042435a831106fa0cca798c4f70abd3cbe0d983d49e5b0de4795c6b9062204441994f298e061ad41c086d69e4f1ad436942fb85f60ba405b4f25858209ba791c2bf04e13c8635b85f10de2147278fc3a7067d3c76277850c8b83101c2e04f1b8982101c2414f198d760dcc1984f179e2e2d8e5b186230c522d925b1cb690c4a2d8a78bcb6116be189c5ad46db8e021b6a000c00700020a9411682db0eae1e843b54f15898e3c4e0d1859e9e231e643a14f0f86220cc20f6c0af005907ae0f581ed0d653c3626580b69e1706642cf4f098e061b6a783c6bd0db13c1605180ab03ad3c0e35a86da9e0302c40eb4eff819a0bf22e0c4c108f516ee2e085bb0de53bee35d821b0bf116862008efa8b3b1684059859c9dfb06642dc84bd0b453bee24884b908f53be6112821100593bde2c086f29deb11a42ae4ef3858609ca778c1ef04dd3bbe234863c9ddb15e43794eeb88d21582774c4d309ce02da773c53f0a7a2df2772c4fd09fe00b2771c309073e0e2a770c1ef057e090276fc58709ee157276ec2d30505) (ReplayFast.packedGroup 6 0x1b8440f8af10d561a7c371835d06ae08e47ca824506ce0a644be481f8d561a7c37183cf12fa207c1ae835704723e54410481f879e1b7c599881e95e3307436f8af092fb1b7c4be83a113152ce61b383ee95e32ccc56149c586da0d524bac6a91f89208612282988d5303d4355869f0dbe1aa47fc873d19c6067461a83c906b20bac17b823d13923fdc4e246a98d521aac34f873d15e2091c1ae882116660bac1d6897496670eb41d08a6a90432bc41658d7707a61a9c34b82490dc617cc66482470d3e262c59682ef05be2ce4311882116653326175838105ee27244df862913952bc639e86a90d561a7c1ab8af105d633244ba4af18d561a7c1ab86a915e229ac664c3ad1a992bc635483a11a991aa6355869f0dbe25f417782eb05be2b0c354873d15e20d5c8004af18dbe2bdc34b86ab0d4e1a7c371824704920d742f98a5915d60e9c6bb862315e2208630c861d099219ba354c6df04cf06741e440f58d561a7c36f80f504ce1aa47fc873d19c6067461a83c906b20bdc11e8af71fee2bc2354c26701ea1aa240fc3a714b11aa6355869f0dbe1cf4354835714b2207c7ff8ac2903f1b7c41086dd15b21b841f882e505ea064c0af80b703a22b8c2c484bd1ab91aa639e82cb0d2e1aac353869f0dc61b7c123824906ba17cc52c8aeb07ca2b0c1c0837305ee2be44f686a915ed0f961d383d284cf03d434b86ab0d4e1a7c37186df1f8a1cf480182671a620f9456183a714b20d741b0824513da33242f9820115d50f9613c830d1a1e1cf463f8d3120061b8436f836707e629640c983e5067a09146774267a0061b7c133837f1585099e801873d0d561a7c37086e30dbe0b4c57b8267074e29641ae823d04723d22133c2d1059a09e418686df1046207c68b8f6319ee07841338bf90ece3fec3cf872100c1400e39e86ab0d3e1b8436f83ef06ae2b0c800ca591fff0e9c6a64fc59ff206747e24ffd8b1a1bea7b1c245048e333c13d8d30861b1b7c1864ce38dbe3fe47df4c1d86fe0fba186c27504e6009c0588f4e81eb0c3407a4757806e0192186c3ad06191aa6100862919c50f9612b83e51f223074613827f19910c3639e839d0d561a7c1d0830d0d5209141ae87568d531cf436e86ab0d3e1b8436f835714d60fc40c981c902bd0c3639e86e50d2e1b74355869f0dc21b7c354830d06ae2a4c53583f1034e064c0b1815f01b6074454e85890abe16bc27885390a3e2a1a186c73d061a1d5e1bf8a6a869b064c7c8430d8d2e1aac353869f0dc60d741b3836f047a2cec2f98b33165a096631286c881eb0e341c7830d06120c0c12c80f5069a2fe207ac34d0eae32bc0c98f91185e02ec07a4757818203d239ec19b1ec503d67fd805304f2018438e871f0f421e8c3ab873d1ebe33dc07a8c2f04fe09f466782431a6103d636e86df1e96317407a816502be0584052801b010d3d2e36e86df1e953fee36e86df006200cc6178c5d1e97036c0bb8160869b3fe436f819d1e960d341e44ff985920aec005434d833a3d8c7f186970d561a7c36f834d05ee0b941ed83cd06660d6411e8a4714823fde32a8f4c9e9706747b186ab0d3e1b7c165800b059230d41e683c91e960d627fac309075a0e327f9c30307193fc627886929fdf1a9c34f861d0ce53fb625f80b69fd30a8c1528cea9e9708f47a5866a9fbb01547f482a31eae3f740348c089fd301540348bec9fbb12cc2578bff1fba362a641c4b3095e320a7f1c0db1ef530d636f8c349fbf0c0c1934d618f421d8a60ecd61183a308a7eec713006201827dbc6dd1a363c6c68c4faf8f3e1d6a7c9c12318f53586140827d198934963a58d098f3e1c8267ec0571fd5320e67f8f1b19f930fe36e85330b4e3412005cfdf01361b746608d611efa02d4005848300523dea005ccc10016355a61ac3c906ce0f32615c0b307991c5e2998d208e271b7478d847f092e30d2387c0c501862f9a005c34d01363d34684800b1a4a18d438780c50e260f7461547138e1e342469281e11e9a18d402b806f069a0aa437186e10dbe0f1419d8f5f0eb21c4c3b2826505a20b543458b388e1f3d3469286351906002c68484b100de0d34154809b0e2e06140c3870f04fa30ac1ee86e30dc21a9c34f868b0c323d841698bd10c023e4461f4f61966619547d7470f83c2015c36f82650ec61d9438787130ed61d647c982d899831b7c1bf8fe898571b8c37086a70d3e1a2c30c8c2b19811c5e02b82a90dbe028439887350e1e1c5c3b5875b1f823f8c7af4d25990634247a684b100de0d341548fb71ec23f747f68ca317da015c0c380a10e6a1c5c3ad87310e1e1c7403080071a4a18041164fed80161b7c1ee8fe89fbb3d847ee4fb79906342402b8f4d096201bc1a682a904f23e347db8d2517da19dc0618f57030a061c7c88ca29f6f1b7c7db4c839a123d347ef834d01361b7c6418c7b1f6f0b0413b80271ef5320e31a8c829f471d9464bcfb705b5320e37186e10d4e1a7c3458619192e30ae33b860117a1002e7ef8c8301363f7c6b08f7d016a065c36f869f0d560d641e2800b031e1b747d18d5c8017026c7ef8d611efa0b0436f869f0d560d641e283cf032e3d34258834d1a26002c7c88c2a983b09ec60e4d09813634246794feb806601827d1cfa31efd34267a6809b069a0e747f58ca107ba1b8c37086a70d3e1a2c30c8d090cee)) (q (ReplayFast.packedGroup 6 0xd43c08c9d195d1e064ba80350e7e1dfc3d0871d1e92064c0298781194632760608060985f0ad469447818e7e1e043cf873503260614029806d055a32ac05080c10e1e091c6534af18c6a403a4bac73f0f021e7c39a8193033a06140298975048a30bc6678c9d00da0ab465a49758e7e1e043cf87351e92064c0ce81851a2625d40368cab199d25d60ce87211e92344c39f87810f3e1cd43bf87a10e3a0cec07a8193033e061405980b10156079c120824312ea355c037863515e219bc3098675195632bc8068d310182096c7ee4cab80a60ab46558cb581820282643c3d105b925d637186971f2a064c05986e50dba1a9c36f847f090635142488029053617c40b082270212060a39fc33b0e4202cc05880ab00a61b7439f8975190e079c12282411aae17ec78d84831aa60fdc2274c878dba336478d853319a930be7a48d13048a33124bac721033a1cfc6178f4912ea14cc7db4c2f8dba35b478d85331ad525d6036873f0e42064c0c286dd055a3e7465c8f1b0a6632d239fcf490e4203d40c9819d030a01bc39f86351a2e328c15a8d13048a3e74662473f86761c8439f89750a662bc43098cd5048a354a578cce7048a35924bac0b3016202ac120867303ce339a39fc06f1e921c840c9819d030a02cc05889750ce601bc7a485330c2635ac65a873f1a3125d66bd8cc31a521cfe1568f9c8e431cf40cf8c93185e0674643809718ee3d2463d82ad032631c4060818500a601b405087350f3e1e0439887a10e3a25d405980b100a619cc30985fb1f4a323204bc193033e067439e81850162014c04b872118e2321c64980c1056230bc39f901101421cd43cf875b01621b7c7af822b1f8e31ea39fc73d033a1c8464382b1032631c406080970d561a7c114835d00a61b841f98c7f07a21ffc578472183261cfc390901981821c3c6534721812e06143908fbb856231260298fa70f1e1d7c1158013000e3de239fc097033e061405880530dbe1c841588c490e7e3e9c3c7875f1ebe08ac7e38d209f4f014c39287451f75312639082b1012e064c0c280b100a6030405d8c191e960a346248ca301aa3e9c7af473f8e420ac404b8185016602c4029873f0f321cdc3ae822b0462003c2fd80a10ce6405e25b8f528e7f1c8404b873f2026405a7d5cfab0461405e0c980b301621bd4807c81f19851cfe3a687430e42025c39e819d0d561a7c114835d032602cc05886dd202a1bd4531900b05ee19bc6614721812e06740c9819f030a014c36e86df1ff632bc6b980c100c21c7439087a10f3e1cfc3a5812301a6163480750158dba1b7c1d08a50a0271d343a1818500a61b7436f812301a6161c807c16102ca06e2805c18500a61b7436f8123036e034c8074097812e064c0ce873d00a61b8436f8c71190e0304158901307e6402c1e88af1075a2062578c73d032631c40ce8c8707a2067c6498c2f030a02c405087310f421dac16e867515e1404e39e9013182e00c40cf8c93185e067464382b1032631c4060818500a602c48088f9aa0271cf40cf8c93185e067464382b1032631c4060818500a602c480880a10e621e8438e8f4b1fd63112808c06d00d631ec1468c16985f1b7425784b3191e3c6c64640978326067405880530dba1b7c19e8ffb195e0304030871d0e3e1e843d187310e56403404b82a5055634c468b830d051a09dc13c8c2f004e01dc807c16502c140360ce8193195e03040cf8d73030a014c36e85331ad63c6c6b6806f095e0282805cd31067a31fa7dfc6df05763efa7c3c01701423e1c38847698f1e1da2804c1e905351e163bc8784851b1b7c14682729fab3f54050434d818202ec650834d1841401e06a873d18ed40162178ef8a00734940db406380a602ec03b8063200334243964fff89ee3fde2c3855e9fc31b7c7edc19d1f8b0aec1e44fb1973e11a45ad426380da098a7cac6e50dba1b7c00d8049008a05847b1c1630326060a7aac3a107a53d2636f8c969aef14e40a04d4d8e7a1aac34f813f1fc60d5a671c0530182061c0db81231f621d2a664c5390b850a4e06482931fc1325e0f782bf04ed30d63b4801716671e3c38c4af18e7a02cc0cf866f192625d637a8c9890433d54031481f8d0a19ba3b2c64f0c411ce639c80a08ec71cf464346a986060ca207ac6dd0dbe03d435489750e7a207c6988c8700aa1d8c65780c5030e1d9405880b3033e35cc5788d1704ee3e540158cf709060a946b6806f095e3d5c33a866f104235ea578c0c500da0a8c5788d7b0cde19cc33a85fb1eae3f6c2598cf70c2635aa578c4b715e11d9639e881f190e1d8c657818700aa34c437286dd0dbe058c0af8027004200a406d8183186a345c3b28b331af62bc425584b1090635b2578c2a300da03145784b33897e032c05b47659a62345c151806d018a1b7405a84831ada2ccc1638cf71fb607842fd82650cd21d9433a8c96966734c468b82a300da03145998d7a986b1cf46438187018a015436e86df061a09dc04280b505420b0c23f8d7b1ada01bc599c4b115e33d5c410c6771aed1d8e40f873d190e015469886dd0dbe064c0b1815f1f22009c01480db02ca30bc62e806b017e00e403b872b0e521e8c3d087330ec6208413b80b505420b0c2418d7b1ada12c40508efd031e35ca410cc2f00d634c468b82a304ca07840ee8cf7199e09146a6481f8e7a) (q (ReplayFast.packedGroup 6 0x60a610c4bf0e7a31dc3a48c271aa630841618c4519ab33fc641cd57191d31de04b86dd0b4e3f1a613c0970182030c6968c26988b0ff4256806f1aa6025c39e805301421cc439987350f421e8c3cf871d0e221d6c6418c45187f30fc63b4c458dba1b7c04b816301b6034c39e805303c2005c0198c45067a3d7a641c6dd0dbe025c0b180db18a633f46754c21889a3fba578caf11906343a3a4c0f5012e1b7436f881f0e9234840b18029184218d465ccd371ad930863a48f97056e345a3a4c09719721d2415c8cd48e931d2440f8c3b1972025c36e8cd50b4e3082651c053193234a4686818d067a3dac7d64c21856e3f1c6218c210e871b7436f809702c6034c39e80f500a601bc258863519d631ec19e81230e861e6439b80a1018202ec6518f911845310e7e386dd0dbe025c0b180d30e7a014c6948daf1f5a01b480b87430f321cdc62180a08e9332e404b86dd0b4e32e404b86dd0e92120c0148f4e8e93207c65c80f5012e335415b8ca70e92362e39e8cc49887030405d8c4299ab1b9436e86df1fb932e607a8097016a32e47a48d8b19aa365a6c5c0b5015e207c39e86dd0dbe025c0b180271fce1a9c34f844d0c2d346663d8ce3194532e625e8cb899ab346431a8cd50976362a65cc0b5012e33547e3881f187602d407a80970dba1b7c39e8163004e034c13b8f93018202ec6538c430c6a32e47c88c3898431bd46104f93895603d40298f9300da028439a879f0e823eb431a8cff1986323a7d6c0531932330c6864f93895602d40298fcb19d631ec037833d01423eb47c95007831a32646478fe98c6a31ea661c33d0245310e6618f9118853f9e355869f0482091c1ab4fdd9efe058c01080db016e032406681829f9f3e2438e481f897e207a7cbc0970dba1b7c7cb8d169f97025c36e86df1a363e5e7cb81629f8f06340c8873d19253f0e2d38d72869b1c841a64fbd87a20d32610c6dd1841352636e86ab0d3e1b846908d291b5e3d2477e83f319860f444e2834c9a7734ec6a44fbb897e19ba7dbc05300c13ece38e80689a8335042998c7e9f573fa41558cee9b2f12fc25d8d969a3312ec68c4fa587fa32d27cec58d17313e567d580a09ef30aac7af4f6581a23d4a40fc2bd103d1e263d187889ea70adc05b4da380a6019605087310f421c7403280070efd0bce17980b69b231b74657cefd195d360e36e84829af7017415c80b68f030b1c3c04ccf80a6333a627cfe7189d1db604b876c9acb12f42d34d57867a31226a9c2a7056233ba6a2c4cb0b4d335636e84b901a233542414d378972120a690cf4d1af5339e018807a99bf34243b34cab818612b46554c27818602ec6134cd9818612cc3018caa99ab009405b4ccf8bf61dfa662ccc51b5d1d2637a87488e771cec0504ca7994e34a2662c533193132d631a847084b7029412d4c2f855a30ba655c0531f95329e37a8d2099433f3c6cb84ad1b45327639880a099072bc41538d16989f07843bf4c3b98760acc15a8cf6987734341588d7a98433f0c6ce477f9eca08b2397c33d1f751c861d39014869b1b7436f8a63075a2aea08fc053023d0a36684876e84b71284044406980a601a208fc03500c1026606082a51891025e0c280b301621b74355869f0dbe1cf40ce819f0326025c3908099023e0d741a68cf71a0a32843ab877f19d60c3413b8279004e00ac0b0848302ca33fc037825b07a240546779013051a1e64610872f00ed096e3ab834d036e338c3a690070f32313c3978f4b00ee308208fc0b301621b747a4811f12ea096c25784b709663d4c339866f0c26362c26d847e92eb01b4035806f1846351468d425b9e9202643908193033a0614029825b1a2e328c0608c3b01421cd44ba879f000a3ef261dcf49016602c415a82a71a52207c687497583263d2465180c11041096e4ba80990e4206740c2805304b600147fd8123055a3eca12dc97501321c840c280530dba1b7c12d816101a63de24bac19301821c3c05d8975194d096e0c9825b2032067412d8af1030a30660298f9a95e30ab41518d3084b706740c280b30162014c12d89751042028415682af103e35ea410c053104125d607a8193016602c40608c191a8a2bc465c425b82ca03d40c280530176018c12d8f9a823f3d2404c87210326067c0ce818500a635cc65e8d21018201b4156811f01421cc439a87a10f3e1d1c3a0900b07a235741238d40823f3d240cf8d2100da02cc05886dd0dbe25d46ce8f1b090636440148401096a05846c18daf02ca00dc6a2866f18761a14031827d1a81026639080970326067c0ce81850166014c36e80991a0a35cc65e8f49018234846ae806d055a091466f803503ba3e74030871d0f421c344ba8d9d09060fdc08f801692eb02cc05884ad096236446d787818c2619ca3a4c6351b39026604b8193033a061405980b100a61b7436f8099069a33dc65087130eae1dfc675830d04ee09e4013802b02c2120c0b28cff00de1d243d1872b00ee30841468cef07a20a9c7ac47498e661d2405083a3036d1dfe04b87570e26067467b834d030a014c03682ad1f351d5e018803318423d2c627473f80a61d5a389c6dd1905026605980b10dba1b7c7a4873f013212bc25b84b31ea63edc339866f0c26362c24187130d0a00a40188d3702c209f40b280628e7f064c0ce80530e7e1dfc3d0871d12ea) (ReplayFast.packedGroup 6 0x1e7c3c947558f3e1d523cbc7a119391c363d0870c8f0f1e843c347798ef21e723cac7790f2d1df63bc877c8f1f1e3c3cd478d8f1e1e523bdc7990f191d363cc874c8e231e8c38847538f461dea38cc7a30ea5005e38c80168e2b1c5400b47118e22005a386c70d002d0186060805300c12f6e02b8f7884b7011c12d46db8d6a1b6a599c6b51e0d25f635a8f088be71adc2f943358d760cd219bc6bb066d090602e82408a3f1ae428f456d8dba15b2094c05b025117c635b85f08bf31adc2fc45f58d6e17d22fbc6b70bed149635c85248a431ae4290451d8d721472291c6b90a450cce35d833286731aec19c43318d760cc236ac6b50da91b6635a86d88daf1ad436b439b8dbe0e6a4bdc6bd0da51e2e35d8f0e8eef0174770400b801630223afc00b17fd1d060058be28e7b0b247f647378c8e1bca030d00300c11cd62c886f68e67192c14c4731854e03141e882d888af017c22b472b8b6e1c3e0cc85a48c6f1e3c3bb46218dd60fba235c7790f150e2640f8cc10143188400580a118050d3603580bf050200ec03b40f5802e2ccc3af40a180de03d439e800b0d561a7c3708bf917e22f8c05082a700aa06341f9870f17ce0d341e8830d1e9209e41ae8f5908d63ef2050c06f03263dfc0b881651f221cf400586dd17e22f8c7e88bdb17be0a9c02a818d00720e2403b872b0f461ccc05084af1dfa30221c4c00b04f209f41868bec869b01bc39e800b17e21c3c5f18be700aa06341e8838917be035431b819f181212bc05087310e6a1e843cf87470e8206f4091833b0b0e0d3231bc00b0e7a2f8c02a806f0dba3dfc0b281b70e9a1e6439b80a1095612bc2d38c088713002c5f68bf10dba1b8c36f8f4b01b62f6c14d8f4f04fa25f44c2819f12f618dc1c48c0895e3035409148e78052112a410c19f0dc9207e0058bf48c43002c3108bf88f03036c016462181ea002c36f8c03103e303c31a8bed056e09dc0138f4f033e18823b6c3030d251d8e0ca80b68eb700ac2254757858619ca116c05704591d2639b80a08e870344390c4bb016d1c4e27b8ef48dcb03447b746218dea30222adcfd500f50f1e47383a711f90e261c4855a81370b9405b409785ce02da005c6df012e0f1c04d8621078e002c1e380970e7a1b7436f82c907920f347be83cf0676351436e86df012e058c0698f7f02ca1cf4372871319c6063c65e471398e2062c64946e5878e1b9404b86df01370b141e6834501361b7c04b83c7079a3e146a646e5878e1aac34f86e50e7a309c7f08fbf07b60d62372c3c7012e1b74355869f0dbe1b9415083c9079a0f3c19d873d1efe058c7be835902ca009c06983db04ee3eac68c46e58c420f1c00586e509561b7436f809702c600847bf83c71fc60b2468646e5878e3fe436e86df012e058c06980271efe059439e83c700a60f241e68f7d04ee0f3c19d8d1900da028439887350f421e7c3a38741036e048c6384621878e025c355869f0dbe0aec1e483cd07b61cf41ac43c7812e1b7436f83c702c600a465c83c70ec61b743a48c271ff603d4037862119ee3d2468b8af10c6a34843728c19031e061c6578d728dcb12ac25687811ad518861e387630c42063c0c38d911ae518863a483c71a621b7436f809702c6036c62e8c2719fa1c743d08731054a01bc02980a1095612bc7e143c7878e1b7404b86df02c600a469b43c781ea1b941e38f490e7a401c37283c71e921b7436f809702c6036c3a48c27185e014c3108c651a3600cc0368821014212ac80b85a71b39188637283c71e921b7436f809702c6036c3a48c27185e014c0378621014212ac25784b11eb9188607a8f4900a61cc43d0871d0c4218d47f58c528c431cc43d0871d00a631b21e3c621012e1b7439e8713031a3f1c1e38c8c8e271d243728c3b184e1cf466a86e518761d2439e86ab0d3e0d7407a871304ae1c8469d84af096211ac6a44721861a01bc36e86df012e058c0698c270e7a014c05087310e6a1e843cf871d0e823eb43a187210eae0182390c06f00a6028439a879f0eb61cc43d0876b0e5209e407a82db1eb21944390877f046211a400381db067a01ec639828f182d1d0e0298c7f198633ba389c6dd0dbe025c0b180d30e7a1d0c65146218dca18847a4876d0e251c5e1e881b68e271cf407a8c430e261c5c31a8cc48e273fa464c46218c423f1c25e8c768c431d243728c3b0dba1b7c04b816301a6009c39e8c270e26169c3728c3b0e921cf461386dd0dbe025c0b1802701a61c4c61f86e50e9230ec39e8c45184e11346508c211a820c3413c8620988b01bc621cc8f0a663672310c44d0d3e1a9c31080531b163d647ab86051fa60e7c7ca4c218e7a309c36e86df012e058c01380d30e2611346508053188a329c621806d189d1c4e36f80b504ee3e4a372c0970dba1b7c25f871300ba0b1c7bf8163016e036c3724713897e31dc25f80970dba169c3a484bf012e3dfc61386dd0dbe058c01080db1a1e0b0c6a98053184233ac3ab8d0500da1c4c7cd4c218e9212fc610873d012e3dfc61386dd0dbe058c01080db1a1e0b0c0148d5318f633fc22b8c8303c201b402985fb199e3f04257875f19261e3c19e8fa69a1f025c686c6e5016d33fe6ab8c8c8dcb1b9467f4c7b9aae31ea2adc55b0d25308625f80970dca1b7436f8f7f02c6008406d8c21058e02dc67fc0cf0196)))) (q (q (ReplayFast.packedGroup 6 0x155444a507d84020a0a83dc5cb0d2541e61bf90778e061b520a1c1d5028541d60ea83f4a0e70c24838c3ad208941be0ea83f0a0db106c2f2506b88361432834c6410de5419e2348edea0cb193c37c5063875a1be2830c5450a39417e1808328a0bb08047ef505b8b92179a82cc4690c71415e0748328a0ab11a431f5053806233de2568cf6a0a3162477a479980623edc8008798a09f07241f8504d87421bea825c2cb0cf94126023808aa08f196c37c504584be0e2a821c1f303ea1aca820c5a5014a13aa81fc0d109d540f603784af0f2d40ee15881911f9940e60ed8202a06f043419c5035833a0e5c0ad5033832e02da818c199016d40be15b828b03d209ba816c4f10abd40ae31485eaa05317242f4502785a60f4a131c27b04c54096309824088df18d42375023a00201da810c2c1016d1296252808b0c8a13aa80fc0e502c54076388871ea0370134016501983ba09fc13150178bae405636086b2a0270a8c0ee827b04c9404625a85ff089d403e0cd80e102510f0e0ce839705820f0a792c3971e49403603a848ea01718ec803c39d04ae0e6a14ac2950192022a801c3b51ff70c5c1cd4ff98b0202140c14fef98ba0fd27f3c5550db5343e1ce8d0e9f8f07542bb8fc69fc313bc29d850e9f97171c34948ad8b8e179a453c5550af6170a452c2eb07e922561c0897c910f0df443ac10906652196109833090a304441ba8332907f1c0c37948138aee1bca3f6c0db02b51ef632986f8839f229445387bd039e139444347bd8a723f9c7e88886839f01ac0e787bd02da03a403787ed1dbe21947d588748fdb073c3de8813115a01ac0b680e901e220fc3f686a506fa0cca0e7cfcb110e15ec7f0889510ea01bc0358d0510ca073c726851d1aa621427e5c06f112a3f2a7f5c51d1fd31ab42f84fe1912a3f8443a4fe7902615544564fe3873a0fc27f0c813115a3f742aa88869fbb01bc76f4fd589f639327e9c4fb0a3922562ba86dd102622b435a88a5114e1bfc44a86f29e53032c275483f902622b468c8f29107d3f462c685ac9f973b7c43a4fc78b860fd462e83f09f871bfc3794fc180d601b47dfc201050d3ef634785e89f73032c04548139026353443286cb0aee14fc44348139026353443286cb0a72073c28f4fad8b1216ba7d5c57109f6147a2b1c5950ac53e9e27d8522871f0e841c74fa580d601b46b94f0d810a3c327d1c70705ee1a2a7cbc5410d953e5621e85249f271c143794f918b0a1bda7a4c301074e0d0240ec4430bed204e409887501d201bc0358d050ac205b443286911e921ef2409cf43110e03a4035816d0f7a204c0a9881c914b01bc03688a49f0b18a43644f818a7a143a452c8a51eff194c31e481380da0e447fa838f0606204c1ce83a10fda20fc1af8f7d8e1207441f84f79882614727b5c43d1e413d7e2ea802c839f01bc27684fb039d3d7638382f707e93d2e16083c89e93045c19487ec9e1f17542e9802c9e1b060c784c1a70b653c1e27d856c9dc30dfc1f64daf80de01b431e42f385c60bca664c1a71991073e2b088748383073c0e080b69b3b14e43654d97822e0cda6c8c5391b17042c28f4d7385a60a126b6c0f102d935ae0d3816a9aa7104c2464d4d8a7a1b2a6a4c21b066135161ce83d49a8318a43634d3b86060e42698c1e904e134b6037806b091534a6037806d1a1934861b983389a370bac1f74d1980d6345e0d9816a9a1f069c1f8489580de01b43208895114a34362e4863e9a0b13c42b0478380ae1e0c7e48f691f9a003c1164cff80de12c43cb4cfd808e0222638c0cf18e133de1fe8cc099df06640678f6e99d70a9c1e883b299cf00dc66fc0c31f6d336615383d119ab1ce431b83b2999f02fc243803d00f533162bd8182998700dc660c44f1f9e3eda65ec2bd0d0a32e625f866c996b066c070815a995f192c2544cab8152029c3374ca792fa1b6c0eb4ca387a206240304ca1831a0cf40914c9d81b6064c0b8815a9933056c0af80e70ad92ffe13d81dd17fd03d607a822c8c1f12f42d246098c12183c3594c938afe1bca647c2bb05f9323620584090d65321e24f83ea9907180c0338c7f9eea08b21f5c3eb0de531ee187833098ef016c0d080b698e73edc3b1d00100f11a2602d87628d0f1a2434386f2987702ec61d4c718b72075a636c57d0de531961dc80b698bb0aec0d286e4988706946214c5381b204a239ec1a100b61cf2610c4cb1841313e2638456988b0a9430086770cc5310e1648f0c987f15f428f4c3b80623eda251c30307150606065818109460222617c3090719309e3cb8f8098430b243384c178bf6115a607c4bb08ad30261648c03899202da5ffc2a31f4609925fccd0900d12fd606584a101152fc666f8fb68807101420186b297db0b241e54be786020c9a5f1c6ff1e051d5610187550ecd0d6e05f803b05022f8a1a9c3530d4a0d6a5f1c06b1f71156e035855a8eff015c3bf4bdf80ae3e52578c06f19551e8e1528cd88e37016438d47a1854e321a3cfc06f19691e760378fa480c701ac031479b830e2bc23a1c05f0e8502660c380988f3301ac673406780a6019a115c057045501ee035807a84cb01b4132444f80b2113a03bc06b00ed11be037846e845f015c117423380ae08ca118c0570461048e02a812288db01bc236407980d601e2238c06f08e11c563cf87148f27) (ReplayFast.packedGroup 6 0x34ec57c47bf86fe094a3dcc7b91a1a1efa72fc8671a1a2182718c1b302d1210641c8d0d1081305637f91650c35241e60a890708ea45fc8b684db22ca45fc12b84632306458c8b78a1f11ae28744fa86530b1a06cc72f4907982a46048be8906988f0b0c3454a0185e23072483c47522fe45b42b5857308ee1b7426d918322c6241c34a86f2920f462448386b70de5241e8b28c9704ae118c500853b188e46144838e3122f1311e8c0825708c6457c483917901e206cc623515fa08609dc2ed80ad0d6603940164a018a76457c50051898d6a1bca483cac3120e461e0788fe0958734ec5614e3181e206cc718518588ba186a8c1c2eb1839460600e801b04ee02c40ad517f814e029413b802702b545f606d811aa2f703c42895179920e24128b1c19303ad305624b857308ea11dc36e825704f205641cc839704d61bcc60a8c2da2e200b40688215053d307e176829e982b1adc34a86b508c6121400c805b00ba046c1ae849122c645ec02f805d00a2305460f80f122f1307e6338c5b18be31346308bdd032200f415884b30176156a60ac05d00b630b46088c15183e03c419e87aaa2f721b442f86caa2f3017402d80630f562fdc8bbcbeb067a2f828bacd3b120145ce5178d0d146545c61348157016d45be5688d3b1efe2b4a8b6c2c1206a067401080b695a334ec568516b9432343450e51698a1e459e3488328920f34ec7bf8906920b34ec4825165858619ba8afd15f13d318fc34785c9072227a28afc38f13d9280650189fb22be18a450051638fd234343f751618d96292c7bf8a48a2bf1b1c501515d89de41ea81dc0572075445e06081b8a08312f4820407b807601ea885c0572215426e329909a894b032c25248a78396229a81cc0352071158e27b85628f4303143d0479f89621e7a3cec4ad0f3941862bb9060a1cb067c87250cf833e445a841c707219d40961c1908298e3188c4564bed858e40923cdc1a517d91d7e0cc8c708e8301543cd415f8dba1b7c0b0802902be02cc241819d0141002e055805f0ebe1b7405787410b4e002a8adc3110735427e084909e8303010c0c04ef1857e3bc28a4c089008e4522148c49b052245668a391550115455e23f847d09f610042915155803a007c8a9c271016a11f28a8c6050e3515863468560a29f007c8a6c4b908f9452e0368d3aa293007c0218fa70901451e05380a904e200ac23e4fc18b9618fa3f5c10b0a451f5e3eb87ea913300ac120485583aa170a3ebcd2d0fad214e074832c8faf01bc03687d70c82191c427c8531efe21523ebc7d7109e190c44e88990fe301bc0368f7e8faf3f043eb864b0fe1451618b83548feb0e1478147d79a521f5a3f8cd2910a51fae8a287f50c821fc469487eaa28b01bc0368f7f0fe1450e35e9141870a1b5289fc6bd20f144f6360835922771abc30e513981861c6a7bbcf771f6d314e6298148a26f032c046513584f61cc2660c4c5058619b238dccc10e3508ce0f08232a267012408d513185be089a574c6290c4e2ba2897c41b205144b620d900c8a6f14f42778536a25715dc28f51298b2a1c4a893cb8d08362d92031c03100c5449646188c908362312891c9b308362672890c6b30806447e2ec802c9e4707bc791511da08609da872c4c321c943d62bd870521e919ae0f382408cd319a405a866a90bf14f429f885ea2370c0434950b78c0a42da88cc57d0a451d663ac822c83cb079434951178ad2057288ac33b0785444e05680a306fe0bf2888c36d102d443e0c6872ea21b16d40a0510b80da078438851098d5a148a883c57d08863fa4291474180b614cc3a0407b850201ea882c641212d0f9e1f386f2a20704f40c14ee384be3b8a880c65521ff0e9c37c50fd836616ca2ddc5bb028d43ee0f0877ea1f308041964fd785563f5a87bc05d049d43d632286f2a1e7017486350f18b6a1692877c5d10be543b60da877ea1d71aec77b50e98f8a06cc42547898f121d6230fc7072151186e30f86a10c35439e3438252a1cb15a42d150e383b642ea86ec0af004a4372870c3fd08d9437e278850ca1bb190c23e501da03a3eda86dc36f2195330600a80071981436632085f0a1af00dc7db90d5884a434e3a9871ea1a30e747fe50cf85e20fd2860c6bf06d641da76dc6490de53b5635f83652181330e1fc8cc29bb30a3416d4dd780be016c6ec8dc10a5a375a748c3850aae3a447494ed38caa1bda749c05b00be3afc75d852d1c853a4605780ab0b493a2e7698e911d1617fc7494ed39db63b4c3008ed49db7180c3028edaa19b017c75d50cb815a02ac02e805b06a61afc1ac9077062e0f22864c3a70df5431e165824ea18b0c042778692a18715d437950c180ba016c1878358a17f017c02e90bd8ba21872675c18919d542ee152877e8e371c6c11650b98d5a1ac40fb50b7856608b285ac40f0d6542ce2b485c084670aac11950b183de09c2857c0e3025142b61b483f0a15701d40b750a98dbe1bca853c7090de5429660784608daf0dbc36b50a38a963932850c5c90bc9427e1b18f3ca13b065c810509ba12a1a3431c50998d1a14242f450978ba217c284ac5890ab9424e32580850535424621784410059423e1bc814491cf006c473508d874e0f52845c5491f5542262768692a10f1af483b508581d20caa841c7030a9e1b5a840c43d08c131fe63f8fb6a0ff)) (q (ReplayFast.packedGroup 6 0xc5c1e0839aa3ff0bbc14d51fd9ada1eda8fdc06b1ad947e6381918294031c1c50051f78a9a47ca8fac0a9090547ce8eb91df09fa34da8f8c37f049947be1b6824ca3cf13f48f351ed8b2a1bea786c54d1e1947a62c486fa9e1b09ac8eb8f0d23d23b942be8780a3d71afc79b51e9803e34da8f3c4d10905479605983caa3c7194c8f0c5950ded1e0628e851f08021e028efc57d092214728eec15d0166120a8e5c4012395476e27d857d0922472a8ecc54f0a3d475e27d86cea397153c28e51c981d238c2367c54d1c9911d623a86cf238f225c0b1919f804e00a413b80b50905225e05880b3112d2db6160826695af03a43544ad1975e3b7c5e1492fa39229221c5c3a107151b3e367847516da2b5c497825708c615845685161873a0cfa5d0c301065524be4978ba122c22b5c5c151619f0a2e3a5d0cad7125e09a478684631742467c8e5916117692e864978ba11f0a2eb28c0c4dd016d2b5e1358ad69e1b00948c0492f925e1b7c2c084631e1a471c5c891d11dbe2dea8eac39d0df5474e0d383d4a3a31ad438086f29e1b16045b88baf0d6a1bcc3808b990a76160478680e922d1425616583d896db11d4367826b04ae118c56b909516da47446a691d31e86137c5bb51d384ae34328e8c5810dbe3f0c23191d11a1a2e1a8e8c6df08c634342c08fc308c6467c26f8bb896db09ac56b825708c647448e98d0d16d9474e26f825708c634347cb8b94a3a3160436f8fc308c634345d2509588ea1b3c23191d1212a3b7c26f8b7aa12b137c6a684f10b021b7c7e18463212a2f0a8e8c5810dbe3f0c5b88baf1f2e137c5cc51cf8d220c9a8e6c2ef053d472e270814b1f6947266868a3ea35306fc05b4ad9847a186a497c26b125e2b5e56c843315ae4606057848295b312e42f8840f09052b5e219844713d3053c016492f84ae118c8b5846304ae34145148d0d14491b3e23a86cf125e27a2568cd0d1efe2e8a497c25708c646a45688d0d230246a4568846304ae34348e38b6d125e471456b4ad184ae2b4456c91c788c6341256ccad912622dc48e2c0f10d5115862b0863e93d311d436789e92353462c13b80b509062536207894c988f0adc623518b83ea462a4f4c25708c645ac4f48d051451225e13b802b09051b3e26d86cf112e095c23191a9238a471c7bf91c123122e228e3cf7f1721471612b8463171e3f048c48b8aa353136c23a86cf112e35348d451c18c4e1b228d4c25708c646a47bf91c0a353118c5eb8fc117aa462621c9096a2ff066c070815c9f030e9c4ed494d880217c244bc6cf09b611d412b8463129a45fc44b494d929a47148c491c11f0a46a47c08ba0a38b29247c28a3a929b291c5c78bad129a2f5c7c0c4f11f01470e262866ea38334145d75189a3122e428dfcd0d1f2e251a367c4b90d9d46f621c889aa37706cc0b751b78b8e188c2f251b189e214428b7c2eb22dd1b468d88b8e8d9f11d426d91b709061004207840d22ca09ac1348f1b236646ec14586d10d9e1ad436f86b3062e090412951bb8da21b3c35a86df0d660c5c12082508da31b4423051b987820d5a8dbc6b50dbe124c37951b584a60a2c12851b38d7a185a8d8c655171125364a680f1171d46be329865b171546b6329865b148546ae2ca90c8a35303c44a151a78a7616ca8d2c5892191468e2c491a1836616ba8cfc4f121294676078816e9fef3fdc587517989de45e27fbcd0d16153f0e35a8fc28f7313c47fb447588ea1ee28c7c4ef1f0111d60a9847508ee05440a6918e98a7314c0a3518f810a463c14f919b05da3d4a8cdc023015a09da8c7c1e9042a463a41fc6b5107d466632986f6a32f16342d7519587422bba8c9c1e90bed464629d850ca31f09dc056802ca31b0e847fe518b83d217ca8c4cf85170545fe6a68d0d1efe2f3a8bcc0f11f0145d6078905ea2e303c4287516d946628747cb8a48a2bf088c2fb47b989b21ee26a0c68f0651307e4a880f11725241e32a86f8911b064c05b47b984ae118c24b87b9111a307c48391751a7618fc6a08aca983f118c12b89e7146618fc60ac68f0721223623a847704ae118c60f8c151112136c7bf888c985b417c4044c1f88ea095c231915f185a45c4271916d16f624ec0788c1f22e707e4196516d9a1a3dfc5db51619f0a2f028afc25708c645ca72fcd0d0c7e2ddc49b8d418d1e2bda616c8891a1a220257bc0f106512bae327868a920f34ec57147b9892e1ee448349ed8b8a18fa457c58d1da52106078832c8f7322bc3dc847522fe45b42318840920b06cc481c3a107a9210612b84db2312325c65a825713da241412b8d0d120603c44208d3b15de1504561d1790a1d210612b87031c622102482c90501e22b0c8af854115d634ec6a08af695d734ec5754ac3920a1c0c7188ac293db27a44f6839105fe0c244ed835d0d7e14ec8b04c1584d605648b8802d01a2088c14f47b98f7222be248889b842e17e23dcc26b02b211d423b825708c61ee472f8c2c912f34347bf8b84908334347bf8b2e8f731ee41358399092215ac23a84770dba095c23184dd22e2017402f8841112e34347bf889a912f225c45988af0a823502420c6e7182a176c35986cf8d9e11823dcc47504ae118c38384e322e214ec3dc90fd108146268b58ad11a1a460669d8acca2fb085c2f951798d1a18fa8b7c217053d240e69d8902a2bf) (q (ReplayFast.packedGroup 6 0x1ad418b86bf097211f44dfc40d2169265e4cb921b137d144e36280f102ca144c8ac8075091a106c8df5159a1f22d72289c0f1132e26fc20d853d0a25454e2318755141d159e3aa8566a28f18f44e34ac38c7a2d9241fc1f921dd159e2b38475107e2b0c0788463188e448e231863d21f22e0e5b0886716b52b0e0788463158648644e1863d10ce26f2561d20d08c6264c4cd8f670c7a193c4ca91b3081e453241fc83f08c6311c4f9c4e501e23e5c196820116a120fe272883e9303264c364832d0652178c913483f907e3e5c4c8483f81e23e5c1949123244d1d964c881b31301159e2b38755929a453231ec5cb0cb618e22b3c56708ea4834231883f1ece193c90c8a1315d61bfc35e861b0daa091c34545678ace18f2157c2af1a1918f69068475070e118c3b287550e0e42a431e86990d2a0abc5758f670c9e185a3aac4630eca0e1c41f89f3055f106c7b382af091a44bc03a807303ba1d5480c49f3907e118c90689f315d63d9c3278ac30c361a2c25c80d102ae35ea561c7051412150487e483f88c618f23b2cd0d0c7b282c623895c8acb11d48a992370dbe159431e8765124e15d47e1921e8ecb095c2318d0d02a6248a31ec56508ea454c91b8257107e1d947918257241a118c31e483f88c611d412b9153246e15948b5476593462d1491f8b828c7b34347e0863d1702193c30d456588ea454c91b8257241a1b7c23185651586054c3b29147107e253a8a3c153228e343431f863d1f82171432791b31281451e68689468ecb15943838153158611d48a992371e4648342318765123a48644a1476584ae118c3b2856f0aea34347cb89368ecb42a434a869902a634347e0863d0eca2502561c56508ea454c91b915502ca046c561483f8ace20fa855c99714f208045d04cd5898a02da561c7071e46095c9068463158603c48ac8f23241a159c66a4e5f8d82451266ac3cf070e42a46308c4d18ce304402c84b300d60e5c0b48c5b20be062c05e82b119a933264df8b5d188f01d42454ac3941e18f4686864f0c3645b22b2c47522a648dc12b8463188e15946a68ac302a6253a561cd0d02a6251a2b2c475188e454c91b825708c635342b28b3b1a1a2cc22b2c4751a9a311c8a9915502ca046c91b8257241a118c92085651585311e37f84b908fa00ac62382709587272c5b3923f179915960b2825708c61594561856f1cbd2b0e07882570dbe118c7e18d0d177242ac3828cc91585159623182571a1a03c40d991470dde159485592431f822b0c29c897b02de01d44de52439a1a1b7c82f8a750c7e0c5c35f85c50d6542ae4e190ab16c1451e0d985a908c6095c68680f102ca45648a386df22c63f0c6ee89c300ea2d82920c92f141e343431e863f22da193c2e291b2a47f080491ec075050d454e013802922a5283e4b08a3b141e48ee20d923980ea123291bd155129a11f48c581eca46b2584507807502d548b60228088a44348b491083caa43f2e4490f86caa46706cc846523185de0a62912c2cb05311b4e82f8aa088eb11d40a986d3244948be11e861ca45b029c05a82e308fa0a6c00f8088a4430bc4910522b85de4822914c65b13f90f5e0d9839b073a345c1eb807105960a6a913c6910a214896177922185320a6c10a80cb01114846038829ca2fb0bbc0fc829895d7282c50688b38cb63d9a433c97b0a7245a22edc40f0bb51b4e23a826b0da62bac459825702b245f49088867244948462318fc110c64892575c6ff242122ce369826b15d6353445981592449484690882ef2441489684885f10bf2103c111802ca44707e41935211a2fa00a48a6517d8ba217cc2f88223080207b423e4b398e0a15bc8544aeb8da6095c231863f0b8a45f2369c6d30e0e0bc4912846308ea488c57586d324220bc4383922717222d142448b39150e0c0436485e3064d489e12b84631a19489689f9220a4472bac369921105e2095c23a815308c6343490c8707123a03c459c905f14f12bae369921105e21c1c0a98aeb1706250c0788b3920be2a92575c6d304ae2baa59cc3b516712bae178870708c62baa908c6d304ae11d42319210a4431a2c25c8756a42345ac9088d0d141e486620d8488a4230bc43838a3b15d72bac31e516d94763f0451c4ff7a2ce1442369c25708ea48340a986df08c645b47fb92111a1a249c90c8539243e2e447e1856f16f6163436990c90d7e2a1a90fc53f09ca2dea90cc6cb17223f0c2b790fd16f548465c18fc1170218fc31e85c50c9e46cc5c386cb0a7e13945bb516d8dbe45b42b38fc2a34f03c490c516da2da095c23a815308c6469c68692110a7a253c5b3921d81e2486e20d921989de1442908cd0d242203c43658b67242f106c28952118d96253a8d3d16d02a6118c27291bf234e14f4907c53b177146fe5e691791285469e12b91a70d96461c5dc51a7a37e24da8b6c25702a61b7c231916b22da3f0c2b7920f146623844ff81b3234d483e68689fb145e14ec907516d88c611d412b916b241a24bc8b687050ade42a434a8699242228ec507853d242713bc83552119a1a18f4327865b0c2e28e28b6c15308c6095c8b59213125e48448b652158dbe0c5c80b521393f634344ff52118a7a483e68688dd21fa28ba906c407098211f2905cffd1771482610b8298a40f0c04902c4f70d25480e1d38a7e88eb11d424b91fea403) (ReplayFast.packedGroup 6 0x43e41eb8564a1f318f45df41ed862e15c427d86b90dbe1b0490a86b308fa176405490f903d945566868fc10c7e2f242e29014a0f31f8483c81fca293153428f5143818a438a890c6cb0a7247247d549d7a0be275c36550798c8a15c40ac815309f61b2c29c851d1f561004074804b08fa0cb40f680a903f209ac8a4829c99931b0489049d781d214e428f47e1a41a19140fe86b91672054c23187e1125e280c51f8a3711ca095c7b383d70c9e219c8b647e183fa054c0ab87e113ae27ec906864508c63d9c686864f2452095c91088670735275e35c8645167248340ab846313ae28bc4ea83a704b23d9c6868a310c9e095c66492211249275e0ab89d7241a19142318f671a1a193c32d825724420e6c35286af0c2e237c91989d893af237491989d68fc341e418b81fd02a61ae4322857102b213ec36f84630fc218f48a189fca0f30c5c32281fd0ae21ae459c815902a613ec36f846320f21f9c5178f671a1a456412b86c1242a1acc23e85d9015200b487cd149224a0a7283cc1fd0ae213ec0a9846321f241e28a1c6c1242a1acc23e85d9015200b48a491cd224b15c427d9123809a012429150f9862e343484cc25721a20e6a83cc8dd1f7b06cc71880e9249e147a4a6c6411299397e35a86df062e1afc35949f393e609c2664c33f0452186a61ad0671691246e320891a97071a4c1808a72941f172488d896e93e717548c949978a163ef419349818dbe3bda4b4c65b0ded255e11e8e5e92934264349492585fe0e6a48ec4b909be11fa48dc94d1a6d2466100905a922f48040ae48c98dea0f4a459c6950d32185a0fec1fd09b6103a433c6a50d5e185a207c4b908fd07f60fe840f0c861914231815310ce2d144938c471345219e433840f02a607f445986411246118c7b388c90cb62492464c64112461914462820108c63d9c3278be724b223b2461c5331be522ce4598867081e07f432086e908c6230c4648c470c862d2410086430dd223545f38a6e9193190c90686410c8a118c4d38d0d1ece494412b864f2366186c92c86af045225ac1cd830122c1230e5c3863d22862e02459c86703fa103c32186410c8a230c459920d08c61b2431291229187191486e86410c8622cc90684631ece497c92848b3a41a118c4cf863d2245219e20786450c86054c0fe8959140a235c03a8643216a28123b2d23b13950abe1808a7c83fb103c32186410c8a118c0a981fd055e250c47088cd12922472157c6430c8219146648a0f01e243e4078899683fb118c0fe82af0ace1d923eac5571e051d96207864102a61d9437484630c7a25046a69143128d1d96157912503f90abe0fe82af081e054c3b286410c86246423187d520f2247c4bd85390aaa3f4448b47d59166246a3b2c2af03fa103c3218641244e03c4231863d13e62e0a279c691065507f627981fd08c648620fec40f0c8a190c0a982af03fa190486e86f10dda1ba446180f102b205a43b288bd20be25a23b2c1a701e21d944c085c30aaa266a279c40f0c8a054c15781fd0c8223240788d4d10ce270a0fec7d70c8a118c4ab915503fa18f446541fd883619141c3846301e21234039841b1ece3434330865b0faa44bc28881fd203213cc27a8c3486d70c5c80183b50d7e0dac7918354a2ab190c32288b31329255e32086450c7a26f2157c40f0c86054c906864108c60abc8aa846312ae43742318f6724bf193c92ec61b02ae3d1e11d84b91e8d455650588dd00ea122c5054aeb8aae22524abcaeb0ace255a575c6430c822baa4abc6410c7a28e245ec6c10dbe400c2b591552086485401642af82a6103c3228463070e190432188bd12ba0abc4ab4fa18c8a19044ae85c91f4218e292dc58d0ded4966321920d15b1495e2a08a30a4a70f6492982889ebf17e42f984471ebd49561ce8f44a4a7059c1965251933e22cc4d0524f8a7216ca926c53f16ed492e17b83eea4931e4c7e6524783660f62922c6c106b1490e2e8922f8d8248ba920caa1215626ea91bc3a71ff9489e1008840a43f1bfc46a440f89b6103a90dcfe1177146fe80386f8a2db196c522409785f2025a8b5c3692289235635f88d4a2b3196c51848d586de1b52289c23d138911d61008326881f054c207847511ae144c3aa89228a27118c493863d124a48347b3864f0c3608a47d1823d12162354476447588ea103c28989a3168a449603a90b588c6122a289c755081e11d4231920d0a2618f485a9123988e2d045a182011ece0c9c32783010c3608f453750b58c7a267c4d08f670c9e186c85a8fa3130542d6114823d12d623561808f1e8a2725646238a04881f054c23a851311aa103c48e88cd12921d544a149498402106c85a894f0bd21a342e3850d129214e44bd50b58bd21a3429e850c881f1d5420745658c7a252a207c4750aca054c2898d4d11aa118c85a840f2006448c2b389470c7a44fc4a051239232448c47585c90402426488d440fa41a118c89285671222251c31e86b50972250423e86bd081a103c90a861711e6454e32790fea24b4834231891f123212e47b3863d08fa193c48d840f236542d623188c3224a1222855c20117cd41e648c820121f21b2c285902891ab22f43aa846311aa23825aec6a520f1235646a88dd0acf106c686848d04fe44ba289c75508ea159c8a984630a2603c42318997188e1b7c5ae8b672156))))) (q (q (q (ReplayFast.packedGroup 6 0x402e2e5865b20161be292ec65324b549662bf810b0a9a1492928c6c1047a174430c51cb89da1a448e5524f88d218f291dc6411f85144e36085128a2b1a8c28a8f26a46b43fc546516b876a45aa914c65308d218e43468eeaa44b2c0487f8a72a44311a4244521988d23dfc8ffc25722c20e6a4f9d003076a05cc4f982b707d947ce0749172a3cf10f488251898c8e46228eec6b70c8e26028edd0d1055d472e82b8522a2fb0abc8b0c39d0f790abe35f831707363c8c15751598c8e110c84b47818a9e1e028a6c2d324a5451e1ce8956a24b0dc4890c557166543763568618a16b0b4c923507983f217d27dec53b1fa13de632a8f0d85a619f2664c5d10be92d565b8894317112ce6140832c95a3110c32389bc929b100424049438b123b4a48ec20b1dc9238622187558c8e17c20fec755123a1d540fe840e911342ac54e41fd83da07f43aa8b3908c62b448f391608f03042c292475583fa15c43aa84fb09be1e023aac1fd11121d54466c54f11291d560fe86b90ae2222437f892f1992054c0f684630eaa23344ff88e1146606cc91a48cd8dfe15c427d894d16aa250c466820117ce235447b4cc9911207f42a791f296ab33242b884fb165a2d544c5820106561a3c2f4854f1ef133267188b5581d2153c7d5488983fa07b478688890ae213ec35c861f0c8a054c231894d1e862d9c4a79079139522260fe815303da222452489ff11c24484519492f8c8a42a2444c1ed03fa054c7868159125e22244a78b3b1f7a2f0a444c1591e8615c427d86b90dbe2ed4444915913ae1b2c54e853904b20c5c7d58bbb009633224a6cb55127641e44db492f887a253423e80af0c8224bc32091250bf13d1e8558ab29e1b475c0fe492f937a00b20f6c1ed03fa24bc2078b398afa12e4241840d239524be0fe84fb0ae207b449791cb229924be0fe91db03d90abe1b8914483db07b448e81ed055e103a45ec20111bd0abe45e82af146e07b451684631dbd0abe15781fd03da24ba48dca97122f42ac4d8448d8d82176435942af83fa15f445e81ed08c6246c59c8f0d091a0abc29180e9122e3d1c76f86d29673479c59c84910afa147429180e91e8e1b4c29c8fa18b1216b27a3d05f152d2ce62318f670c9e3c6c59c84132052080456c914696730c5c465857d0dbe147429c8b3896b7010c064808696731ae423184b90906405c90c90f921fa3b7c49a491b917a07b4231891b174a3b7c5dc47eb8afe1faa561cf23073526f62ea85f0922f036c48b492f8afa12e42d08483081a1faa465c6b90c8615f430f48bd83da103c0fe917d0d95123627e84ff23b90abe321849923fd07b60fe86b908c613ec2b8815303da187c3228643091a0abc4728a1320f22592157c48d03fa13ec2b881ed0d72187c320864502a6118c15788d1128e08042e48d0d11be095c180900311f50abe24681fd0ae207b435c861f0c86483486e864508c6232c1578f670c9e49748a342af83fa07b4246857102b21ae430f86450c86232c86e84630402311c2e4857109f61ae42318ac311be22f415748df86562ce42f448cb8ae21ae430f86430c8219144e18b6100ea42d45b0448d83fa15c40f686b90c3e190c90690dd02a6118c465848d0c7a24bc46f448d919607b40fe85710d72187c321920d21ba118c246892f1f41123623181fd09f615c435c861f0c8a1904321848d241a43747b3864f0cb641e492e8a0c891b1f842468a0a919707b40fe86b90ae2187c321920d0c82437432284fb02b2054c23189bd16b6232c497c68124b9232e31e88cb0b920804686863d04ae17a48018413125e23d25adc57109f61ae4231863d128222f44eb88f2937b07b40fe86b90ae2187c321920d0c82437432284fb02ae056423189d7137a22f45ad8f670c9e3d1c30d4b5b92e241e453a49bd8d72187c4eb863d0c86190432289bd1a1a095c8018b5b188e25ca5adca77215626524decb5b20f226f28fbc0e902d924be291856581d2417a0f6c1ed0eaa07f449781ed088644140a98463244247dc2b252218886441490cc63d166d47de2b8844309f6148c26f80e908c638c488290f8a393175410585f2925f07b40fe892f088613ec2b891599b3a1472497c1ed0eab19043aa46cf8baa083c2f941ed83fa13ec36791c903fa054c0f684fb0ae24564497921911a208048fb9028a43307f427d857103da45642319219160a41e44c6521983fa13ec2b8878103da45642318fbd137641e45ac51f78826153428e4fbd89f615c47de51c983fa054c0f684fb0ae245644e191c909be2cc40a9894709f615c47de8bb8a3932cc44a3878116c2464c5dc492f88c625948e484df11ca28fc5018a37125e06cc0b4816b01d209fc29191df882640a28e4c8e514061e045098a37232701d468b516d86da255a8acc1fd22da45628bec53923e545b627d91618d9614e48ef515983fa36742b884fb0a3a4556200914c8f0312e423e802b004a007c2a48780a0f301d4246c48d02da2ce620980e90a451f86505807512b907b60f691f703f918fe18b83bf073507b632281fd0ae21ae459c84fb02b2054c23187e120f2455459885c90c7e3d9c12b865b22fa2cdc81481ed082629b42918301210945562b884fb08c645548ac8fbd246e23ea8accbb9154234345f383a704ae07e491283d2a2ab1ae427d86df08c60c5c8aa825703da) (ReplayFast.packedGroup 6 0xbf22c9c21b06f21e2a286c0b309d5084677386ca81db084436280ed05ab0c44112c37910e9084616a8211044a28cc7998bc2844b0844112928317222ebc29d8fa0844b4a0c16a850d10e208947de8a1c8a1b0b54464927f15d60b54523896113fe3c3432a8a4121922d544ed421185aa08442868a2311922e72286c2110a1a03b44d8887d0b2608945d845938622194c7868f51163d143694182d511923ef450a421185aa143442c928f0422164c07642118c8e477421c87030be217542e9821125012166286885901da2d644488225062248645e24859a5060b544648a1709e249ca286c50d10b203b41888f5090b32bac286c50d08724774947864710b2136c38548599e6e17c2286d283135603b42868b4910da11a484d8225172514364d580ed0b1213c42868b25044a3bd442c450d935603b42c4909b08d21432592c4f11dea2da24d5c2d5250630d4464c3111355089618882252526190486c88c90be52bf6261847e93570dec6a448c9829e4012418c21b0be9164e44883110c8e053c11292930be217cc2198ef88a1b2c14864909f14f90846323928722b606740a782110f163d7c1b2802305d108461088ef91daa0ba60169275015a0f2c8ad42258226089419b42d586424144575815305d2414494188c9175a14342fd8b5523121b142ee8afd1356194c6d78b25130a298c41891990df2164c2c886790cfa0ec416a9228964b43fc786896c93572a544d78879163a0c045b88be68a1b2eb446482e90a1a26ac9418b2496df42442f84b438ca643fa4d5d283062e2d0c955900b175227cc4d54b439dbe16243dc846912d22d0a286c647251e14340a58439250a17c494386af25260e6c05683ca8a1b232417490510c8e0c5c947928321da2dbc2868f3790e24a4a286c6bf0be2397c20984ed1e6e14325b7d00b16dd43b62c48e912526157c2768e5e975b41445d690df8aae25ea7bcc2450c392eb636f90512476160446482e92506487c592cafd164a2eb4180923722ba2c625d6ca91174f16344b44b71a1fe432478f908d03f6198432f859321d92c965b78b072406411a57ecedf0f7216242348afd219229ba464c2e920a24a0c59288c916ab414435e85d125061adc36f83171cbe053c86f86e90daa0abc2828345191a1872592cb2525062d543dc8bad174e2c6c7bc89ac964b4a0c90f88c991921ee458d9237152523265b88b0f234a2a1a438c58d1d211f3e169867a8c6711042fa42e9a0a24a0c36f8153029618cc38191dd10e223243818b2507060ba45cd86530df20e7482742e98e0648ec17481751fc61be2174c6410e06193c32d868b172e0ba42e88743236518ce0a9905125061f3c43888c90c66487c59289a9162a27cc5cd50dfa12e10bc28246338c6621cc58a8a8d06020e9c87f8be72192423478f904707a6197c0c591428c6713c46828eeb24ce18cc91248c996d644a459f487196f62c945cc47cf82a6414436f86470b023f0c92488c924c6194c3e78b25246a2c523e7c6bf062e191c0a9928f0dbe16047e188c924c621c43e7900b13e620d459192932522425a3e7c6bf0f9e4a4c2f8841321be3cde29c8f36a4c7054c5cd8b2589e24a8a319c6332235232636f85810c8e3f0c0a98b99136e2c945e084f105a6157c464867ca493414436f85810c8e3f0c941899d16f62c244f98b7c90e3054c94788712526191c2f885f30866498a828c15301d927ce16986530cf91076261847c859f095c31d40ed81da0b3c51692831a9a2852167d28301da0b3c51089f3142628dc278905114910b3e0769283059e107494189f301da30d63dc9067140910767cb8a1c859f4a0c6a68a1681db27cc94d8c35169e2e749418b750a7626c45d782cf152e13bc180887f10f61774286850f20f61a4c209841d082a03b45d585cf220a1c445d887910ca618b433c42cf90fe21ec2ee86df062e402c5d5901509da143420991051762194c2d985ad0cfa19e40c58591018a0b3c914d2490c5943e611b861c986b30d487c922909e214ec7758b58a45314ec5e150f9986a437c2098fa10f722d64234922921f244145e24fa19f422f0a61ad28316fe30d45c8529ba5364a9a955d00b16314aa60f49268a54f3d0c9418d4d16d54a6e4f98d4d25354a9632090eea54716542af52a18c8217e294fc1c9253b0dfc0a4529b9ffe4a0c59f928316f611a4914863d16fa2de432090ef03f2473c775529989e23baa94bc6530cf115862348560a02b1adc2e89014a52b08742fc52938baa174c4f45291886642fc93185f2a51f1604323801f0102111c69b4b5596aa2e3a946c301067d4a2e5ce84f116fd42ee30290ba93e7054c21c89f2a51349b41cd5287a31649d693a89e8a4c7082c4f449f3a3ba4a0c26d870b0c8e4a142c08d37231207244f986c324c6016c1bf8177027d498e2c086471a6e4a1c040926313d14a1e0a78504a50b174c2f85283887a4962940c7e713d149fe2c48a28a4fb172c328863aa4f7187430b823b0cdd49e65118a09225228ca93bc4530c3549d60568270a4e7288c5048eeb146527ce1b489f2a4e302a4824526f9ffe26c2936c31d063e00b2935c1c7028134de69b84a8a4d30adc1384f73843a17d207bc0f71ee606e2933ca8d1dd629ca932c443080211f2931c6b70dbe0c742ea86b2a4c311a484d47818afe1e0292fd1670abd)) (q (ReplayFast.packedGroup 6 0x5e43658a4880f311d42b38317062201e477c8541143a2a1c85589a2917b072420c44759e8611d2394c5c9117911d60bc84750b92159c18b872912f2054c90389b08e5311d403c857f0b92159c17f86b1117911d62b3831102f23ffc23a45678ace1ca40a98b4b17311ca62b38b7102a61ca44d484f70b2a3bd459289908e533e845c18b710afe1ca436550058bae447a7f1d1df0a493e860bc856702a62e745c19241170605e42b38b710afe26ec10085951f420db48ea88de9f431a8c48c4b718ace2e0c03c815316e23be27a8c5d921f12dc629e899d16d616545b84ef98d9601e25c1c56717063be40a98b2524f12e0e77c811706660dcc5c18ef9022e0ccc19b814b0afe053c36585390a3e3d1e27e82e89df3159c1128a17170614f43658b829ccb3b9461ac4310a452e0e2b38179146e01e408b837906652dc61008b708e5314e4100832d205203a43944ac38ca62b0a538c36714531c1c9254a0986da09422b3cf430acd25261008919865a0c9c074868f21da148a2b3cfff0acd1ca620985248acf05e40a9858d044a28b44d882010b3a159c03c857f01da042c1b68e651ffa0e741cd88df03d21a8c113804d0a45159e112856702f2054c48d456782f211d60a98a2c85d3082410c836105d111b6104821900591086360823d0bae114c30e436b87960b24162861a80f301e40bc80ed17720b560a98fff174901e60bc82d500f226ec51b836b04020c5c5f38aa086d70dac0bc807905aa28dc5e185c902a64a2c88d900b15422efc80186c11e4645aa1b5c17900f226ec16a8a37040222445e18b8302ca2ca40a9836b20b644bc5f38aa1201640a42108ef904ae48041cd83bf142901e65c1807902f2054c3dc89b080f32e0c16a807905fe11d40bc8a490b92054c7f88a2c88330dfc7ae407992322e0c16a817902a63d1c0bc81650832400c12b846d186a01e2236c7b9145910662e4817902ca159c1008c3500f2095c5148a97060225241954079840240a421084190b92343431d8fbf0506197c05f80790e521e1c3dc846c8acf05e42b3491982f2054c937815302f22e0c16a891905fe0c5c5388a0909e2300a48cc1791706054c48c8f478f722eba48cc17917060b540a98c35201605943dc8a2d163e080448c90290842426477cc2011f7e3b74141862f017e01e47f28790986b419c897820114592e0e0bc8b7f02a63ffc5ba4b4d9a9a2dda593c33f07a608a48634aff9dea2d82456c62511592b0e31489b894e33d1c5244a09923628b24dcd05b0cf609ec5aa497b8226086419b45679ffe28b228ac20120520dde285832c86d72f0c5ce89bb0ace2d62157d213169d05e60bc851501da0abc1b58a7116ed0dae0a981790a2a03b4157836b15322ed45ca84f106ee28bc180907b227e2eca1bbc1790a2a03b45ca82af0e060c441bb833302e23f8c8f642af82f2145407682af16a22ed44bd9129172925ee0bc851501da25ec5bb857f15fd25ee0bc851501da0abc5a88bb502a64a645ca42af8a2a03b40bc86df0b022eb45db8bb522fa05e428a80ed15322c8436f8581175a2edc5a18bb482f314540bc89b71e6628cc100815317322f9c54e82af073a47b246fc317158645120bcc1530a2a25ec1b58b2702f2237c2e484f70b2a3bd45c18a0891bf172451189a9151a080418088df0afe26e43494179964e25ec38186b501da0c441bb833302f205c485483f505ee1932593c51502a625ec1b58f330b022c9c5a5c4f725452c9e2e48a2313522a3410088df86021a4c46f89b989de2daa4bdc1530a2a3ccc4dc8b27062e0abc1ce900b23da288c4d48b4b1df22e5c100912f12f6152c5b54b278a2a3ccc0a985c91ea22c9c4d491ab12dd2c9e28a81531e6626e42e48f51164e080461a8be7225229ca593cfa1144526e628a8f3302a616044dc82af073a160436f8bad23da3be24dcc6df175a2c9c5a689b9168625ba5a6cb4d23c630d27d0d1ab13a92c9e58a91e3164d3d4658a89f9240e299277cc7bd173530d651190ab15192d3654f90ab14692c1e8558a8095ff13ec61a48df8602446c27688de94e315fc5384781840231c228ac5150b1a1c0c37d839d0f0129c681286a3186926b629d9212935716045d647818706413a28ac15301da3e8428a8781135616344d69067219241447fe49ad8df60e741d382af14e926ae2c686fb073a0e9c1578a8e8f032cb45819067162d14567ff8f33135a03b47d0815315fe14542c686fb073a0e9c157896c8a2b29c477c86ff0b1a432428a91db152514564d58b070afe1e0428a8c34935744bc100853b13552c1e8ed8a7e94e32d342c686ff219223545384aff93ee2bfc58e8b1b130a08042c68969225e2c64583854b12f5159e2348566935b3ffc4d64a298b1247541cd49ad82a63ccc7a889ad1e1a194c51482010b1a2f9c802514386f61b62828c39d055e2a927d0c6df0b022eb40a98fa120a23ffc77cc58d21923be454a50ed882617a24d6c58d233226b2828cfff0b1a4324802cffd0dee0e7432982af15253e867a88fff16393d462c68fff23322c6a79bc3a715493be68ea82ae9dab194c5aa4c3582164762601c5c90d252eb63218fc296e3473c2af4b558b9218ea592c43724b128562669180940f017c60149ab944a484c5034961991a115a464c41321b103b60a980ec90fb40fc42cc0d1016a) (q (ReplayFast.packedGroup 6 0x16c784813e9c6f15344364d8b86d6362c02d858d0282375e0d385b09b1702bc05585a506d6017402d8d8b0b1a375c74892b51d1a393c75f81371cba03040c3872f1ff9362e41a8e5b10be02bc05585a51d263a44074810b1c6e3a4405780ab0b4a0dac09b836921d2362c72e4e5b9d220dac7a187f89c6f417c40b4d8b86d602bc055805f00b616342d28e370a5a396a616c57f1b1522462bf810b229122162a68faa90bf3d0c1b548358b1a0daa404c43d21b11f9e1bf814686d7217c442836b185a20221b5c85f110a1f9c05780ab00be017430d864f0b4a0dac19e883486d7217c442805f06761f9c75c8891015e02ac2d286cb0a5614b48668ecb06fe0daa41ac7e711020dfc87f88349103017c02e8e790a6639fa42fceb911221b2475c88910c4a22042fd86cb004a14e442f843d21491f9e3f385391e0930b602f805d00b60db489e47e79d722244616837f06da0de440487e706023c1442f90571d72224405580a300be017402d814103ae15fc28f8f950d461ab444082590c3a2212782ceb90d962242616ceb91122016c616885f1c8130b602d814501d2051c088810b0fce3c14616805d00b60d4c1ef82529d73436c748805f0a6614ac1c285571d71436e74880ad0156016c86d88092582155c5758835079614a41d38e46a5830e1402f805b1c7d4afe184839f067d4af65aa81f904ae0a6295dc6450e0e0bc434552b981120a7a95bc43d212d4ad642f886d0a762242632c08518c94ace324889a903b191c40e407b817e01ea453c701114d1b3e32486ce9fa715c47e94d838dbe360a7d4c0551f513f1e3848fc699b3062466c4b3996720f6270ac27d1c294ac6177821304a94abe10b90eea55b17c48e49090a557033c7f650bf8a9244aa42ac54910a93dce18d83190d8242fc2e8842121223dcc88f42e1853e0a741708276a54f02c4059866ea5473afc2998eb8a53704941ac52938ba610d42f8529187421be2945c353048617cc35786a106ad4a1e807813e8c231844359528586da0952940c6c10c3949fe32086b724df49bc03c52798cce09da93ad00f028949ce1879016a4df1b7c7c9526b8216422a933c27b07a5498e21a84fd0a45492e13d84a2a4930e848f452418c8217ca91dc2b704e509be15b826ea46b07a413a522986220cca912c25f1a7545f6200802c9ef745f44b24d838056009c36e81631ef602cc6c180a0a43316542c68b9ca4073f7c56e520183fa10424dbc0a5136d47761aa813506b9476e0848144a3b30b2433951d584be0a1a8e7ca630b1229928d9c4f709de2dd2881c6c1223e1aca06fc0df220546a62c68ae6a34b00cc7db518b96260e8456a518186b2038c359517d93e2097c5244101820200b28b5c313062a00b288fc319223d2fd60238bf4a2bb068c0a3511f863600b2881cac5075a29b25b5c58d16d543e6535865b14d143b657c865b15e9431e8c58276a15b1be485686f69f2715ec7c950ada1fe0e84529858914a1426608483389fc71ac41aa4f478a82293a5b5c59516d52ae655c83ad14c1037e1d383a114b9037606e80df0d6539962bf91030a3d36460e391a8995f065c1e44c658b0232ba2dfc5750ad9135e1d08906899f0edc632449f8032009402f844b08c10dee698915a855f1b2c15742e98c4a18a452142af80f20abc0a9837b039601e4382857b0b86052c26b85a6855f127c0a98a0f055e364418b84cf02a6127c174837b00f215ec73285bf1fc60ba424f84cf1b220c5c0a98e650b7e214a267c2af06f6133a732ca4b145a48645094d9180f20abc1bd84cf039601e42bd810b0a4a060c807926b2091133e6c880790af6042c29284a10305127e03c82af0e0215ec36f91d106f6193424f81530296133a4bdc0a7014a0f2a340c9c7040229122dfc201169626c224fc57b093e05c42e1437b80f2152415742e9855e0c4408b833306e60abc2df8311022e0ccc1b086df00f215ec35c87050de60c4408b833702960ccc0a7837b048a0ba427e852308060ffc36186810c3516fe18882af022e0ccc1b08e651e8e01e41888117066e052c2bd85bf12f6060c02282090116029c1e5827122b53d1e1888117066e01e40a58333029e3d1c8954e6580f21ae42bd86df0de619344bdc311022e0cdc0a58333029e01e42bd897b1cca00941744e6584123994236449f893e1492828c0790e120744583504f86e63d724edd0c913b53fc615d83ca855f1b2c1574fa188da0cc277cc0c11f6d36460e58078970727341008a4a96e3484c5b34b07876a42b2157c9b9160e2dc40a98b4b055d2dc60a98b4b16e92c1e03c857b0dbe474432684e500f1283e5a58bae91131af444444cf899e169a4dcc4d900f126de05485a693530e9c81348898e021544793472984ae2d522b3c6230ca226e2270c4e1099e02da0bcc57f0a3d03b6114811d068501e603c80ed02f2054c5a58b948a2b172c31d4475882611820bccf4302f10b568cc8bce82f301e40bc80ed05a901e603c8567062211d451989b7062e222223ac5670d6211d42bf8d910d9605e403c8567062228dc35884750afe26ec17f872888eb11d477c80790ace0c5c0a98515133a26a42788a0e8a2b145458344758b9201e42b3831105fe285c0a98ff1144501e62b386b100f215fc6c886cb16e211d40bc89cb00f215fc2b386b112912dc623a85670622) (ReplayFast.packedGroup 6 0x45be324916ea6730bbc3454ef78c963bda99bc3a10f794cd62e58dc4a667172c3288dc584be18ea6ddc1f9052d36e62ab91ea9b6b36e46e28db504f636ea6e2c27d04fe3712998c6410d1544ee352913aa65f377c2f18dea9b970eb437d4dc3847a187435783549b7336e46e182811b953d7e3238f5ea3df08f417791eea65b084c84c51098c8a3f0a40ec57d0886442440e519b853a0a7c8cd8f52a21700a4280910b0ad94cae0e4810b1ff14ca6994826b25114ca60ac802ca2bf1924224915ea64f0a740648088a64b1754107881ca647084c14c4307860e03ac194532185d228e43138a3ca63f15a4785531d9af61862117c1db045d4c6e3478326a63307442e1531785ca0fba98ac1db26270a941164fcf9f9e019a988c49908954c3e2308cfd8196128467e530d88b23612985c1d508314c2649f80f116fd4c1e35b86b50d722e1c5c9862317194c160138240964f0c041d38be703f22c9a981c1f91fbd4c0635b86b92602189c3148b80a6031adc35c8b8525ff18945c552fd927a150449452fb85ce08e412952f98a5a14ac6c752f78d820d7297ac37314513e0e1658f8299271ae46494221844243ba979c21725e319242f952ef8afa110c28e52ed860a0ca24f5c95f13d6097c52052eb87a20a9c1ad52e98056008c00e9288a5934b2408f52e78d721b742b886f2a5cb152429240f781aa061c07b52e38ade15ec0ae52e18de20a6a95ec57f25794b7e025851ca5bb194c31d52af8c924aba96dc6470bf14b6624b80431f714b5e2bf852298f70d8463d52d585864aaa7f1c6a31fc52b0656083ad14d1454625a9150a1ab00dc1fd848721aa02ec7db52d3858609da968c367259f08f412652cd8afa14923b8c2c90cdd06ee0dd874d0ee101de0188076a2ab12448aa49b7936e02da965c27d05460b62964c28d05b14b0e301871aa4e70ff4256844ea3831c242bb85490292170c0a0851f06d2068c857510b833e056a83bc7730f413abe73c833d1d5d3e8e32485f0932b2ecc5c0854117911e0e260840708ad00463c1844f002200543bf49938c823e8a02bc05500ae0d0a3acd10b0eb126463748298931f191414c47358cae1cd24bec111067124761b3835506b2094c1dd82f518ed1f560618dd91f6d1f2e3ea899b0d961f544cd853d131e14fc4c885770a721f2c27289990c52189c4c989950ba210f47ca85f51e42043c48e47d5870a1f5438089910dfe26643758fbd131e152c59986d9132a1a8c311851d087a264a202c379080924868b5802d01fa0cca456cee51159236e1bc8330915b04442a68520880b190410d91c91df617cc19a8405009603f4016425b8d7649ca12cc90f04b622b446d8259127e25f4490893c92fb0e0449cc2f704a9248649c86550702430483b88f10d4a1be41ce83ad12020e6c3bb825084b3236c49c825b04b2470449e42598c82096449b48db84b622b448789210c8a0bdc32088c7126e236c12a4921921e096c456893d227e24fc4be89370ba217d421e8d4d124125f649f86290d9224fa456c90f03f24b2c49b88ad127244fc49f897d1f0a24f24bec6e906d6191417b88c711b625f41f748db86ce0dcc47890ab11b525f617b92c31eb922b6638893d259a22b449f897d243e4b2446d52cd8702096449f52cb8dd21924105821b11b64b2c180830311e224041b383b5200649a41f752cb8436488c46d497da09e41dc4be86a502720cca961c19709aa033c05b82c504a54af6772851ca3e3095c251513d83860ef41f6425b84b6243a733c21b2199096e12d88c7227a47c449e8e67127e1b248e08629127243bc49b4e67a27e0e0483b89390d4a1a8478c85f311b624dc10086231ccd47c689e91f1126e0bdc383825b118e1a2c32784bf257a24ea8f8c2f70e0e4a9434584bf0ce60b1c8f8513d83f24b0c49c92cb127a1c1c17b913d127e096449b868b0436193c46d86f9073a0c9c18083ef06ce23c289ec2f722794b2e961893903f2470449f92cb18e224da965c1f90436236c86092c997ce23c2961d13f127e1b2436592c3127a18a449b9097087a14f449052c386d61c1c17b868b0c9e199c37c839d25854b1e1b392c5847a094a961c3f303264aaa95ec36b09d230742678b5504be240260ec2f70e0e307212dc36b05d64af449b825b040e085489e893f0d9209643148939127a1c1c345866509b613a4044829b24f2133c60e513d86d644fc1c0870312720fbc1fa839d032e241c49e868b05924aaa12dc2eb0532096c89e893e84b70bac14c829f257a24dc1b586c90d9609643148539127224f47d18665058613a405b825b049e4b063098460a57b0bac10b8299227a24fc36485f30ba224e4313893d1f4613543ab513da27e0e0486091398eee0932888c36903920fb286dc35f1e7943361af8c7a9f07172495e85e69eef0bc4794c70707e53c1624b8f289d7f016c070802c9d730a9489c4e9384d201e2746c193019e3ed272ec19302b5396e0cb8f829c9f0afc05b4c73890e31ca71bc5ab0316445a6c5c0e1219d2206044801f08f90f8e1f186f290e3017412848359e86212a3a0c0c10e8200cc7bb45359b1636746c580af015616941b5805d00b621c409d88351d2214d440b90d106a514d609d85391c6e3ff429a833d110121c61b58e4f10e216341bf884b2192444229ac4ef0a69393e6c5853906d6)))) (q (q (ReplayFast.packedGroup 6 0x37cc0738ded0a5a37c42db8c131e1637bc2ac879c9827130c98f4c11890637cc30880e71bda03846ed8055040a00840088cef097a37740c3852d1be216d42cf85691bde01bc3cb8c0f8e3a4c8a308c021002202e47b744c7872e325a1d9c029004e01b40378de3076637ba241c0e11bb6039c2998dec8767131413b81590905039e6098c110c220ecc6f080e501ce18321d9cdb30c2217ec263833b01c2376c19e83b31bd2379c04781871bba0f741e183db9bc64e0c7eb43b381c2376c263833d1bd2081430885fb0766303c19d80111bce305c6f283db0795305e6d983b30c2217ec10293a318fe368a607c2bb058237946f193a321f50ece6d983b3012601a21d9c4ab01c2376c263845d1be237d42958df30c1237941d980cf02810ece39287730e3a3e3c04984ab0c22131c0108011016e303c6f08613058a393c6fb8de91bc630241cf83b2981f18442fd84c701c2376c0108011067a3f5c6f490211bc518260708ddb0042004430446118052303a304cc5d01a237a46bd833d1bc1131e25d86091e221c8c6d984c71bca4e8c034460981c2376c01480111826304460b8de9188a02740c38ddd01ca039c22b8609019e18446fb4c4581c2376c0698122982f03846ed80d3031a048a263c0e11bb6034c26382bd05720aec15b8df71bc237a46f18df50c0208cc7b487451941131e008874287670ecc6f284c70eeb31146f044c781c2376c19e818d040a31246d943b381c2376c0c6806d00aa08140148fed1bde3d946f0833d098e305c3ba8fcd076633ac25783cf1bba37cc3af81511df93d967b284c7898e13246f986f51bed3d966088c1301ca039c3068f649fdb039c0728029182630442608fed1bc2183422b4fed898203846ed818d00da01541028029067a305c7e693870b2e37ca60bcfaf182e08ca115c33d04553d9601484568c2b4cbc6fa46118ef237d2306c60d0c2a1aca305c0cf1bb908167b282051bee0aa49644205897e3d941508021004e004405b860b04ee378c1518de50c2208149c8461185f219b2305c2a100423d94014801b182630449368fed0ce6182c3084fed9eca0a8400880e30a06376c33986131bda14cc2d38df29ecb37840108761856637dc00884bf1ec9063e0c7818b1bb610a69c68ddc85570af47f640098ec23e3c3c2871d089e002403340119b6637d400880c1270900469d290b11bc206141558ded0c06004415893a11bd10aae1558def00de42c46f093a91be64e9422e8df100d2342481d8de9034214ac6ed42aba16237849d2818508b237ac03480370e3e1c943a9878d265e37dc9b082ab054a378c6f2842919794d868588de1030a066c0ce93a6a65f0acc9b044298bf611646f5845d1be2483478d8485275607a4997862d0a7a10a29d5c0b102ae09da9d2c093275237cc2598ded274a3eca9d4d0b11bc206140d181a51bb61cbc6f453a79aae37a29d2cf8f013e42c46f093a50bf608c40cd8ddb067a37a40d28df30a5611746f853a5812642c46f08185274e37a49d28df303461cbc6ed53a7834a37cc9d2c4af0f0637ba9d1c0c31b654e860d081a51186376a604c2a918114e7e0618068a1630674858938583263772964cc451bc942c662280b11bca36cc6f483d1054e03048ca8ddf259209e413d90b11bc531161238de6981319dc16e477980be02dc81082a1058a0aec6f18de11bca0784604822d0ec21de46228635270a37ba878c1a521e14e7630984c908ad4e6e0688de4a73306840945397858e13243364c098c0618046f68c091bed08166d981dd03f2184c6f68df50bf602e405480351f6e33dc38f8def01a21c646f2827b040a4cbc200849108f94e562d481bc9eeb3dd47db539387b61e6a9c8cde7048a377a9c7c38702ca056a9c5c189054e1e5a156c06d055a3f3280dd38b20364e360988de6a71704d46f3533f9eea08c27b2c2a5055637947b28de2a1e312fc878501b824a049c99f44038806406a9c4c6031be90b6e13d82daa1f701b487d53878ad23c6a9b0c60118fe4d829c2c4c100be18048108de31fae3e3c38e920d092237ac6738db298ff000c0078c7ea7073e3c7d953818b721692991c0691b65355e6ab8ddaa32b09146f341bb8e620f440c481ba80fb01f40c14ac18c8a0bbc9914abfa32a2cc252aca5514ce0eb455f4a55874e0e8452a4a5795820e9c1d08a56a6ff19ac12a537d81be3d1e9be83a114a60e9c7a3537d9572150455eca65075a2af20dbc0c1036d4dee5f783d117ed4de62a080f1121d4dde589891501e2280a9bac983130e15044c6537387f240429b8d12717914dbe06a8fa8a6db05f49b3536b9b62364c3028d06a6d30134225479981761e629b3c04302354c4602386b70d724c429b2c04b02354c462009310a6c71bbc35c869b0ada2dac6ad475b8d6e1ae400e875aa6c30acc6d152f999164be46c64d95a6c218043018d94a6c3342c2ff8cfaa6bf125c906535d833e07f29adc19d073507160e285c294a70e841d38a52a6b303940ad47f58dfe1fd29abc46d066941662e5905892730dfc49c5355874247b29a9d17304a14d462ef8692a67f4cfc0a4534f88721d529a6c43925b5475603a91d4a6970d8c1878d48a69303a48c7534788b2185a9a2c36d268708f412853418c8210f42fc519d80ea467299fc36d0252050299ec43d19914cee2bb85451f29) (q (ReplayFast.packedGroup 6 0x33c0738df2801b0c4419b4003831e000a002c0cf0049000e00680031bc2003c0478de500ca376c01280b91b66014c7cd802f000a00dc01a8fa91bd6377c19d8232801f01b42638de2800700340328ddb1b66003c1e780030e46048c3a68ddd030e05b40db4003804a02e46d98fb7031e000c04a412387ba379a007c00d00ca376c012800f024602520c7c02500ca376c091c1870c15025601280b91b66014c3cb8fb2801f01946ed8025017236cc03680951bc64454624400d80ca376c01280b91b6637a40c681e12592009405c8db300ca376c6f4818d03c200340328ddb1bd206346d98053004a02e400787970e3a048c6f5818f005e00d46ef823383ce009405380a31b66038412085fb005a45f41ff8def15e237b20c7c0651bb637a40c68db300a6009405c800f1f35048e6d98037031d003e6f480651bb6000c00781231bbe063c38e8f8f045646546f0418f804a02e47db8db2824700946f4860b1b6601bc6f7800300ca376c0c68025017203841e88ca3023e059439190cf0e9a37cc2c681bc801b00346f4409d8b6e304a006c02527360274006833b00ca376c0c680251b66038400880cf1bba0f440918ce30e8a059431b834a813b0cec0328ddb031a009405c8db300a61e5c3a380651bb6063401280b91b66014c0708011019e03446ee8de507a233649c781b6811f0344012c09d004a37b402f808f031e37841528db32746014c00884bb046602dc1618de300da0aac7e68d0919ce11646f542ab846600946f6805f0976004405b82c91bd212ec0088191031237cc9c08ddc846737dc0128ded09760274047818f1bc236cc9d18011076618546fa876f0ef230241d58de8813b00946f6805f011e063c6f082a51b664e8c00884ab00ca0aac6f490211bc602746fb84591bd600dc7db871d1bea3e3c3008fd6813b02746f9808f031e378415293a31b6601941558de9004a37b402f8c42813b023c0c78de1054a4e8c6d98065055637a40128ded00be004425b84af1bee37bc1648fb480cb03840088232804b03840088065013a0094119d01b025101966d9808f2746063c6f082a527121c6a012c08f031e37841528db3274600446ed80250bf601946fb84bf0e3612cc6f9938101cd01966d9808f031e378415293a322a10096047818f1bc20a946d993a300a600946fb8605096a073c03240259bb6023c0c78de1054a36cc9d180111bea180c0e78eb915e21e8c6f78df301ce0f6c96a8cc1004a136c20e418f831e0afc6f182c71bee023c9d18db31bea19dc8ca8ddf17fe08c431a876f1bde34248aa8ce71bd5063e02e80111f6a37bc119818f1bd908ce02e80110e41063e02e8011031e3dbc6f9418f80ba37d40478db3002202dc25f8df70bfe0aa40c78af084630a8c16d408f811e3792117c2430539023e6fa8775011e004430086031bee37b415e8a06811f36cc047805b00ba017c6ed82311bc237b4119822f10220cf46f48de70492377c01a8fb70e3a0f0c2148df6845f023c6d9805d1bc2016c118833b045e377c1248de6846736cc047805f00ba378402d8231227608cc19d86c106b209246ef822f845e00d47ba42339bce023c119805f00ba186c6f6805b1bb610a69c988c2846736cc02e8de100b608c46f482b10555023e3ba84291bee00441198f53016e378c0478fd71f1e303a119c2b31b66004405a84ab04661c6c3a18dec846736cc119823088530044102434b82b60e1c67541f183e20d2c12043c39f1e3e2485b801520210ece9d18bf88557376c0c68d56846703042144231a7463794008808f0e8637b40608ddd1bb614b46f8813d1bcd023e6d980c11bba4e346ed93a31bca0ae46f082bb1bd20cf415e8df70c020adc6f18fd71f1e1c743ae8f11011e048c0028066813f062c81e40939b66024c22c8deb006e3edc391874d013a027c22e8df100be004425b84af1bee37bc1028de5046246546f0825304660b246f48d57026237742d583d1037908ce008805f095e37bc50a920c8463101c02f8205273a093a102c0d1055507863978de081cf12ac00885a5023a4432070c02901ce37b407084ab096612b46f98def0ad211ec26c90e481c330446f084831be6039c6f680e11bb600442968df103c24e8c3088de5016a16d430482bd056e167c6fb8de30c0a08cc3c4879c83c3039c6f680e11bb614b46f884831be600840f081871bba33bc05a872a83c330446f080e71bda0ecc6f4820505760b041648de51bc637dc03681e1217508164db8c111bc208c419d83b31bd2039c6f69389182237840708ddb00aa081401390fb0efe378c0ed83971e4a0f0c6ef902f04f20f3c7ac8de48463039c6f68c11046237821d9c0e71bda03846ed8c111bc20cf4118c231182e37dc1d99389040a30445ef8de0982f08c46088de101ce37b4102860517be26de2418df3004200440378def098615a44db4231890637cc00880b5046201bc6f785690b4d08c66088de101c2376c02a82051f9a3ebc1188df705862f6c6f1423181ce37b41028605046130462418df318220afc6f182c71bee01b410282b91bca4e8c0708ddb00aa0b146f4818d0e7611ac3ce87970e8e02d40088c171bba0f440c693950b3d1e760738ded0ab215a43ce8dee982f304415f8de300da081415c8de5274603846ed8055058a37a40c6873b08d60b1c6fb80b50906) (ReplayFast.packedGroup 6 0x3abc722482d9fce14d22a8ce91108a20d441e8551015a028c02e882d04a607e417e821718e220e241ace91108a154405680a300ba20b412982fd255e084c41c88351f0a212a41ac8890a6920b64388551906a20b488385510d96212a729c5331ca5391e7648e468aa319d405780ad00be01744448551107a19c432a8ed11d1e180c76c482d905a0e14425482da20e14e402f853d105a1b243148461087a20e2883c8451d23139441ac36b0b1a3a4441a48ad8a9a1aaa3b7c37f0edd1aae08883750d56214602d81448d5721443588375220e22b2160c2c10d55376e0d38418915b376c490842d1159441e18988509fd7191c8834f27887a152c79386e90dd63faa36bc6bf0dad46f62bf85249ed71a84351854b1ed546e629f853d1339465664b8298944716342ca8a22a3032e942c48bb8a2fb15142bb85249d9b3b942914ecb8836123a764cecb0a6614ac7644ecb9d9614b4766509b97722f3c5e6909b1749219e2298866a29f3354290425b84b60d8a89ecc970535140e36e86b3081b140c280802c84b7103412d5125832e075a88ec37507d944667738bc50a762e4a88acfb7187600cc001510d898a11f2885c19d072a4d62000c2a5018600043ea4dd98186376467350fb8c420fd40e9807c98db1ae463650e183fa37d286cc907138d434e4e389cd0c46270a867c195025142ee0198ef89f9b01b41518fcc9c1701b40358e0a9f3719247cd86cf212142c635884fd09fe11b46cb50698a5214ac722503d8d4a1abc30c503b8a9a312281ac4fb2067152456b912aa06308d4128502f8a9a0b6a6ddc0711b75406e0fc91ee9fdf085c17792a119fa0a7a7f6c67707a53e6e7cd85f09f8f00a400f811a9f6700640108fb29f373c3c11185f8878f3e6c1e34fb3823605127d7c207042a00b27cdc3a1075a23a2567cad30c4e2b3a7c0c0c1221d2dbe357831b16dd3dd6586865b161d3dbe5df896917853db610b92a09ed30e847f946ab8d4a1a7435586b122393d9635786a50d561ac48218c9725a61862072c0e502c1335607f810f005931262b88cd48e8b033c62442b1806e1d12115c2b104553d6e23b910a9e5302fc9654f1183aa4702157c5dd055d3c2e25690e09bb715346ed48558e122152675c70919d53c1e32591bc8e571c1c3954f058c264e5a012c0d1004930d62be8c349ddb0de49964edba6024c1a75cc2f1131d396e15d8e5a9ccb12e47824e4f898a45926fbc369227937d62b88f068c6f05f431b471b82e21c6a6f9c19b1eb51a7e34f86a70cd2187426486dd1e361dc40504df1863646026f7c5491f8d37b60858e649bd7030c67b4de58c9248aa246c31909191ce69bf825283d701240f5435186a2323203bc27d00ed063602a818d0e71378e02d819b1dd1329e0ce902094930b0c6984a47822a040c8024a41994e314a519c53d1e391fbe3f78deb149127fe3228c9293b7260403c46d78a9e1b5a4c0c64b13011fbe3f78a330b1a378c4ff8a410dfe23544ed4a41948e378c52089fe9bc71fbc5198de30fde28cc2c68de49bd71fbc7a18a3297f32fe495d4dcb8b1a372a6f4c6b720d1379e0f492d29bcb1fbc2d68a329bc714fc5758a4894831fbc51988af1ffa29048928f809bc30dc44ab4ddf89f622426eec5570fe9376e087843f0a4136ce11f81f68fdf1fbc66c8a489b471c247f78f7c9aaf10b428e4a3b8a9230b23f7c4e50d92291c31487ef147534961b38f7c99d715ec98c4ce38d7a3c9a66cc555070a1b6a66acfd322aa3c1a660c6b71db531fe0618f9a989312fc03e4a1d8aaa1fd23f7c6cb0fde14f450e843d2676418408780ff1dca18461058610988b0b1c12948558aee2152304c6b90c11305e32482eb24110d2e383834a982726dc3bb839a982303c40b44c0f98122f5432d8bd69813194c32a8bd286c70d8c490810d1e792ffe03a828897f312fc5148f5d019e01f25efc57d0a392bc6181832a940f0f1475949b7858a0902461c19d0795204e121868a9023171c83647a3821205223b7c1d30edd1e7637d86cb0f1316ac1ea477fa636179a3bcc65b0a291dd6047861885f70bec794476f85ea0fd23b0c1870371056e37f9338818f056c0b0819f0ad9003e258800e811b031c046475d8e1242a23a3c5e300ce434c21347459c6e349477c472f86f215dc088851f0d6213f427f93568e571914973472181b6057238dc0db0326057231bc0c70c67010c044436586ca3cf230ac3792131184678785f48c17190c3828eec8c131c14409459f8c8a08548e644c7a55a472478790912529130e0938317237112ae2229118893317443194335861e0d8c0868334890701240a2447b842631ea237cf2325ed10a602e82c719a9107625c8f6c87bb130c81843db8dd20fba1e1c58d172d0ece2c68b9a86970bc41f742db886e4b32155c43d0a421ab486c423386f24ac20f0c41308c631920dbc57f0a3e117c96b418f834a1692091c21f02320cda073c64b00f1038637586e90952025606580868127486437b408f8d5e1a841aa407d859240ca032c16725d5009615e868505f9004624b914f1f71003e1fd846e800b12648244003801e37840028003004a0384008808f1bca0a8c1538de31bd207bc1cb90351e4a058c2ba807c801f000c01280a30ec1000e001800f1bda01946ed8025019e039c0498df2801f01946ed80250966))) (q (ReplayFast.packedGroup 6 0xda496282e5047a3732504ca091e862edc3138bb31bde255e1da836712ad37be3138bb306da2c8411e86c108420c5c4ab8359073a04941288889204e26ca504ca091e862edc3138bb29b2f3d0c5db4a09847a1b042108f4315be2824517830f06c20d6419a8d969b9f0c3c86d8d9101b20d626e6c6c10c324a0422a866e9b2f365c6dfc1250059368e09380b69b2f08d41048250866b086419a4d9188da43326bbce4d1e2d28267ef81f914113516378851c99df104c8064cd586fe217a267c4cf1041310e1bf8c42994f0c441b988648f4b0dfc3d24c87873a069c7bb4c7f83aa3b8262ec3d5034e3cd42e14c438e1241d2064c6530191217e0e8885f19d52fe6821827497bf0dfc4284b6f873a3072397c5490e5d2bc6255802c85db0b7c17680b6948f029c7804a15841a14d24f4c237217124860a48145037e04a204dc2f5013522e61bf8f7c8017002c766488d80162232281c00b0a051036005840c84b7002c12d48ab8016453a450c00b21f507ae00581ea9137002c858488980163eba438c00b19a921b60058f9a90d3002c5b748638016291a3a2c00b0e8921860058ca686c7002c1b1485f8016368a428c00b17f1025e00580968e5f002c39743dd80160f72425c00b20090bee00582fa908b002c7da44038016100a102c00b040901f6005807c907b002c99448358016440a416c00b1e1d026e005809a9053002c95e482180164a2240bc00b255520560058e8c880b002c202480d80162482263c00b098d200e0058d908ff3002c4f444cf8016133a3f9c00b22d5138600584e08fd3002c88f47e580162852236c00b08d91f7e0058f5e8fb7002c84847c5801642723dfc00b1ea51eae00590208f4b002c6f742f380160bca0e0c00b03811dfe0058cee8dcb002c62146ab8016317233dc00b1041184600586e4816f002c05b458b80163ba2016c00b005914d60058ee4893f1aec305449d86220de4432437d81e23cfa0adc2571a750406100877e81e7192c042829c81933e0c33d40ab8c8a056a02fc0c905f9017607e805b80163e82028c00b0c21008e2188bde8043002c0898100801701440058381105a002a00cc3f90845002e010858b00a20bac3ed837f00ba0944005821b0ff207e4165828304ae0064074832b15e20c044149003102d0066028837f00ba0944005821b109614d2005c0210b16014417b88b905d60dfc02e825103f2017c00c80231142089c005853901e621b4277850f01d231c4199913b1155002e00c805106fe0174128858b05d6008c11386bb00b6002a010c58b00a2016c6ce802101561aec005c3750d56051c028800b00be118424f849d190d02ae010858b00a2017400c802305d60dfc113825080433674055805100b6008400c837f0fce21440e4837d023502ae028805d06ea02aa3afc3750b1f1c24837458b80a201743df45518e123f6228dc1171b2e1ac428f45178cb62d521d1c5711f4d0dae1098d968147045c8de405180a20db405140af9d923922051c0a303f20e8c1b5805106f202bc2c7836b0746028c28b8051070a0de40fc805f0a9a1184209851b17ce1fe228dcbe70fe640ac3f4451780a20de40fc80af06fb017c28b40af97ce1f92051c3a300a2017402d80210032028c2c78551015e0de412791130c92226c21e837d023635dc36545178a9a4202057c5510b1e0e8c1b58051070a145c434886110da18a4057451780a20de41c2805b0a9a050407485170d92162a28bc0e900be118428d85170ebe1fcc4eb88b88ebf417c3fc86290fd10df602d8021003221b42ab837d023605022a8c1a70aa2017484a824e815f1b2443640a38b1e028c87983a300a202bc1c2886c815f016c2a6810b0282069c1ec855081470e8c05780a300b61e943af88690d9218a43138861255e218a3d2c051222643da3afc54d02162c940a081cb09d516be042864b053d163e272805106f214d21d1c05106f20dac1d1853500a20e1402d8553039605040748d4d0b17417c3fc43a39a9a0dac2c587c500a20de48ba87f886d70dac2a9805100be0e8c3d5858b102e139440a84610d9218a44068379087a1f7c8bc88028b170e1402843a380a20e8c1b5855300b6072c0a0810b2692200a1b5c36b00a20e147a1881687470e1440b40f38a9a044442840ad821248a2055c21b04a10146028885f00b6154c0a381cb00be1d7c05680ab254502b602f805b1c7e39042948e428157017c296852b0ebe3aea028c051105a016c436854d028e069c4168551015620d440b4051905a154402d80ad01e601442a991d3028d01462a8882d015a01443fc80f300b60e8c08491d3027d0e8e416836b0aa202b407990e907a903ce02e805b073a0d4c1d38816815b3e5c1b5855326922142028c05b107a03a40a285390d96154441e805b01d204fc0d3805d015a1544416883d10e2016c074836b027e051429c81a70b5e21142c7858b01e6205c3d2805107aa0f641d18c7e90e303a4425c55310a1211602f805b1b7e14cc6e6483d8aa220b441e83210a0e016c0108147028a3ecc0d3936d02ca072c95a8dcf1c322ce4031483d8aa63f841b5483580ba016c056cd4506a502ae2a880ad01560cec1d383cb106920e608b92d70d620cca41ac05b106a38f42968eb2905b432c416483580be017402d8834905b20b405580a300b6155c8ed8a40906b) (q (ReplayFast.packedGroup 6 0x131c43486a1024a45841ab42959a9a0eec3138e4306da2e243298bd10cd2023c4d08427088210e47a18b7915d2154c58682d31d522e2c2f7829504a239a470d8f2304fe3a6a5c5c36d098e04940a3928b1cb60efc77f44278c4e0db404785dd1d6e496c6e8803716f2019c2a9871f214a1d4c1fb842696e715ec85343bb97a2390c3348e451a9a2e2c5c791af06da154c26c8b471d86172c9278b730df225a41dd863d0ade0e742c2860708c608a47f1856c9c8b2f441084e4397a2023c720c6c1047a494485e84c90ee21b0411e8f73138915461b382eb0aa138fe18b900a9c7b192485349ef8d5e171431d825f201627ba70cca110fde11a45154df7843a082c0164d77a1de472410e802c9a8b17d42fc86ad1a8917ce05380b509d5112643890be820f006c22485f325261adc2f886ad0d4e1a8408347458e8a0fd2657c10325ad2f460478641098e0db40928d9d01b605124d9c43d0a9a26ca344c4e908be05240a28a470d110ef61b483bd024e0d4a5e3c53f15952d3629f853d1611037606e8144936b48b414d49b3a52617c435685d5115517ce2fc85f3089220b2271c4431fd24bba268c4e309a202da46ec0a90166075a3f0c7450281127e5958b03162e493c59643bb8bfe14a437b40978fc22372047c08f09ca025a11ac6df093d07c67d88bc6812f0eec4da8f4316422d3411a86b9012e023c1b6854d02164964448881f25f605240a2843f0d4613fc0f88fe31d1e32ba11ac3bb136a3d0c5908937169a023c1b6854d25f6136c5a88bd11aee26cc11a8dcd172a13dc77a8bb49b9b15347d58e411fa526ce129825105960bbc0fc8bff136535de2ca8d7717292f4656f83a10df616545e88b949b8706cc5cbc58d0b612d4e2008870969b26d47a18b4c95c33d0c5d949b5811e025c570836d25f6189436585390a7e14f45bc84db16a6370c7958a310df60e744da8b970e262eea4dacfab09f615c47e9810f129210b441e89b49b8716545cb8d7782ae2472570c3bb011e0db497d8625012e1b2c29c881f1b4614fc29e8b790d7235dc570904d0b2a2f445cb4d77821649646bb88909b4714fc5914d77828a052421f86a30d6213fc0f88caf06a92f467d580db196a39740a34b9f8ade1bca538c3b514e10eee04783bb173e023c17b8df706d24bec40b83ec973f2e7c1dd808e97971bec7fe8ba98b2a2e525d1c12b06a52e7e1b3808f05ee2e0638383db0d152c0627d857115e7036c063446f862e0ed4801917f08dd0eee1de83bb123928560918a1495db153430c861b0d5a17642eb8459115525062a6843f08c1218e21684108a6f1ab443181b6889b113429b491d89aa13a405b490f8ada1bbc359450588a61414306443b84d60a621e0c3bf078202da08cc35506b20efc63b4083890210ec0418d36820b046408244318afa111428f851d086221c2222c57d09fa14d443884450a490be62ec82f88eeb067c2d243518afe1ab4431851e85f31ab42eb88710a3d0ba6010818285774b7c28f42938de21bac345410783d6148a04bc08f020e139404b410786ce0be204bc2e9011e025c1b682bb047a108497d92c504a20b2c17781f9020e0a4c365853f121e2c244c38bff1602190c8eb84370afa34da174c08f012e0e741b682e88577023c1b682bb05f30bdc962409786da08f436089c51b860d4c81e84c9024e025c96242bb8576023a174cf4525890aee2838421047a1b041b6831b25f64b1412882ef05f211b415d810722661b2c29c91250291041e36080791cb60f240938359027e041c3f442bb86da08f43608dc306a611546d14239834a02da047c08f15d2250431482390c4a2cd4362808f0aa60aec5c5872f05d20d44579877517523a443518d770b2a1c4c5e8477586da154c2bb908b09f63f4c2168871046a09440fc891886a31894314903526aa2ea215dc941047213bc29e808f0d8a41ac26c8f16847308e4721808e84731dd4047c9410c4a18a40478f43177907c611c823503e200b4216835108c1023e360823d08420db418d92c504a20aec444808f01a20bf2047c6c106da08f49628dcd0d5e023c48e83bd08aa081456c4a399e8628d2504cc8d08c125064a08a09147228f43978b80947328243628e3f1472250470c894515d22cbc5d18595209a2bb427b855322f22e1474886a31c9a3c5c77a8bca9473250451c8b819a9a2e1251cc941141238fc362836d0aa638644a28fd521163f4c78b842d10e208d41298251059607e41038bff13810416082802c9283189c71f8e191282282451c8ae986ce075471e4a398c4e2cac504855306da39245cf8595209a2ba47468a3922f22e0474886a3225639148304e9186da130c74782390b153a3e129925522893a363978d4d170139261b68a090aa6189c365853d17021cbc8458fd314723916074842d10e208d49a94e3f9c7e2824721c6c1047a0d9c18d81d5084237342a986ad0d4e1a6412881eb0291390621688709c7f28243bac421047a1b041b6831b258a094444482bb09ce0bf215dc6c105760af43ba431b86364a6a70cce19141238fc50481cb06da154c0a480e90216463c5c24e3f8c4e072c1b68553029203a4085918f170138f638483f1077a0eec2c54e1994120db40e5823d0d8210842a98149028e4b1408380fb024e1fa442589c52502186416487429bdf042c2a6929e9b9b) (ReplayFast.packedGroup 6 0x1894400865b0b9625a437c863b073a095c8ad88bf126e2ddc54c9175145d22fe2a085ab15064234585480190023cdc59648858d8a265441c88bf10ba0de444248bf8d8a42ac5939374801b086c06d800c910b0c443c8878b05ce0824609825290bb495c50d48399536150454243c78d961b143a7808f02d64df437c83c70c4a196c30088010c82131c41c928d080a1fba41cc8a111ee3cbc54e48019d362ed43c48b2c878f1b149be86f90f9a0f1c7978d4d16f11f3659185411ee91d3e0b5808f06fe19ae17b825504a619ac16382c51701107e885819d0fda0cca0b5c41f02d64964448843f0d4614d422c8f50839b01e404781cd0e9d1e8e08b883906661e4e21f842d0fe51e3e085854d112213fc490474f8afe496408581c92092060a331c1130432082401044198c36483420c441f89ca107a310c3790f45107e0b586cb083e19d445f807902ca17ec04786c526fa1bec37c83d507a612dc2d5818b055203140dc874b0e9e1e4c3c7862b0cc634a4613853d10b9044e198833902261fca010c0210fe60cca20fc8bd02d50ee61dc861a879b0bdc3838a2907ea065c1e6823b04a510662b686a321b90bee5638acb15be44bc57141cd814e029405481cd079a0bea0b5c4e50f9a107c20c816b011e1b2c31083c7878e0f5437d85ab11e2231c49d907312011f3620f841902d6023c48988c111d241cc31088fc8833139420f816b011e1064310c3791109106620c841f100205aa20cc8c3083e05ac04784190d960f141f2867521920e9c3c486f9211a12dc15480c50352136c89b86210fa21f347ab462186f2188470a8e948833023c3658f471a9a1062461c41f02d622fc400c3791001075e1bc81d6917f2d3436548a194ca3e5c53048858f1648a43c880db0cce08ec93b846c900313a40ebc1110a9a05240a2819503ad1e4646183110f1634c41cd45258a9a0a4c28f852505f21a8c9a3474582222212310c6bb246a391220fc16b209e0dcc97a819705ee094c1dcc23b123909667cb8a7282d7023c0b59189220a104c12c83b9083e1394882841323ce1b2c5198ec8883f05ac12c9105085e110426a92a509d2264c3338d31099e479c0479189220a104c1dc89930c9e28cc72443b9939e234c806895284b305ac95281f923ce023c12c8be7059b3534476425982d64a940fc9105082646248f38be703f2023c420896b201a29ba0b5c2cd02d6096431084e50d960ee44aa878912b50ee63f78f4313f241cc86489e70b0a07f46fa8a2284b309640b587ef09b60ee42728f4312b50ee631084e5077241cc20f89e687730ee403a8ed9247a1d6492d43b9a0e630741dc89e08c4313940478f4313a913e614987450c4105ae0b582cd09f21e4440089110d9613943c48936900342ac46086cb0f1214e446387050aee31723c8c16b04b313941e78f4304b113e60b582cd09b6023c47588f311ee22fc10086cb0a7240a4196841301d23f4c8be88ef20ce23c20b5c16b059a136c40083010bf619d43e5862b0f221b2c194853901d203ac07783271f56139427c81db03f64a341d3898889f30c0402b8b27165a20ec5818b1716421c44234858909f215723e5d0ab0f9642ac18086cb065214e407483271f56177c34984ed22562c9c4c3898b20ce2612400c2f702d60a261808ee1064d05ae40084db011e0a2453a897114ce01d40b581b309ca2a62144c08f05123d0c272896e8513023c26d82cd10020804365832d064e14e4074868f05fe3eac2f4841322fa149414482cb0526199c32785390df21bdc1ce91cf215a11841cd86131a62093a144c28917fe059c1ec8a5e90030b3427284db011e2004402cf431531200604788011db23f7c20f89669003023c100880114f248f412b8fdf064e296417f83b90735200610082f70e0e40a4209832d0d9603a429c8525052619941bf88a08eb318d4245441f87723072166c4db1a9a0b3446b89590fde281404789d120e6278c20f86cb09ca3b2220fc0750e0e0bdc1dc8d6b07e50ee61dc83b712390b366a6808f059a23b449190ab118910665308f2f15010b366a684db0bf619d404782cd0c562d044cf8a830f2a01d41808727065203bc89b8067164e36f41bf8b0a859b353426d85fb011e10641668be7164e260a166c30712d629bc5308a87100a200410080751f7e0a2416682d12052095c12e82cb083e105c89b901d0eb236dc6de82451b6910666a682f71dc22f9c04784190a720cb4074837f24e91066047930b08323c245404ee183f23b3276cc1f912713b361bf82549307260c1008b0a9d9327d43c48a16880b0c542024ec3860241ec27689d69d7719147f747578eae3ade4da82989d672c047d54789a1920e9c3c44eaf8c9631b2746c54902163a348de4ea98436185262ec3a718b93a6e53388f31e5e2a62748c97111e6403453a4e8fa54e0f32746c1cb17ea3312734c413199113ce07884f322e1392683189e286f702c41dc837a9c8b3d941984e43827204ec1f84e41857a094a5e8c4330ea9289e0228049030528363f78e190c4e28342348a26971709541a2824e90d310f443444279a8a109c28e412583f23512047c12517a2023c72083ba934347cc6a248698a8a41846a2842789fa13fc6fb43bb887a153485285d309fa3c8214acd4d143d04966a683bb0c4e023c7218b8906da0a5432486cf25e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb44959804f19fa10bc2208649042e1b3c35b86c50002023c38585f30482093c81f80b307961414863829c8a0b20f42c190a885f7052406c8146809f0bec0008419009d127e35186ad24f51066266854d205e393407f84fd083105563518f510a69013e02784d300020bec0aa845308b241848be84ff0833222420c446786521aa41808a5a88331a8c43882372172459457643c384d627a20aac04f0d9614e417d800108c210fc21681550c364a9c102824f040e222429a822f81fe42fa0aac2fb0d9614e4230843f009e15dc11b8122809f00042f98fbb0d9614e417d808f02aa08bc22a845308b240fc27580a5019e032c629804f15da093c3518207115508be987861b128208dc64b853506d61bc411792e082ab0bec00090412076103c2f98fbb0d9614e4047815508aa114c22c84eb014a033c0658c53009e2bb435187210a41013e11b8245115621c4027853482ab118430d8941085a08dc01680ff02aa3afc7a0849e87732cbc5938aa685f74abc168c0010d96085629e8089036f023c544862915050226044862916222c9c50f408994322c9c585400d9dce18a40694001801a0bbc04480010c8a023c0db807f078e081c29a8890836f0034322808905de136c0db84e909aa1d5a0dbc00d09b6022427482ef000219140478293078e0b4410a812282ab153429a8521085a0554016408989b60222091c53506d50226006808905de0004322812300fe0f0c1038535036e040c444842d1b3a20a2091c089001a13a40008123042a48b4103853505f50dae8a4854d1aae21c217dc4e905de191417d8eb70526325c30d918508b21472091c2ef0c8a0f0a044c00d09d20bbc00086450772084c1888123053e0dac04443b9801a13542748001083201fc29b83b908ce09ac1038237063a07da233c7f90a6a114c216935d08211066000800d0c8a13a417782d10832085426a8eb708ce1f141348c77123a06940fe849f8a6a15340a080ff10e2212c229886288cf085429a825d1112212c229842d08223734207441985de191414f824f011218cc4a086130a49000626d8000880b16345d441fba2b6052c74980b6800300340fd8eed001a023c20284e9000110161778645255e085c1e34001801a2f7c27280010d96101442e8625145e150450c4405801a13943658001011e191417783c703f2023c069862517ce20e21e3c24f0eee0a62000c6cb0a72003426a81fb00fe1394177864504b200041e383c3040e10343ba85be878f055c1dc4001801a1b2c27285fb05de191413c8675011e16741e383c507863d1c2028ead1d6a374c12280011d090f1e00684d503f60f1c1dc44058a7a2daa1e3c14b03f50ee617780b70cce08ec1dc824f08a6053c444407f80fe167a0fdc4e909aa003475d81fa8787465412741fb89ca07ec119c6cb01a618940b541fb801a191417784db1d6e095c2728bdf011e07ec32786cb169a034c29e8b55124e2a1c9198b7a83f70f0c0068bdf03f6191417784db1d6e09a405b84e504660f1c444815704ba0e74365853d16d61bea1e3c5d708a63f1c30b861b0d4609140cf868924010f0e0068bdf03f6191417784db1d6e09a405b824f053e022400d802f078e184c1e143c7801a1914177829f00e2093c27286df0d161b9c0ab859d0d9614e45a680d3261e141417f8393001a0bbc127822909ca09e433a83c70a7a2dac6e38e6d1cc60ea43ea43c7811e178c247853d1e3e29ba0fdc00d17be0f1c00684e5046607ea1e3c00d09ca136c0478bdf05de19141688eb724f209dc64b82930162169420c86cb0a7a2dac7a386fa8787367498742fb85de191414f829b040e49e2168c01d040e4ae2143c645136a3ae212ec029003620841348155016d0736162824e82d714fc29e8b7881a714f4926400d801a034c0b581078c8215fc404843d020e1ab4657882c82d71394069800d1d5205aa0b7c595078505ae06986b7001a1904937808f02d61d3c3658f470df20a1c32d86010fde4a3487c879d1539034e272800d05a205ac36581cd00f205bc6ef80d3179622443128da311360972069c53f01a5073616884db039a0032069c08f01a50b46006808f05a204241128379062a0bec29c892085f7003404782d10c2a05ac26d831f034e139403c81f9044a0bfc45e816f0b660e3417d431f86f2042494342d1801a139403c816b117a07ee0b786cb011e1be414386250cb618040fd8aa4850f20e412e87cc84b348348aa846082df023c52a862514ad0036272800d02de07fe32089b282df13a4006874f03ae1d3c0b5800d09b61b2c0b78259011e18940ff880113f6127c2b88ec284b305ac00684db0d961d3c0b7825d04b22caa12ec789164e28c212cc16b09b61f2c4fe416f82d6023c0b7862511e625c454c8a752326299a0b7c1cf154627645348a77155625cc54d880f11ea1e74183807504022ffc0d983ab07520a1c0b7902905a216c412e80ef082e16447c340d39536189454c400d878e221432084c7001a05ac3a786cb09b6221420283c70c82131c04780d3169a07fe1d390ff0cb618040fdd28d0fdd034e18f80d3114207ec8058a8683f7150412c880b153a2754478880712de25a431e8841208e07fc0fd919d032212bc23383a9035e3e1a202c641098e023c41c840510ba0c04593832926f22c32442c6cb0e9e0f1c047816b110a) (ReplayFast.packedGroup 6 0x75e02b804f0422153408888ad06f2075c067814882ab2034013805a80af000404782950872023c0008343009e0a5420c805713ba042c8be90bf082610fc21681f702a910661a1804f00020a54047841908733534544441982164cea14ac553011e0d0c02781cb052a042c1d84295811e00041a1804f052a0c0482b83c38396154c1d8d00f02810d0e2a9808f06860424807908e86870c8c397823300021b2c6a692ff04b90c8e10d88db0d5e0c4c18a87db106108ce027828904650bee0a382fb273108ce0278233068606de2a98629011e00040d08323036e2c2c1d889a9133d0ec61bc8213093a09441d88acc86470de429e8322868708cc2a9808f009e06841a1405d86f2017491441a186f207543af8c5303421f9a1a1c37900021b2c12e853d036e2e3c58883c3134a3b8c1a18ad287870de4109849d04a22b4c1d8c229257d0d0e914878b01fa07e4236902908a611d2191d18f1e3a03a4209814508c204742264233809e08cc144c5d106f20a244188d49085e1fca108c00104210b3610c810d1a4107de2a2857705f21ae45588aa70b9240a40fc820112ee0b34194846705fe1b7c19184490c1a09ac0fb4323878614d2166c0e90646422485f4289843a126210ac53f0a7a2a020efc0e9074504962a9814881eb14fc29e8a16812f14fc5bd4057811e2a9c3128aac809f025c02b8647009e3674271404f812e015c21c87550ba617149a681f9000213648c484dd099a013c047821d01ea189c09287ef12be46b496e8f0d04ae27ac26789fc824b2f9c47a8a85107213ca07ac1f901ea258c3f78a43235a27ba07ac0f512523e5c49e40f597ce2a7c544854109e5015e000809700ae077c092843d042a03d43f7919910d2288a10ac869011e08547a18a9c842b189c21e919902de4adc37881f19b3a109a092c001012e015c0ef804f024a258c50888e31c32311a0efc43d09f640ec8309040824b000421e808f024a10f42a289a12675049628280f58d960c0429c8125064d03b62318f7e80af07c402b80ed011e03d43f786530f7a19f487f839d0596353463f89f481eb35344e8405783e2189c0278097042a015c3658be701ea14f449340f583f2194c33e90ff059614f4766890a80af0c04365905f15ee03bc0758be703f2015c5c48b45134639a48064057a332194c3de8daf07620c0402b85270a56446c1a181df0b9a03d210ac08f01da07c402782cd011e08548bc8a86842b023c32987bd0cfa0e7416586cb0a7a25ac7868c7f14c103b610a81f101da1fbc6a6925d142d03b618086cb17ce417c29c81f901d22c9c5a6837f04a203b40a2421583e2023c10a87ef24ba275210ac1f1011e08548bc88f124ba23da10aca8124ba2a1a0f8c08f0002013c04b81f109a6085414a86cb17ce07e4144853d12510a2629c86b70d8a45d44d28b8f168e41cc8068ad308261b7c66485f508c21b0c3578960842b2774544917911f107c689b85f31f7607c410a8a1f1f2e28d210ac6cb25fa2f9c0fc86cb22ea26945c78b4716fa403403a878908262c44664837f235e386a0f8ca9f1f2e2a2204bc08f051218a410a809709b207c424486cb0a7214920f8ca9924ba2a9204bc215009e0a2431481f10fde282c04b919909161614234903b144907c610a84190aee15142698289009e18a4000808f0a6e275c82f84fb01d245f420984591e22127c0f845379d222a9420986531fa647845474419842a0a243148001208240ec365853f176a478c5ca4215809e0a243148233042a25743f786530f7a3c3433e839d13f60b2c63f421584660a24314808f08321b2c82f80e90aa6000410a81d52539106654188f3078e0df2144c4190512000426c857d086e023c2828a391b2e0c045f391cb26a1141654f85051fa110661448001009e10644b187ef142228f4471900d00ea178c245923d1c3218d47c8903a883300040278289011e1064365905f17ce14e40748fab0a6e104c2f1917d079514de29b90ab1392266491089ae8a6f2d7c29b8944883325dc55388f914f62ac41008075247a122c31a84690dee2a542c2903a85130004027828909b208ca144c5650512258c5088a3d0832287a144c30117ce0a2410085e3119e469c4d24565811e2a9c0478977036e23e48968a7a8a6f40344e045258aca0b6a20cd12d11c50a265c28af71289013e144804f07730bac6214289809e0a249598cfd22dd0a261dc86290d96013c047853f05d628bc144880487731b2c119800107721064820903b0a7e2d5c5e091291735141629f8a9e89131fbc92e8a2e87730ee431283cb8a7e2eda1e3c53d1505097629e8b84846700040e6c00d0d95013e02781cd09b208cc21b854d1c9a13f485242339e0e08ca0e6c25d039a0b4621e92b2839b013c12e83c70a8a09641688413087e10b40e681f180021b1478b81f1091107362bb854509f637d47d5859b01b62bcc2c58889107a0b7c0e642d18a8a429427e906083e30004168808f141a07c43148b35164e2ab21e3c6cb00020b441dc862915c10ee629f8bbc85a3023c3128627077228f212ec04f011e0b4410b92b3082633f412e83cb059600041e3850487970a5c3bb824e878f023c5198acf07422ae212ec3cb09a6139c16892b3009e1b3c3ed8649042e023c12e83c7073a0b2c282c00107a614143138d4d162114166a68b0c8797)) (q (ReplayFast.packedGroup 6 0x1e2c0fc908708a605840b7853908c2104c2f586790ca62f320b7c08901fa164c24e837300ba1e2c914831101d207e40158565027208341ce816f2415092e20d8b66841b0e6c93483ec82df416c26e416b981e19e40b0cbd720b62f3a070c47708561f9407083b7262d03f6166837302d611ec7338c7b213e3cf418790c103f2082407e81610dba02241068289049605bc6078f170df20e7429b82cb0cfa102a125c16b213e0b3463d820906e63cf407e8161051208348608089115a1b741878e6702de303c1254289879a00b2125c6790c2505be17b8f5d02de28a20b0c37302d63cf407e909f02c108361b986c1047a10846e7416f84a604e41a7861482d705ac1758213041905ae0b7816b059a03ec14e859b112a00a40448113181e1be41ce8688841b05bc16680fb00560a742cd802906e6092c4db853682df0b3407d829d0b3605bc1e6802b081a00a40b5837302aa0ccc12c80c70dd632742c1416f82d60a7444a88ad06460b3407d820d03f2084c144816f02260b042fa838920b505be00086c72232034c0b7868f0bcd0a26229808908c20b048ef85f4841b0a7416680fb005605ac1b98f1902aa08344db824b07c20f7c2c1420d9e320dcc19c82cd01f600ac1d982eb05120834170863722390ece0b582cd01f60a7478c815505fe225445683230766000430481128767107c88c816f181e19e20b7c0d323722b0c1d98f9d02de2dac2788fca883f167433486c70c49055635786a508a605521d9d1991da62eec2a08b88853b0dcc14e841f02d6155c1d98213053a0b3407d84f30a721b2c08980290a4a303c344d04b0a6f397488e4525853a0b3407d802b081a05ac1b984530bae14dc19986a510ce149489d927b19564a9c21484cb0dd6326229bc1391c860fb437582e504862bcc200853687670b3407d802b09e610340b5837306723c6484c83b3079a04e472183ed0dd62bcc23c903e89e70a74279415582aa219a279c2cd01f600a40b043b389e61dc443389b704a10a5e14b83b282d70dcc0b5866a8ccb486437d45258d5e1a9422986172276149412183ee8c4f2e8c1f64625a432303c76b461584121aec6c884031411184e5b48bcf17aa20445c9460d88362e4a304c3890be9102e4a88bff13990e263118629155e3fd457a42978b1a05bc3118ba8843f114c3c1840b0d860e24359420d8dd20a5a089c9cd17ae2bec8398ab48043044c106821f004113e638384f88beb2bbc2cfcff515510b061608ab28b37042494f42c19fea2be214bc3db07ea18dc160829688db15f425443758aee429a16ec2dd0c02180c75e42dd9cf217fc74141b7983a0dd417b8253058a413c0e182090e0e1dbc02480fd08da02dc332871b052606da146c0c305ba0a347db458385f60fc22b2c3731d8114de2eb861b23861042293c6c113890a2e14592a88a4b0b247474521818206f228dc4bd0b85145e2ca8ba48a0b097c4d343b38b2a0eca279c0b51855138e06784ea89bb22b479f8b90808b2074221857d0c8e498c69b804500164c9404a449fa02e212c41a44898826123a23ec1490a4205140ca90ae874b14fc59f431d82160c744384121874a04841a04445a64a1114977447588860e8a18ec31d04d64d6c390443b80560bbc4448645087504564478d190f85040e08a8103105911ce95782170c9244e414c446784be145a226c2b9048111263208efa887f110c96d43c381760f0a02ec31100b901de05d807688730e4c3ef44198afe146a1e6c5731eb50e4e2e98bd085830e4c16043cb89fa30d21e3c0350e8d0f0e01e8c72876303149c541bb818a06ea1a1c2b322a10b7e382892e853b04240e642958c8a1822144c379093a084c1758733046f325c125423388221a8c30e4215853e0a7416f827684232c040fbc47d01661fb2025c04b089507c617e8254836f103423c877f0ad905ae1bc83cc820b0414236833882ab12fc93d40fb86f21fcc0aa409788e649ea044c0010d91015e10b804f85d60952006cca700f1000604780570c4e0004027800d1a9a2a12006c089001a013c119808f051215ec0e580010aa64abc1e180e901f6131c37485c309a6067c2d38153231e2a1c4e8896b244a293a044c08f009e000410a86ca809f003494189b303ee013a006c00100ae18a4047800d078e1b2a006c00d0002015c0478629154a1cbc0278b2524d6224453a8a8f09da3baa006c08f00ae18a440280018d960004044804f24b210fc44885350d5a1a8c04b8b251bbe003402b86270c5214fc5d982370c32193c5178bb516a22e545f38eef03f2095c85c408980020444456854d001a0de484781b70f4606547a0400d8002023c2a2872f009e042c0e583b0800300043658097001a1b2c29c816b009e025c0008d4d19aa02220e6c37f042105ae04b800102d607320ebc803063d06de1bc814882d7025c0db8056812f025c0b592b70de210f40f8409783ae05ac9578323009e01e436591b91a9a2f1c839809684230724943416b8646013c0b5843d0afe07c20b5c0570c4e075c0b586ca83ef153408886f11f29075e191804f0af6015c047855303960f0c07480fb098e1ba42e1858520be46643f740578002023c02b8505052a08440eb8057000207dc44884ed14720c0436583cb0d26177c19342958422075c02b800106f21e8c0e6421183ae4a0c0fbc0570421) (q (ReplayFast.packedGroup 6 0x68218fc37918f60042088c11106130de479e80108497139490c824b26e23dbc37b896921da463459d424b8612092a0d0c31f03410ce65c68b65135a2efa199d21b170d0c7e18f8322866318345b443238bd21a342e3851117190c7e9b88c7117ae2da48978b9280bb01745e64315971a14ec5df43098bd240a42e38bd282c32cf45988161166d0b9e307856c85c3058c166c08f0d910b062ed8af2857319543e7403b808e00ea138ca531579092e5e68b611792493c5d242339676253c7188bc2843f1c84109c0b104e24d6a0b1c3790021058659d85671319042604480de818f153c5f140ada2ba314a04bc097075a0e9c55b4097949a0e8452f405d95de097c4e1403b9ec6022c05281628023004402e810903964a1a008c05d015a0042012c0b523c9004602e8663012e004410982ef046e2b02008c097004a00442ab8be2804b10bc224401180ba00341e28011012e00ac13a80c7004a022427481610076104c20083ff0856412437c90ed0466171c2f285e90bfe3b1c74f8e1f0c6a09fc4e5403b80ba0034008809701121e8c063802b04ea009427483f7003e136c1e2816101161be4876821f0466171c125841b0bca3a742f48e1d03f200ea125cb0514fa266c7718b66818f017404b800d01121e8c06f8be31e7214e435280c7066508ce4e38bd320e62aba10fcb910cb62e32106cb910a0a2b520b5d1af0da1025e02e820d02d6025c106855702d5083602e80110049055635186a1082103ee36e90c2812f055436c402590ce21d2008c05d0cc601740088025099200ac5f6809701f63ce435e8e410ce503ee00680890812037c07d8664812f00442298668804b101c3314011801a0f1402e80250022028404b86430d0643aa0b0caef15520b844e14097812e19a435e810c812f00341e280110142017401285810e1643ac3348097094e21d408486b10d4a1abc18a8f630b7e132c93d409780ba21d435886af043d004602e866300564b4c0128097158211dc0148581021200447b1409780ba198c23b8029098a19bc33482c702c2083435e8096841b0034385869f21d505862c0849b02123d8a0aac6a5110d03ee2df84cb0ee90096012805d041a21d2063c0e9018d0096006805d1dda03ec31081bf004a311440b40fb801a017443a86af1dda03ec0448ea90d6242640fc85390a9a055410f841302c1087e208866283af175c119415d857a0bf2089c4d5004a311433940fb80ba21d477684c5001a03ec089802509d20c7c12981bf0851044e26285f30ce103ee89d823b03ad031e79f811280bb03ec26c824b01f6031c02e849d001a087c014815d0ae614042b682b90b49092e07d80c700ba00a424e800d08ee092a07dc0fb0aa6031c2c9849d0dbe1aec272864d201e16ea125c15d043f02c43c840fb818e0174015849d0622003412580fb1e721af416040fb818e017418886bb01f6102410f40fb8496031c02e802b093a0c4400680fb0583304c16640fb818e092c006849d058203ec30d42cd84a60b9c3c842c18cce1e4215cc0b50f21092e063849d001a17cc3c840fb84761e42063c0c710ca03ec106c6a5021b155c8a141058ca62e4a07dc0c704260ae4063821304f200341e283210112037c0828865021a03ea101d3270531041660786691cde375401a80670e3e1c64101903903ba3a1c3bb8ea481f703ec8328866818f041427280c682c340a4184403b811201ac06f83c506420cc473582ff0bbe00ec13f81dd02c21f6410187510d2613d4386416b801a05aa082c323020906865778bcf1662135c5e44105818e3f9c006810502ab295404482cc820b031c0068155020a1b6c0b5c089181e037c37c410582aa0434063800d16660224273810503f203ec2298461082640a416041558aa6031a089cab907420e9c527410584aa068412840c7801a0414063410d843240da04bc5d71e36025a082d1210aae1fd40b58c53019e2902072c255089a0942063c00d021a082410c80c70112037c0aa8664818f0394086821b043208240068105101a022406f82cd03f2044c33286f90c9e1bec063829d0b8e196c2f4824b1721031e280802908a6186c12c82430526031a089c08901be08340894105801a043410d80e50112037c166821903f214e437c83092052196c893810501f50c265b88b90820b003437c864f10ce0ccc07481050d22143c5bf8a8b1b962b52166caef15522f3418482cc82ab0f34406410d82aa0cc4189825104aa0b9c1208339021a1a14433880c82ab0ce41a7800d078a022406f815502250d3e5ad825482ab0cc41898275067204341a7815510190d3e60786691cde3a94711827f21b10b868398bcc859b2bbc82289c282c305844d34105871a2b9c4848e3115890396088897d066608243588315020a03941e58571018e11e48ab42b985de095214ec58d177d068615c82fc82d702c4070873882c32e448228ad481fb1b745cf40e18162029417e400d801a2ba40068553034100361b980fd093a0174015800d0512400a006c8ad01fa164c575800d093a0b341b9805d0f1648a41bd802906220574070802b01d205ac0b0800102de0a241cd839d04190a269348f2304a508363de86fb036f16345e1416fa2322e4c5e7921716d105ae1b981b70cd5058604480fd06e6164c57581610f1607e40b54161811203f42c9837300ba) (ReplayFast.packedGroup 6 0x1a0419580e9091e1534209847c8bb30eec18a45d7862a0e3455785d71792003452283010d020cac074902e8baf0e345578315096a0114074800d20be291218ac44f171a12d42eb840d062a3cfa2ebc38d063116fe60786f68b770b9427044b5896a169e2a98cd4896b271c1c68aaf17a601e48398af4871b0e344e384b515ea169c84f8a45244a2f4a1c6c4b515ea169c84f8a4506060bac888839d0719169e0068a45096a2bd41818329081a03a42a68fab0b372d2c5d54593981e3d32145cc9721b60d7c86681e905163e2c31344b586ce12d22c1cd410c7512d61da8bd314e22f542c7925d177d113e0068a44877f23ec0788a8a815f02bc7234345801a1fba11cc4bd047100561a2877680130efc51f4007896a181400490b7002a001c7e7844e8acb2fb4015939c8a7f0b9433d453781122ad2293c5590b39149620489648a1b0e0442844f985ee13e430f4283a00e0a0a27fc5290a6639421c4c3850711088e111820f0059075e0eb8b48893b3a242958e3a821b12cc24e404d809a043201dc57f1f5605e48de84ff007509ce03c82728a0b022490c450389fa15ec38292350dbe37a427a81cb144d13f603c923489eb07a4006822689e70dfc45244dd8d4e4bca262c3c5014112ae08581cb1989129e08592e4893b030c15292c2872b0e5480f40afa0d202ba24dc0270036089a240cf4b1f8a0a6a10cc219213511ee55f91ec88db11b4228906088f309ac12d44758a3a10d443844738d9e00b4111843888db19242ea820f0bed1146356915f0a69113612b927c889315ec085844325c910ee21e906088533f1c8524427938e2d948068413084d0ffe568839310e23faa1edc5d124a208f494084c907b60b9433743db847a174436086b724a21a7c6f8928109924b3c6fb83ff0be21dc41ed44218d7e1b54374909721de1b842e886b5047a42f46f883ff1bed107e2c087368823253c0788b90881b2e34078894a8817095c76a4409934e03c446841e1a142078431c43f58b1a465c68786fa85f3153c36b86eb05f21b8435a84fb1fa63eac616848d1cbe2d4c57943e1937e12021e5c17305350f2637483f4877f292c3118a44877b08f496283bd05ee0b9404d84551f762b621dbca370a7628821d9c54f1e750e9621d802c812b025423643898a9e2cca1bdc53d07490de6024822686c31ae436e84fb06c20de490a848d10e10de635c86dd09f60d842558317093d0dce36087e923ba0d5c11f8dbe86c709ac97442878aee048a0e9d08303a60a1a18fc6dd063d0d8636e86b909f60f34246887115e108de11b829886b3067c2d34353a00230ea0b0c53f02c10d3e953820485830bac1bf82c0867303c4195433589da30fa191c71f00cd0c7e35c84fb091a3732108c5490421013e1bf804e86370bdc968431983aa0dfc38485530b05014600e805084b7176412d40c7870a031a011c4fd00450c3e7b58f268107007c041428785e20a1a184c6dd121d0b9e1a4825485c313bc3b642c183920fd2081c6ad02064b5a149c65b26690a2600d820284233acc7d58fd30802084212dc3191b65092e1758472846b10f42a28d448467067c05b42258292433c0a240fd8e0a03f210fc0a50a19086e3898b6084332d845d284691799084e573853b15a908264d3853b1375075e29d8b588023004454541a1a41e2e1a0b1c5392149011623a804482c314f45bd4113978614ec5c8405b9772251c0d98b30802314ec550400d8d76004400686df0622058c1b086c1047a491479e8c7b01b20824201805b04b632340eb411196fe106c5ac403b80763d8a006c011001a0de40b1830f0d8208f49228527066a0c6c09383c910960b2430c410d808e0852008c011021a058a008c11302c611ec0088111046a01e40b18361022611ec0888011046a31ec10c82091e7a0c4410f82130ae6103406d805b08ee0b9a088c11306220894170811302c64d2c23d8c7b03f20d8479e80e9001a3cb40d0811102c10686089816318f6082423d83110022084c0d083bf09c10686089816306c211ec63d82090512456a0b7c2690fc9044619981111c622f146388bbe82ab188c3e741138226136c008411385c200340b1847b063e07e410d8c0f02c24a4457a8aef18e22bea088c92b1fc224fa008c11106f2427c008411186f20044088922901d21e2c10d831105c20034089816f02aa487c119900b06720cca0aac11302de04441bc878b06222194914801101d2086c0fc82e1021a303c8df815482df0de4088878b00220c44432816f02ae0824144839b077e162a0b7c37902220c44432878b0412087c914415582aa05bc9b88c71066505561918b61128e48f44e1411386f23cac088c379022204340084111822200341bc801108f60c3c170830901d20b0437886eb0ae215bc9a58c7b03f208240d083330646104c125846306c60a4c0aa8461022604bc409835885274bec27486eb0de2114433980b710260a4c22e812706a6396c0a342c1861204441bc8011061e1aec1a7831f0412086c10c82c0869f0b841bc801108f60c24074800d0d461a84579846303ee100418f883103f20d3c12584e50341092e12583390c7a2e444a7876516cd07de0fb8af2858310341608502869f1d14088424b979a2f2402e8fc082230de40088111021b1afc0864111861203a400682e102220c7c0fc821b0496)))) (q (q (ReplayFast.packedGroup 6 0x166c0218e73108a00f40e540d98b5216d40dc818b1cfd01de00790bb1c65010e15e82c91ce639d401ec0c50e2d00660008630801f060473b800f1b9200dc2f3400f8e3e1d4c01e8e79030239dc03b8019001e034426c84e51b9218cc74086db006e380402183f7080e114c73d848716c61092021c0431c7203646788cf302321ac435281eb04a1046601e8e791b92034400c800f09b218cc70080bb00a61c7425d80431c7204ac72a917f196a378c15081191cfe047404f856b1cf504668078c4f0d82046208ec0431c72003c06c819b25c600648bf807709b209642b64043823a010c03b81468087003c02185b91cfd010e03b8042871b00dc77c403d807a1364007403d80ee39f40c08e77003203443198e01071a39ec243803d1c72372461d871d0a521e1c73f8f0b034617621c6c0771cfa177c03b8e7d003214a46c58e7e807b01dc01e41cb833a39d20c0c0771cfa006400780d108b239e402c8cfd1c0201ac8aa8e7b095a372461d80bb0e3a14a42968e7f1c7212f42dc81a31caa02b43f680b707820a841c68e74825f33f470040778aa6003a00cc01902ee380200cc12f1caa372400c8e77001e01dc22f8e7c80ef02ec0b285a901a230ec38f87231fca1d340dc8e37031239fc73a84bd10c21aac73880771ce505fe2998e78825f003c2ed85b90b7a39fc021c52b1cf900f62968e7c8033003c01e80bd003100f6007803d1cfa04bc71c81650b5237242de8e5500861d82097c03d025d010e28c874a807b05940b88e55007a12142438e7b1b920ac473f8569081d00660e58e54801f10e473b800f003205940218485092e380401ec03d0273372407acc3b01761d8a021c00f0032010c72a817f097203442758cf319e2439a021ce81001e12e406884eb0086380400c8165087239dc07a8e7907f2372461d80630e3a09e47c490111d061a142818e7281eb059422e8e7d1b920ac48598e7e80ab03d41db40438cea003c25c84391cee33c4679804303024b6425282790de61a1c3418e731d060aa46ec8dc88033036c00c8251001a44ca007c055001e04be0978e7c801f01540cd800f1c02006402a8139087214e423084bb001e38046e48e7702ca05f472a82b10b4a39fa09cc0d9001a4d9a007ce8100aa10e429c84611b9239dc73d83fb187602ec243871d0f32435c3c382790bba178c730804909ea39c413e800f1ce63a0c0cd82bd0e85015671c8e7b00aa17ac73e405588ba39e402a85331cfe117473c84ad087239dc6e480371d0201bc2f3871d1f1249cc2fd82dd21e239d409c8e55076232f473945eb9c7214e42958e7f097a1c3c0a345e780ce372221cc45f08b239f473c85df08b239e422f8e7d0a5210e22f2c4cb016d176e0958e388a33342439f40198a3239dc2ed8e7b07f6006428380d1021618cc700803d090e108c3be8727187637222edc5db0a9a39f22edc0190a3214e47e9840e8a33116473c85191cfa14a473f819f0c1d10e621c8e7e803312142ed8139003239522edc5071cfa10dc73b8fd30bb6372401b85e502563c5472a8e7f0b563be4391877b0a8702242a145e59cfa38e40a38efd0a5639fa2edce7d086e3f4c2668e790bb6177e2968e388bb714a47898e7e8033141c28c8dc91cee030401b845d1f6e39e438f87530031140e13e82811ce2140c73045d98ab21c822d7c79900f609e413e8e61149239c2068c0d104a5166e0c581891cfe43c473a447398d631a437941e18b9207821edc36707b5107e35b841e889f44fc5bc44478cd23b121cfc39f0b2510fe30c861d0992459221cc1a30c1d0d3e1a784278b5e379c84940818102111c254440d872637dc21c43d7983e292a10ac3d7010a192410b86cf08e6053c10a43d78866174c7d1438d83121e5a18ac6df112e3d3a076c315166e166c4a580ed171a0e345df81b3001a3044522438d889e1394076859b081a252c5c6838d15ea2bdc5e98c0f05fe46fc2c140ed87ae0e3457a86df084e03b47578315088610fc7b6870a887f03b4213932508a2152497743d7862a2cdc5e483d709ca2f5421f8aaf074e1ef45e9443f97920f5c2728bd3181e1ca42728c0f071a2bd418b8f4d07350f5e18a8b370b36252c5df81b3071a2bd421380ed0c96121413c88a91e5e42341d483ab155e0f6418b8bd307ae38c468b85c904ae00e405f863b0cbe156a14ec6f50b6103b60768bbf062a2cdc2cd894b03660a742d840ed97a62d942728bd5071a2bd418a8b3716862abc18b865322521ef437b8bab073a16141cd8df504ae03b2213c9c70b36252c2138b8d001a2914206922717920c5459b8ff71082104c0fc92a117aa303c7864427938e0c5459b842705a62f5421f81ff179110fe0068a450d020c9c196868f01d217a420983a3175645f47ff8bbe884f003452289c7062a2cdc2cd894b084e2f243409252884f109c5b2857d001a29143238443137a10fc0fc821d10a6002a21fc427087e2d92213c00d138e0c5459b859b129612145ff868117920f640d98bbf0aee1524213459b8b360e340a98af48baf3f7c0fc83d309460b2c12b898e8b272b5c8e98ff8871b113c18a8f69166d0c562c98315071a4aec25f91d88b270c54500838c896b09a414d438d981e1bdc1c6870905390e3618a859323050c5618a84b51296271c1c68aaf0bae2d9403a800d148a0c042ec837f1792) (ReplayFast.packedGroup 6 0x6c2d4919924b6195c32c86fb1b9616c41d781b11a5a19d404b8165070e01cc03a80bd01ae05ae65a8dc081af06347d487690026035c1328390812f1214820401ba4ba006c04b831e8037006c7a1925d141d025e92e801b02d61af4812918d16962c6a00dc16b012e3d0c0b283870b1a0f3437d86f71b960e741d086530766006c89f82f914d5006e27d86b90dba2acc59d836106d2123400d837308610ece2c686f70ca60c7e7a1831f1f7a2e4218fc58d0dee194c37d83a102d63ef489f8b0e82d746340b588af1e8603b433a858d0dee372c3298aab07663d820b5c6750b1a1bdc7de816a84c70da41de409784c62bac13183870b1a1bec6dc809684c73d0c4578dcb169603b453e8b4f1f7a0c7c5a441dd8546077413143e587a63f7c16581f923e20a621dbc3a707ca0f5416b83b6807b062401e40818b02020218ac6dd0629101e21e846c86eb1ae41ba43eb8afe129a028c02700a10f8e0448a4a872b06741ca43bf9fee104c83c832c876f0c0487f90c917ce3c7c25b818b21c50ec61b38d1a8703022451b8aeb0fde0e0451a8653076227e21c0c3b7243e27e44ea830f0157454c055430f811228dc18787ef077e28d41c083e313a90c3e1878a2f077e28d44ad87ef0ace28c2187c089146e0c3c1f589d506de10821f5c7ef077e28d40448a37061e0f8e89f8b4313f10c3e51883bf146a1fbc32885cb12b6022451b830f00ee1be431d84ef073a095c12f8693124a09c21dfc0891bba28da1dbc089146d0ec687f89d5070302246dc8a36865f0e9c37c83238ca61fba171c2e309690c6e100914c85bb0bac942427185ba0c6c19186cb15ce155c1c28271140d0c8e18d8aeb0d962b9a18dcae30a720224573889506362b9432982dd04e21be218dc0891bba2b9a16ec2cd1b722b9a15ec3a116790a8605d9023222909b60fc8201269a2e920f0cb392375072e0fc831a837336ec68b4181865e44ca0bfcfdf15f105861df89de82b725fc1d0898c829309b431f4139a0162f32097c6f30d3a0e6a08ec26909a1046632981e082271c2c64941038c821adc27c40f791c2110c08140f5956a188c55440d98d6e38f204ac39d1a49021e69b808723ea0252068c6ad0bda148a064c15b01e500ae015801f044d00269908008813f030c809803517e102760b0811280ef01dc04f809d1611027e06c807701a2267404f8a81243e2df407a88d5255e1ba40648b7681eb01dc04f8a81243e2df41b780d916f21954223409f81ee2de407a8077070a03444ce809f0da903de03b86bd070a450479c8b7d01a226749578b7701b21ba406440f580ee1bfc8808b7c819303245bd40d980ee03d458480d9073a0e9c1d08a811596487c18b8de116fa0e6c5bc844d16f503d603b809d81a2267404e844e81b31be403b80d1133a193c0558fed16f9034603b80d1161243045408b7b01b22df432980d116121be4227839d075a49f4565825716ba0e6a06cc0d11612036403b8381227e19aa068c07701ea2df437f800d142e034454083a717ce0f9437c82010596193c9988b7681eb0b4c06883e5150103465bd8077243e034412f8b7d01ea2dfc006836f142e3f7c93e81f926862de207ac2d3000219fa068c0d101b3487c03b40d1959601dc5be82d304f21afc1b883d3073a237a04fc09d0d7e2a0458483a722022df483280aa813b47e4286839d120e2df203bc08916fd00fe5eb8b691dea2ec201cc0a7057a4c72007c07701b2003c7198dc900660c8c0078e33013a39f42858dc9007239ec1fd80331d020f1c730803f1caa03443a98423090a121c70081732459027622e8077807e395403b81951cf2027c73e85291cfe183c73c809f1cfa14a404e8e7e813f00fc72a813300ed027601f85b91ca902461cb8f8a80ef38e473c85330a5a39fc73e803f1caa16dc0cc860e807f00e473d806f00ee39dc01f84af031602746e48091054201dc73b80391cf600fc25780f51cf2330c2998e39013e066c7408e73040a0b7207ac0d108ba12ec73e852b1c72066c05b409f81a20a9c1548e750e7a3a0a03bc0f500ee066c6e480391cf600fc257818b001e38cc0688053006603047db871d0e463e243c3809f0e9a0a840dc80b7097e12ec7418e7907fa49cc2c3865d08e101de01f8e390a6601da07ac00f1c6605940b3812e81b3116473b40bd80a63e6477c409d9b92016602980c11f320e3201fc03f034e003c0a440438f420ec43b5403f9cfe117c01c8e7b08ba39e4256805900de034473b84bd1b923a040608cc30e7e0b7438e859b0f2e0a8411940398072117406c8e01013a39540078e3302ce02f473b803f0072010c242813881b3125c04e8e5500721174021409d807204cc71c809d1cfe05fc22e8038817b117c01cc0391c0202f473f849701b102f62b4841c807339f40078e3300e200e407a8e55017a059c08c8e7f0ad2168473b850b023a38e407b85a921c904766c58cc521c903d623180f51cfe16e4872411988c603d66e480bb1cf6372408c80d9001e38cc01980d119e233cc2428497092612547008fb701ea1c7c0b281671fca39548b183eb07c639cc73a85af0dea3a0a08cc4d901b339f4294920d1cf101de22c8e788087372473c84b9001e38cc06880c100ee1c743918f890e9a010c0b2816711023802021c4b901a2117c73b80d909d63a049b98e830d0a)) (q (ReplayFast.packedGroup 6 0x17ec000862e812312f4119408392a2194c4a7406fa55e03b2036c3e905d101ae50988e500ea259202fc21705b90016044800d000a02440ef805f018e0e2442381cf0caa01ac8f0883280d70014006809100be153c037806b23ee3eaa002c06f010600140508d190fa10016035806d1ae602840068005014e0ecc1c040a780be0e14050806f01ce223c05380c70fea3ce485580770a721a848bd88c91105039e68c806e814f223c90f880a8143336402f406f800a01bc3d681df0f5e020c3d3805f243e0282037c005001a1ea40ef87af01061e9c0538be705a61f0c037806d03f208043dd924113da1f02053c0050106110c3d340a19f4a1f0a048c00503be01ac3d780910fc5020e05080a7010610c2053c05f0e02020c037806d014e3dfc7e081cf09ca338c43c85471a0a21aa053c06f0ac621da050c083000a01bc0508edf0f69028668c808303be01bc76f8832812335b4417408380be00140af80830142024405387f1111615bc20e91d0814f34b468c87b08123028402f800502be029c3e088b1221215bc04840a7814e017c073800502be01bc035806d022a4424322856f0ae21edc03b8d6d1a1a3f041c088830442073a08ac15f00de01b4447856f1a1a330444e40e78dfe1c0444740a7800a017c0af8d190f8644247de83f48143017c002815f03be210c3f888470dfe442432292e70ade20bc7de88368107017c002815f03be01bc0368573175a020c4218f7f108d020e02f8573000a057c32591d1175a020c3f887c1012334644454083800a045202fc43903be213400287c700d605b468c80e91126422c4378d6d081d001600288b5000a1114002840f000a017c3ee800500de01b445a8d0d11460854696885a80bf001403683cd084100160ef8cd9010601e402f836f0142017c002806f00d6385c0bb83650121028602f86bf000a020c037806b00da02841ce836f1c2e3a5c0b98ef11cae0d541e881f304de3a9a050c06f00da02845b6836f1d2d028603783711d61017e002808300de01ac0368391078a028405387c90ffa0e9c7508e2102f6039c41282d31d560adc02f40e780de01b437f8de91036343441140a7871e028640c8ff50ffd024640c914b0fc50016872806d000a02440508819014e0f143fe83a71d450286048806d000a413405080a786de3a62050c06d078a1ffc1d68ea2800b020c35a806b061a3bc47798b6d04e6471c05881510ad62fe435f86bd02521e0c0e7800504ee028437a8e030c0a387a050ce270a6637f2002c08304e609d40fa91c70aea029c27e830d00de01b41488177000a3f0c18985f7088e343423840918b1a0cda041c0a100d601bc0738083084a37cc6fd80911c5614ac2ab8e2881cf024404184250142039c0ba806b00da308c0fd89ab069d07ee036806b1be637e470785c10a66382a0bac0a100d601b46118083084a1ad40ba8fdb078a0e5484986bf07c105d603580a100da38440488e0f0dea3822073c083084a471a048c4250b39020e0a580910142020c1cb909308923fc2041c363014210940488175042a160407382f3014e02d474981fb01e6424c041913085e71f94048417580de01ac0368e0d04d2052c3f24091884a167418a806f00d60284715806d1c1a09ac0488e2105e605d218acf33084a2bf40fe8314889301ac03683711c0d0bce037806b0dea12fc7164175814201ac037806d1c1a0e5c710814b0dbe10942d184491c56442417981751c2637fc1e888330b1220da224c06b00de01b470691650b4638b437a8e2a884b054c00684490142192c36e857522120534240806f00d60d3c23884251c4211b47164425889211c421280a121ca113a238c06d104634ec3f7444f8dba15d4884834f0c9608540a6848100de01ac036844f1c46194c686889c889f1b742ba9109069e01ac22786530b1a38ba236c653089f211c1d0882488931b742ba910906290cde41b806d066d0e3e036838e8143028437f8085062b34b418a4337871e09c218ac06f00da213a050c17b0d6a028420e86f284ef381471786051c490286037806b00da1b7c36e80a118460c5461c40a19b061b7436f808512ea024413b80a1016a11fa189d23504ea0c4c19b444780d601b43e9883b1ae622720efc1df20fe111a18ad19f0629111e45a81df088b13943f888ba888701ac0368284887321fc037856283bf10e40ef8aeb1fba21fa21cc1df086301bc2b1887283bf01ac0ef86b50e06225400683830702153c03b87d701f647f21fac5750ae21eca1c1c8950a721c0c1c183f4884b0e048a58270883b00343eb41df801a1fec20e81df02a61f1a0efc1df081f00343fd41df80d610943ee8d6d10de05b420781de884b47ec437806f00da1cac45d8f7f1169108669d882a883b452c415440f882601bc035806d1f7e228c91c844310b50f3613c8078876734643d443918dbe13121b9c6d307010d8648f8b0503662d6218fd009053d0be638389fe853b3f7c56a426598ae31643794199833217920c6c4fb1ac9043e9b490a4810f11ec5d24045888a11242be8023008a110c323810f1fa6021a0b5c00d07c5035e2bf85b10b5a069c29c8183237a01c424440bd853a0f5204bc62901d901667ef82708037163400d85a924b6195c32c86fb1b9616c41d781b11a5a19d404b8165070e02f4247816d00b24dbc0b540bd8b1a) (q (ReplayFast.packedGroup 6 0x89c0c081d902ca4c4c6808c75193e1d842d480550112417c00840038d321a5430c85fb001e2f7462a8c5f189a339c38e871f1f1e3f947eb8c511492003c62a8279051e000c3cc8ccf090a44346314007805e003c37786e70dda001c22e930d1816350c6d38037002611cc66f871d06fe02cc0078d43025a32541228d07026e32fc04c833b0186443c6ba8187054a014c29587831b56367c3cd8cff1b6102ce0078d43025a32541228d07026e32fc04c833b0186443c6ba86990d2a18641bf852b0f3636aa009c0071816003c6a180c3261a00dc22e8da7005e07e435b86bb0a163edc38e871f1f1e3dc4059802b048a429468385fb054a04fc116801317ce03e2059c00718164c3401b800f1a86030c22e8da71f6e1c8c3bd871f0ea63f9428584bb005e09e405990a50f060fdc6cf8423199e121461e80cb09d616a42a140b388ba369c986850b01d2302c01b84bb0bf602cc64a81410a5636ac2dc870e8167003c6a180b3201d001e01786ef0dce1bb46058461027611cc00381351929001e6c9815d000e09146834007801e350c06191a50e3a14cc6d58f9f01aa001c6508db1184235d20aec6990d2a3de2059c1310d720cec1b48349068e04fc1398cf507a2327a017c02f17e6353c0ae8d5f08b2354405985fb0bfe358c0e1c4bf03430b1c33640b39a9e11646a8800f1a561adc35c80b326d210046aa92730f0a059e393939e8167003c69580c31a9e124405990531aa905760078252827f0a9499f8cde824f1ad4607402f805e003c37786b70dce1ad435c86ed0d7634ac5f98d63055200dc1298d5f03ce19dc67387d50e3a09e47c4837926e609946a8845d1ab2142c069c089172500be007825301a612fc163802f024e04fc3364127882639942a98460805f0b1c0f380d30826003c37786b70dce1ad435c86ed0d76049c0ae822714920de40178d2b17e630a4688826504fa0a8423081650a721b2c292415d801e1bb4727829a824f049c120813f8bf6003c6958bf31aa2355401b8dea824f104c37786ed09521adc35a823d1abe30a46aa84871e2d034e0078f0504a502ce6a784a1185102b601b803519a102a606981a080c71bbc37386ed181632fc61e8d5f00c604ec0b3847281372bec3298af8807f302c3cc8c3c807348646d5400f801e134c05980a9016a1bbc35b86b50d721a6c26a84bd00721f941028845116615b4044821901da46cc90c83370c4600fa01cc6ef0d6a1a6c22a84c1099215b40449219181e36b2007c089001e154c27284e701361bbc373803905da067c0e240398d321a5434e86b501c20bf4647815d1af61efc01c8c0f138a0e6c06f8d78801f003c05680890d6a486435b82ed0d761ae42c6838100ee2ee44dd8201244e24fc0a98290815b022404d800f0d6a1bbc34b86e70dda169460380a51fe235c406f812f0f7e403c05c8c91221e340c1238d5a814b0db46ad400f81361a5434e80b1001e0db4261812704ce0d5a007c09b001e091c124819d014a067c6b88c071a06337401a81db00ce403c38e8c911f1e08aa052c6b905961ad435d834f029a055c04480df07a609cc1868b28801f0294058888d052e357c5f98ca91a9603040e181a3015a04fc640853908ba117c074910f1aa2353c007853107f2090c665850f078d070e6ad819b028e320422e81c2852f02940588c77034a0bec22e8c811ab6070e2998d508137026c17280b30b160dfc0598d5f05ea0b9417b86ef0d6e1a6c0e188450c2215b414b8d5a838702cc22a82051165026e1bf86e70136070c0ce83f0869f1ad428243378d6a19a46078db0856715d4325808508ee10ac254426b87420f92090c3a71e3e04841e990c921fe0acc062859704b505d62bb8174841f171c88d8f490a5e4322002d1010009080e135820f04050c569578c17089a03b204ac303012a4112189c1b30b610b862e582e0817f02fc14082d8861b4ddc7f042f388223f82174c53b04e5043e015810e83af0dec0eb42dd95de08044f842b78a52394a0cbc1971fe101362e986cf0c92088c016804d0bf10a766f282ef042e325c127407fa5e63aec2e986cf00fe1fe2148c0590701088687f90c9096e0e9c18083d307aa2f9c78f80c50316088213bc08901d909ce1398b1101122c4c587865319b2496c03b427384ee09cc5868969161d09de272858d00ed09d698192a484e7437c0448b1283e70624153803d0e9a07ca137c451041e11e2106c57909ba03620b1c20d02c624aa106c21703f20034510927f0539058e32084c70052085c4d3821d03f2058c26d84e909aa2d2491e8257099e08320b1c4e51626003403b86411442085c4d3821d041607e426384db09aa13a40148b491fbe2f9c56a8a8b062e0f043fc892b201a43f4289841302c5001600283b680870014021425b800a309a11fc0051f0d08ce0028c188443001487141fb800a1c420fac0050e7507ce002874883bf00143cb4017800a005a0e7c0050e29063e0028f5682f700147ac40e38996063a06ec5d10d6e1b0407180dd0be21b8c11e8df1217a114c6fb40dd8ba248bc36080e3103e10bc22087e9202a174435b845b01ba37da071c5d10d6e1b049208cc921de126421786e3106a490c22d80dd0fb608fc21f825a81bb038c06e417588a211d428f4115801a3f7c51640e7973a491c58f40c7819a1efa053c6750143) (ReplayFast.packedGroup 6 0x3c5f78039000e12142508bd900f61cb47e4901124e630342fd81a0807f2fa42f18bfa807b00e401e845d0072000c00786990d2a1bb430b803f00c60a6201fc003000e117401c86950d32185c01f4063a50a1dda01fc00f0d6e1ad40008f23007d018635a86b7001e1bb415f8299000200fe86981271a8e339413d8d26807b0b1c7dd403980060192003c0391816000c0078d4319c2030c22e8d93000e00f48788db10686341c162877f0472032c0318281187900f622e8d931b5614cc64a81351abd00e634c86950d3a1ad434d803d097212f42698309011200e201ecda71816000c01e803f001e350c67084611b26030c01a8fb70e3a3e2493991551b3d00fe01e8c0b000e000c00784591a86338401780c31f6e1c7438f8f8f1fca4c5468380611a46027c782803f1b6218d46cf4061858a003c37681ef00c2032c14f8f2480c308e463b80be807f003c6a1825926be121403d8c3c807b302c0038003001e1bbc37386ed0bf600f422c930d1a8600bc0618fb70e3e1d4c3c184571b3e007c1fb803f08e6142c2118485090e30f40658fb9033a1eac14c403f9b3e1ae435d8fc702ca0f0c0bb8c3c807b000c2fd800708c233840078d430dda2e2c1278777136e0a64691875b17ea09ec242803e80272ff460284bd0a52301a003cc0b0026001c001800f04aa04f40078d431aea00d429c86ef0dce1ad435c86ed0d760fcc65f818907a204ec030847302ca1b349bb401380063382003c00319c2302c01e8d93006a004c01e85fb001e1a6434a80bb1a8635d430e88b301860a9c00382c71f6e02b4067871d1b563e241ee92731b3d02ee01e8460815b064405d403d8026000c01e4049820a2e4201ec00f1816350c6708d751b4e030c01a8459261a3edc39187250e9a1dcc01e8ecd049e012411d92c1197e1dfc056403d99c200d40078d4301863edc39287730e461dec3a686ef0dce1bb42d484d9007a11cc2858542807b00f42dc812b017f36ac2958c94807b00d40078d431aea1b9c1f9803d197d02ee25982328167003c06185291a69004e0098669000602b60078c0b1a8633846ba8dab1b62030c01a82a7032212dc119409986a601ea03ec00f018602ec6124065801e093a009c4bd0b0a000c0078013005e36146058d4319c2030c03280cf0efe16e427584851f6e1c7438f87871fca1d4c03d8c3d1cca367c1fd842300fa11746c98f311e1501f600786ef0dce1bb46d3850b08e605f4523813707dd01960078d431816000c67080c3002600bc65f8fb70e4a1dcc127800f1a8635d41e882a7226a02fc6918c3d057e032c048404981861adc35a86b90d7606241e88731194606f413981650a82016c1008a02807b030c35b86b50d720a9c0c483d1194606f413980bf02ca16a42a0803d00b60d842f0906c807b359c6188ca30e62059413c9136805f02b45fd804117d1004e22c8003001e302c6a18ce11aea364c0618035000e1dfc2dc85f31f6e1214250871f187a3f9403d4007981600d40078d43054e1bbc35b86e70d721bb465f8189000e12b46cf93110802124461e804b00ca11ca003cc0b001e350c06182328007000c22c802f048a1ad434a86990c3a022407686691b2a4daa001c007000200bc1b68049007a000c00386b70d321a5435a86bb00fa117409a813d0c3a002476d80ed01e202cc009917680fb001c23084bb005e0db41bf8049007a000c07481f90d6e1ad435d807d013203b40598be7001102ce35b86b501e902661ce86ef0d321a5434b86e70d6a1bb430c80df025e0b0c8078803028101f603e836d03f21ad435c86bb02c22f9c472407d86da0dfc35a86b90d7605949bb83a702c10126122802e807b00bc122802f007a0db4807403d8006001c01e80e9001e33b467c8beb18ea33d49cf871d1f12012476d850b1a02117467d853326e6340c6108d0a80931a6434a8098807b000c07480070d321a540248c850132003c63e82a517c200cc6428edb007a11746458603190604fc0f183408093000c003802f001e1adc35a86bb00fa34bc5fb8d67273e1c747c780b300123b6c2858d6f08ba04f402486cb01d902ce07486990d2a17ec30e86191fae117468a8d6f02820b0c29580cf033235c203ec00301d21a6434a807d0133187430c845d0fc101f60018007005e1adc35a86bb00123b6c01e845d027a09dc024c6030bfa2ff46be8cb30a12446c3a0403d81d21ad423081410976033c03e800101da18046d4850b1b0d004e007801318fa32947c08cec8027030c9cf87230e9a00f4637910f193d000e00380030d6a1adc35d91730011000e017800f0d321a540ae845d08a6091430c8003025a04dc0098bef1a7a31f46528ced0182443c69780490a5634fa009c02f02ba11742298245000604dc09686990d2a18640098c0517c20264024852b180d02665f28beb17c2003c34a869d0dce1ad435c835d17ee0fcc9bd833d04e614f45364049859206942c580e2802700bc0ae845d08a609140018137025a012434c86950c3217ec0fc80c3273e1c7439187251f1e1d343b98013013202cc0f480db005902ce061800f0dda0a6c68e8ce918f2032c8878d150dca14ac68f409984f2003c37786e70d6a1ae437686bb04ae0a8c7eb829b05b2340464f80cb07a233d437285c3065a0152009c0c3026e04b402486b70d6a1ae435d849b06da))))) (q (q (q (ReplayFast.packedGroup 6 0x364a003c00f1a6a14cc63e40038002001c27286b50dce00cc26d802f0026003c37786970dda11841bf836d011200f44a692191a7e363c6d58d711b36030c15380df095a4b0c001812f1a06029c3bb403d80021a6c34a84db0d321a7412c8308806b14cc64a403380660002003c001000e00ce00786ed0dce1a2c018c2c9033a2472003c00708b200040098031006632142958d6e8067001c000800f0dda1b9c3458459005e004c0198c891a66030c887836d0aca33e2019c00100261164018819109b61394029800f0d6e1ad435c80370066369c6a180a903ae030c153841b1f6e01dc38e859103bd00ce000801308b2001c018800f006631f42958d3c8067004c01b800108b200c40c8869b09b6139433a86ef0d6e1ae435d80c3054e339c6ec82330e4a09e4257878d014e043c3c18cd70ada178c20240318d72139426d8675001e1adc35a8d3f1b4a36046b882a7015200dc1468089022202943c48010800f000400786ed0dce1a2c22c84e9005e004c33a873d000e34fc6c08d7119ce1c943b987a1026232ea003c0010cea004c01784e909ca003c37686e70d16001c0188131195900c60008675002600bc27484e5001e1bb4373868b000e00c40178033026232fa019c0130002003c017803302623292019c0370322030c1538ce704661c94257878d014e04c43c18cb6806311640988cb0800f116400780c1000e34cc39e80691ace41dc3924007801e001c69e8ce70e7a1c9483b8d6e800f003c35c86bb0b560e34158807707021c8c078874d000e04b462a83d10e7a316a017c013000219d400786e70dda00bc6958d5b006232a42748033006a11646a7868b071a1c9439e87730f42352a01acd591ab614a46a8403389d2003c69580530cea1b9c376845d0d163544259873d0086352a018c001005e04cc6ac8d5b0dde1b9c37684e509b604ac13285291aa211646a7850b241a4d8a017cd5b190214ac2998d5908ba3542009cc0700262f84017852b180900be603801317c211742998bfc80272fcc60386ef0dce1ae409a8131025a30145f285c317ba16ac03b85290a162ff422c8bfa800f062c29040038f2a059a000c00f0d6e1ad435c8003000e00f4009802f17de301401f824f00024b04606867704ba2f3a000c003001e001c009802f17de00fc12786b70d6a00045e7867703863032017c03d000e004c2308003005e003c0188d3d198e34cc2f180670e4a1e341278033001e331c2f184bb0d6e1ad435c86ed0f06115c0548d39003e136427390d5184a00d414c808a806717ec01940318006003c1278003002600bc06180071f6e1c943c6803d006217ec96080a10cee33946c385e30067000431640318062000c009802f000e1adc35a86bb00123b6c00080330cee0aa45e787d50402011a019c00700061ad435b8edb0d76002401880130066011e1bb8cd08073188c04b4033800e1ad435b8edb0d760024018803d0026118401980391e0a361a01cc50b0d5100d600780628067000c0078013005e030c7db871d1ac2077403181c31a4d00c60018013005e030c0038fb70e4a1e343b9803d08c2336c6bf85e3007200c401986771e0a36a2019c6b70d6a2f3c118808f0eee3472018c5fb258218ac33b8da8802700f400991551b3200f40098c05001e34f40018cdb006a337c38e8f8908b2363401c800707fa37ac80885fb038636a2009c003000e116401c8061001e004c02380650eb600c403d80c1194a1dfc0598d3e8063000c018800708b200f49878165019601943ad8047002600e40308033006a337c04c87230e9a02446c792f91c6e32cc007813104a900ce06181650196014c22c806119a612b404c8033189605f464d939f03e61c8c666874d047238dc66e403180ca1d6c02380130006001c22c803900c201f403d809f19a6306c0188098813f1bb4007829f0d6e1ae4473875b00c21ad435d803519be1c7c7f2809918660a041a6816526ca02242928c608133003c0568dea80f7000c003803900c2003c69a8cc7006a33dc29685fb18fa0b9c1204065808e004c001800708b200e4030800f0d6e1ad435c848509b2133425087e500fa06140328d35198e00d467b91190c4602a2032c07d00ca334c60d84ad006208cc6f582a9054e17ec2948ce5199a308466e4065806a337c38f8fe500f630cc6f585fb0bfe19b462040478026000c0078047090a12442508cd71a72026461b40478026000c00384590072018401e800f0d6e1ae403280cb261e4c4402381651b12335c69c844b006a337c1fb871d0e463e243a690111b4212fc27580b70b5207040c29117196d019635b86b911ce004c001800708b200e403086bb00ca4d9404491550dda003c14f86b50d721aec66b8d39186e318c140852480cb01f4007816500ca335c69c8c37023e40041a640658dde1adc35c840100960192009c003000e116401c80610dde1adc35c80131802100498884910096027c032c8150305018634c8695058e185c030401380ca003c5f7803d08b2004c37786e70176032c9878bf509d602dc0b282790b5207045f285c3037606945fb40bb80ca1d6c22c8bfd00062fa40078bef00722f6404f8165069a1cb47e49273015b17ec9428240813f2fa40078bef17b20a04376829f0d6e1ae447386b50d764d94044852517b9019622c8bfd07fa00f4009800317d2) (ReplayFast.packedGroup 6 0xc5468007007e2a441c48fbd14fd00fe00188af1519000e0038385000615544538a1d1666161454a8ed3152100f628d8358806f48dc01a80071bba00145cd403599b2001a018c3a10bad00be6dc8007811200bc5d280370062178c0fc8035007e2ec432282ef053e01c4003848f169d00c60178ba5000e2d3c0018031005e00f45d2403f807e4a5c5d7403f806e00bc5d2800d007e2c7c5168005152e010e0fc9345007100fe01b81f9009e00d201ed0a1175d00de5d7802f174a17240068a2d000e2d3c001832d225e17a40748b75082615348de4035801a28b40038b4f005e2e9400189b104020c9c34785e90063104c20d925916e900be006802f006201fc5d78bb1062a2c7c017803100fe2ec45168035000a2a5a01ac02f00622ebc71f806e80632ebc0178031053a2ec2018c02f255e03b456e831509ae2c7a017c9b1005e2b745d7800d244a28b2017c031005e2ec43de8bae8063000c1ce803100f222e40014031805e2ec45d7865313623c3458f402f8002000c320926f1362000c56e803101da4a940fc8baf20e62a5c7ef909f1459001e001803715ba001c5d2821523122ebc4d8829301d9001e01b8add000600f454b8007163e00bc4d8839f0069001e01b8add007a2a5c0038bb100062ebc01f9073136100fe1788427257500f600080071762190c0018581007a1c1c379803f136202141788f8d076100fe00080030b0200f40038bb1175e1c1c32186f3006e2b7412f905d145a0a2c1af8d12807b00dc56e8b1f0742000c01789b10b2600d2017c037005e2b7201bc003000e2ec44dc80238c860214171814b09a1004e0008643042a49ba003c00300262e9410a8647251e008c219800723921fe2003cbaf13622b7400390ef03f20452011cbaf0ca6000c0098ba5251e08544d880230b8a174c2ea87f91b8a2b72011c0130eaa2e92009c00d145a004c4d8826d2406004c4dc80028027004c0068a2d0072000c042864b00460a6c07982cb05d609240fc8b1f1fbe2f9c1e98add228e2a5a011c2571daa2eba009c0030046004a01ac00d1459008e08c8bae800f4ccc07640038112001c0118035006e2a5c5d88005000500de0038089000600d40118f6915ba0c5c5d88baf0f7a38fc1ce851301d9001e66c8006806b0034003808919b228b2011c4e5000d000e00180070112336458f400f80460c7416d4007800e37740074033841e0882007c003001e022458f400f801e02245ce400f811224d490c8312800f001c007803315b6000c58e8905126500ce00180070066003c55d801b121900ce0078007001a00cc46c801b13c900ce003800f0066463447f4033836600cc00289031b722942019c1b3000a240c52882cd15b9003e00683810006001c1388f691629001e00780071736000c58a800d000a0e02007c00f000e00cc001800d006a48cc4fb403580060c049198b1d15ee09cc1c488af1631001e0078007000600344e98a63151a2a540d98a93216a3cbc1ec896d073a0b2c01a825724fa2a449578ed5151d00d61cd82ff03720c9a019c003001e001c0448a97163e48cc5ce400f800e23bc00688d9000624340028932800f0c5c1668033126a1afc0078007006d003e019800f073a1ef44984033801e000c1668033163e00f41ce87bd163500ce1668317006a2e7435f8033001e00d41ce87bd173100d601a82cd001e000c18b81b31e5e0e741d583a90736095c01e887b175e194c31d816901ce17342e780ef01d60b5c39a823e807b1afc18b8032806f45fc1ab4035800600344fb8381059a28b435f83171e5e0e74019d17f06de0d5a007c2cd1b722ec2003c36f1269000e0078007059a000a007d0c10005001e00783b9000d003e0038003001a28b449a800f15ba2e7400d8bb10c8a1c1c1b4834b073a47145ba859d2432128c6ae825718da074a007c00700060ed45d7800d145a24d45388bb1062e0e6c12b86df0ca62d542c18ba501e2024c324837516e9001e0018007176229c400780ed006326c456e8293175d00be006905d1459003e0038bb11362000c2378add001a28b4007905d1749003e13a8adc800f26c433a800d145a000c0038ba5175e0f6c07693331c7e2b72003c20118e23f7c076895715b9000e0068003011228b454b800f174a245c0018089000e2ebc32983b90125004e0068a2d020226c2007c0030112004c5a7800f136200345168a97060224d413683ff06722dd2009c0890006003c4d88935001a28b41bf8a9706024034209801316ea00562a68d45064a11f2009c0f1065607e4664805101c9003e1bf824a800f000c00380891761001e044800f000e000c5d28bdf0006246a007c007000602245d88003152e24d40ff8b7501e20c0476c832a800f003400180891459000e44a8555070623340068381125a2a348ba80768003000c0cf800109ca183a001c02f0026014c0008675001e1b9c37684e90006117422f868b000e34fc6c08d8f1b5600dc1fc8ce70e3e1c943b9878d014e0054648813b027a319c65d80d50e821e840fd833b1ae214c40ec830b059209040f28d02802b003c69f873d1ae21e840998cba800f003c37686e70d16117433a8135027a001c019939f0e4a1dcc3c680a7002a32cc3d080311ad100569cf87250ee634240618053096604342998c7518de062c3d08fcd190a005463c4033806a)) (q (ReplayFast.packedGroup 6 0x54028857517222be45b381c9001a1fbc05b8071091e3b2c20992b3001d02de56b818280a3022400a805101ce2f0c0db80b700fa2d9a05bd32b0029014604480150e562f5c57c894f0192005436e805104210056044800d0fde272c05b800f040200540bf40b78112005457c800d0fde032c06d84e517ae037c55980b706060cfc48386fb20c608a407685850c9e461467540df8112036c2728bd701d60e7448380de81d7036c69280ca81b7022400a81b701b602dc37d40db81122f0c06d8bd7115e037e1ed80ec81b702245e180cb020e02747e840cb8112005400687ef0196035620886a915f1032e0ff8089129e005457c8bd710d2032600d8bc2802b022400a8bc3018b00bc3d28011188500be37c839d005d005604485a9002a0ed41b488df036e1b0460e85be802b0dfc04480c51722005479587ee802b02240628b910b522acc03c894f13960c0400a800f04020cac07480470a9a2d9c677847c802b02242d48079129e2acc18080c51722272c0818bd7115e03b48ac8b67201a104c00a40c5811216a403c8507001a0bcc3f740c397860bcc5c8407d8216035a024c0891fe62be2008c089001a0bdc03682eb010a01f40078201002201241bf80c310be210404140c38aa60042042c089139a194c4e5407d81120bdc024807d181e174400683bf00d9004604482f7009200340368c0f002217441df807d81120bdc607864f24a2003403680e901e2073404140118112003417b806d0092303c00880e901e2020c1bf83bd03990046044800f05d645a4104820106fe0ef41958301002101b619183e280c30544001405d89f6000a01ec36700b900862ba803d0c96021403e80210566018418f806c815b03a485f40a98746000a04ac03d05f102460a5816f2125021e2b6800280bb0ed42c7405b839e1d9a01dc545007500fe55a8ab324c229f201ec6e10581003e01f805b001e00f457780950b3d016e4a380c300b62e1c078803d01b5016e02d894700ba270c01f8549007a3f4c7598413092203d202ec03f001e0ee4598405b9696000a01fc03f00063ffc5dc403f807a2bbc5dc805d128e006c5e7858d0186003c598803f15522f344b48fdf039603b201fc03d1b962bba01ec05b001e2cc401e8947012201e201ec03d001a28fc06a851700062f345c384f71dea45c45b084d9015100f606a800309ee145c5e6800f166200f401f8ef511962d8201ec7090aee075442a85490079016e00680c9179a1b7c0078b310006145c27b805b1772021c01f88cb01523ff46438fac810f2f3400185170435016e0078b3100a22bfa007c0c3018a032c1e7800f1772460402d85b0801f1394062800f138602b45e78005204e2aa41ce83170a26145c76980ec801f032c4a380ad018a000c5e6851709ee3bd45b080871772037c0788b87234614e400740df8196251c1e780c500062f3428b84f71dea2d84043805b02d1032e06580c5000613dc28b80ad0dbe2f3403c8ef516c2024c07740cb815a1b7c062800301d6037c05080ca81df478c5e740eb818a145c37d40d5801a032602e8947147e032406a8b8701e20cca06ac54d0ae213ec51f86dd1f560aec07480ff01d503260628b310e12075458380c506322cc2062c05d128e031406a81a7001a28fc06480ef170e469c420905f22d2104c0fc8aa90a720db49a28429024903d68068b6081df003451f80c5019213ec2b785490576417c554836d065a07e4818828681d7417c1948aa905fe02ac09c80ec81ab030c062805d128e05a4064c05d019103161e7805d1772016c5cb40ad95de00347b48a3e80bb02b402e815315dd017602e8b3107421bec2cc859700ba2cc41d085a902ca227c1ea83d30df20314154825a815b01745988bb901be3ff202ec00d015a035403c805d179a03ac554836903922bbc51f83031772270c822839d07da14fc91d858d1d3103ae06a80ad00f22bbc51f8303138641c45e640d5815a270c1e780951552003451f8301179a41c40488aee80430acc01040ad815a039c06a8bb8815b1c1c0564091829602442dd8c428123039c2bd809126161932073c70903a213ca04acb310aa22cc400689c3147e2f34828809515dd038e9258fde81bf2ee41e78abf0147054c06f403b822e028c20c817900761e4c50a40df9ffe000a06dc6a915dd03565e7925d1799021e1e78559010e2bbc36f809301972f3c8f18bcc8193251c07480f121162e1a043c387010d02b632280ac8187003451f40bf862e1b7c13790148177052c0b7839a80a3192c2bc8050816f2acc1d68af881673f7c0fc80c88003000407e40ad800203ea055c001093d029e00082de814b00045b940a1800243d204fc00103d5026600089da812f00044c040938002182a048c0010eb9023e00084028117000441a407d80023bda03dc00124dd01be0008f9280cf000490a406580021232031c0012151018600083e680a300048534047808e152c85186a30db20e14023c4d90112475c90c8003086e15f42a6851d09da157a01fd21905aa2f3201bc573000500d67aa827b071500be1bf858e800f21540d1854906fe050a001c00715d6000c01a8b1524b6001c6ee8003163a194c58d4003801a000c01b802f13a500de0068003006e0cbc5154037800e02ac0038003001a287491b830e800700dc0038db9000e000c6ee8a948007) (q (ReplayFast.packedGroup 6 0x4b427780bd8d2601f617f813480cf01f41f192af00cd01f6037807c80cf01f40338277002a059c8948003042e192493e8257098e054c144407d83421b74098807d09ca15bc06c80bd07c501f603e81e1825a075e7de838080fb019c0b381d7070207842c6807c83c3075c1c081e117be0f8c098801b018507861c08131231a04ca089c649020e044a0ebc1a109f628ec0d08067042107561d087bd002907161c08905018506860018131034206f65ef84e5026649241c041a187c604941c08131077202f609984d703c5019e00a80bd00da068403391e1000506de805827680cf083409983e30c922d0c09786f9074204c40ac8e3f04ee019c6bb41a1817a05d61f18125070102f610a80c317be13940378133070224140984095802a04c4839812f038a005404a8131002a4a4409981c507b603ea04ac06d0a2a09da037c01500fe003c2e4806f012a095c05e800320aa136c0b340bd97be01bc03f800f002a025412b8b55018604cc3228001070206cc05e409597be003c06185c90266191404e839b05fe0c5c09783a721921a4c2c281ed02ea000c6fa84db000202541c081f92422345a0bac6df23d213c41c08295025901be0a980030dbe19140378049025a1ee41c0415d83aa02241c04135a3fe4b72095c167028204f40a881d703c1049e0a18125a4ba0052090c3a702420f52091c00d02cd019e2808066823f043c08cc13703660432081c119023e040c725411f8bfe13fa08cc2b71c9614ac7684103893a14ac3008ece81f72d5400740e386060c0407640d782ce08040b7409d813a13941ce800d00c61bea04ec3970c8a48c45ef839d09ca136c0fc801500fe02540a980d6812b003c04a912f0139035e272839d0a0a1bea04ec07704e63cbc00e409583ae0f540a840638b0a4384282404989b61534024857109f63f4c15d842d02b20e92028c1d7172e0502024c5050006012400a4021808e0254010800f00a2018c04e811902fe372c0c0409d81ae00cc076918d01f9018e0288021001e018c04e8167006605da04ec153002a000c282871280c702540a8817f002a419c0f24051812a0144031809d01af0e04051d18d0261027604a805100c602740a0918d01f1027600a8021001e0254322805100c615fc135827103b2496c3898199000613ec80d891880c70544099817f0302163435480e901ad014600a815300061414024c4f71dea3ffc0a04021820e3aea00ac09d009207a400a8ebb0249005633a80150256028c010904d01f500860f48051004215c427d809d0092192400a8063008b1c2c3248044814707a402880210ae213ec04e80490c9206dc0f580458a9201140ba82bb0405008600180210b2a139409280a31da609da051c09d255e0126007809d002a04ac00687ef00920494051803101f5028e02880e3026a15fc04e80a70146047a024c00f001a1fbc0718135002a04ac01981230092040c2ca81e481c70054095809d00a200cc0918f6901f6038c2bb80a7024a152408185850b2a312400141038df61bdc1ce916d0341038e00a812b023e06dc189409d802a04ac081809d024a038c09a8127001e0c6c1a2412781c604d4093815d02060054095809d024a0b4c0288bff216a07e411a811e824f011c028409d80a2011c00a812b01c604d4081815d09ca464c08f4051801a0144081812703d204d43f791a70826027426c92b302ba4874007409d824e07a40de809d22d10146093801503d204ac09a800d0fde01448d3922703f2104c00792a1199204940d18f0c81c7040c5a5800301c6054c07d40e3802a04ac1d083d3001a038c3f741efa312003a0f4c1e903d70d1400a812b009303ec1d0804883d32d2c0f2c1530005078e957827681130224984403f811200fa007c089001d026e044809a82c702240b141df81120b720edc089041101ae044806a83b302248d4416181120582041c0890105075e044836083ab02241b941d381120af20adc08902b507460448524839702241eb41c581123dea0dbc089036d070e0448b828383022420441bd811210420ddc089183d06e60448212834b02241984105811204120d1c089181d06860448c08833f02249bb419d8112462a0ccc08921d9064604487f6831302243ec4187811222da0c2c089109106060448ac482ff0224594417d81122cf20bcc089169105de0448a7c82df02244cd41678112284a0aec08916cd05460448b04828702245b4414181122d6209fc08910ad04f6044891e8277022449f41398112254209bc08911a104d6044894e826702245014131811227c2097c08913bd04b60448a208257022459d412781122e42092c08917ad048e0448ab2823f02245e14119811229b208bc0891515045604489a6822302244e6410f811226ea086c0891319040e04489ca81ff02245e240fd81122a8207dc08915f103e60448ac881eb02244bf40ef81122bea076c08914b903ae0448ad481bf022441340db811225e206ac0891229032e0448908819302244b240c38112239205bc08911f50076044892a802b00541dc801d004302240018fff1785007600a804f003a00540108571040e048a010c02103f20d14028c089172221044a7401d80a200746e640518112008400687ef018a030a010c15301120144010800d01aa1fba010c08915f2005405b8021002a02cc3f740b78112) (ReplayFast.packedGroup 6 0x11400785c9062e04d2029c045002a003c010813902fa01fc71f8277001a000402981bb01a638c47fb80ff09b20692029c317002a1b7c023814300a615142bb912900ba0aec11780aa80a7011c0a1802101fe1634389815300a501fe022800f02fa14dc019816a808b044c022807f002a38fc0f1407f802a0c8403f8067838a045a022c07f064200540228317017e06da022c1c500421b7c00a811700ce054c02e80451981045e06982731686045a0e2c02100020714078905f065214dc03e8014838b058c09c41b9816e045c0dc84db02ed06e606d8ddb23390236046827f02d905ee2c1825722c23fea0b1c0b7000a03520a7c17901e204f203ec68f00f9052e8148014829300340e24071800e01c40be81e501de074c61785371ed2427c1f14071890a00540a4846909560fac0388d52829300540699299028503de82e800e8177161437b84e500d902965a18014812f05ec0a0408f819603ac8c3827080f7032c07880ea802715ec2bf807b0de2004c0478271037216b2047c57b00f6023c37d83a102fe14ec2d6408f8afe01ec378801301d64134139407b8b2a058a009c1e50dbe008403c80a5002a0284009806780ce478c8d5853680cf478c0be4013801a01ec00983930245004e0a7814b0176023c0f2802102461b7c04b841f002641443858d0508c6019c016814909c1025e006807b804201ec36f8079014a00540f280bb011e13c40aa8eeb02a2059c04b8142817702ec07b8122817707940918107002a44a405d41238042048c03c41c592920f8a0dec12f074e04ca091c0f3024500261f1827700120ae2091c1e502be048c0aa8021001e0abc0af8201037a05e44cb832c837b0084746418b801a04ca0aac1e50042005403484e523c60442093c05d147503ce01089b8812f0c5c1699027073a0e6c12b907d001e025c13b927d0029025e41f8edc811f008436f8115001a04b405080d300d2029413982d3011e003c1008be7022e0c5c1418021204e0452047c6df012e09dc006812d0ba243bc0fc820b0be22f9c08b83170d82053c04740978042045405080d30dbe195404b80a504e60554007814f098d0286010807a812f01dc4a181e480d3008403c403f81fe043c3c08380804713dc04884690aba446c2c380fc804300841ce91ed03c900860108097004613b451d402380d2003c011839b05fe300c00a4023804207940a586df014201a40078257002a1724011803e817706b48f04097812e0e6c12b826900d2003c36f80210142079405d801502963bac5aa84e1035902ee00a84f11daa034a04bc1e50042039c36f80a106220c5c000809709e209cc0698005022d02660d6815121fe05da04bc069062200041cc831705fe079400780150b920c9c77581f901e6024688d8176807f18ec82a81ac804709a4270402183ca008c01f809100460bac01080ff00d2003c849840b0029024601180210e16025c01fc15f0281008e0108069001e008c0068001002a172401f80990e1601a400780210046003400080150b9200fc1758090807f481c01f402382be0084011812701324cac3854023862e008401180990e160ed405d40238b12062a010c02302be05042c48021031740b40bc415fa2520052089c00d000101a636f821500fe01a40f2818b0226005495782770346172c92782cf02bd062e95781e500fe005410a8277034641642e5863b04ae101c0afc1790df213c41ce89250d25030612b92af011b005413b81a30a2901a60f292b300fe039c00a8215082648840a1925d0281015e0bf803301f9014e0af805300ca0daa029c01509da3bac02e401986ce19a476283cf0bba09dc2e580571ba2014c0e4808d1c3618ec61d87250ee61e34794867d0031014e1b38dd100a609dc2e5833b1cb20304034871d1a1218ec7c78bdb0c0e1bdc25986f903160ab20dac0e3065106360fc800d1fee104c664800f0836035a04ac0950191001e83f8007005f310c008802e800f215407490bf000e06320d6c653028506860719056832f478c00a419182a6021a0c7c0c9201a030a010c00d004105ee806810e829b01740a9851e812b01b404a40378002032401b83e3204e0004064803707c60b4c0a6806b050a095c1ce83a1074e04c47fd812e806f139401b414d800203240a683e300da3c320a6c4df006f030c1c081b3038a04c40bd8e3101d2063c0b580370b123eb43dc855f0a720cd40964037870200dc0fe8087029a16ca0c7c3810186000485a80c882f7030c1c080010192464c0b34055870201548cb414d80ba0152001c14d0005055e0ab800282b3056400141638aea000a0a9c571000503662b7800281731b7400140819bba058a037c3df032d019e32380808003019c1f1806f00ce0f8c0988645002a0364001800100ce0f8c5ef80b90cc2197c09983a104f206441c0890307a606d40d6818e81b3019c0de83e28173019c1f18bdf026601bc948813080cf19d403681e900ce04bc83180d90261019e33a806d002a1ef433e82cb002a019c007867500da2d540f4815301b204c413081671ece119412b827903220ebc1d081eb02f604cc3748991017206844da41eb873a0e841d8813282a719d403684d902a507a600a91e3000506860738153a4b60e0206cc67500da03642b884fb24b60e042a29061057610b47a6883c81b30054033800f0b92)))) (q (q (ReplayFast.packedGroup 6 0x4547de810e802f005c1bf8012802f005c0188037006a07e40554017802e004c0188bdf006e00d40fc8a71261628a40dc839d06023ff40334037802622f400b40358026005c0068f5d034e4c2c02a4031802e24e4009401781a6005c7de80fe802f13640a180d3002a005c007912f006200340e14031828600540698017001e44bc0fc804f0025005e00a8013001a005c0608c16802f0f8c0698013022200c413b83db002e14dc0fc907306020cac02480ef000e01a2018c1110b961de412b825f01de400c8628536802f034c0098cc9082613bc78e8511000e4462009c013002e05ac01a80310026005c0dd86a900a603ba01ac0130062005c069813902d606ec19091a720be45a401a8841082614dc29c800f03f20db466481a30cd210a471a40358026005c01881110272489c0694017802a00c4021804d002e05440068133033e00d43548180806b00c4099819f0ca605ec7f084d902b9005e0098031009a00d400b8037001a01b201bc05900620e8437e8585001a00da00bc01500b6194c078832d0df20e841d480df15ee469c18392ed0b061a3c020863907f6005c3b490191ad9016e00a9337019500d6009803100a600d409b80831e1900d6006804d002a004c0218035035a02640b380f102f500d60268015006a003c27785c9017900d60068031009a4d340fc84d9108200d2026c043002a05e40098105009a014c139811500620074006812d0dee0c6c2ca800f02b21032021c013002a010c1398105009a014c7868114809b03ac00682731ed204b2021c0150062194c021804d01be032c006813115ee01ec42091a7060e0c142c18041082a073c33e876703b9013600a87bd009a0054329804307520034018805b006e02ec01a405b8026014c2778f0d0062062409b81c11ada0cb4288830725da160c0399019082a016a026c043002600c40c080d500a6043403a800d1ada04ca021c03103aa03548e2818a8063003400a8093010a0554040803102ce3da407c40318142013400780710ca600c489780430cf102860428155025a03ac0ce8ff2809b01c4049808502aa0204026933701f1013699b815501ea085c0264093810a05540408071021a05440c0800d02663f7c0fc80150ca6024c026c64925e217e4026841324420182049c1331fbe0594053800e810b0214050808500e2060400a865304be305431d4085802a27cc0384081801a020404280b30001021600a808100e2021404980a30b9207ba051c08100e2194c6e24093802a4ccc13b408581e6004c0ad80850df1020607980eb1f7a13641384071802605ac009817d01a600c404080ef03a6028c0a186a91fbe07e40388092814703bc181859307163f7c9338110810302fc034831701e600540a1807120160cb40c68276806305940098031010201a42d480a3030e05f429b83010241028e040801502aa194c78680a1802a03cc0a8912903c9020608480811fe600c2040c031002603bc0c0800501d9016600681308063062c009800d07c602940974013801a02042728031070200d400980a1014500d61c080c303660152018c08109ca03dc018805906063f7c07d8035022903ee7ef83031e3a00d40ed40f789ca03ec00980a101ee03aa07dc08109ca016407d80771b86007207dd1a701b33ef409d403189ca008c01880d901ef3ef413840d9822e0202018c023010200c4075408184e6016427784e5232205fa02cc00d00b202040868023026609cc26d80d902a1020602c800d0266104c04080130142060408e8fde8103003402c8273033e3f84272817e80b3104c00680fb0026028402c80eb025a00c408a80eb01ee190404085f880b3016400684e503ad016607d80130142016432284db026a036632284130836003c88285f904ee4c0c00a819920b2036209ac26b01f1016607d8fbd0026028409a84e500b104d67de841303f24a84007841b040205bc26f810e823b07e410092a1001d03ee07d811d09ca104c7de800d070204ec08792271082003c0fc92a0823b00746e184e500ed03ee0068023000203ec7b480ea81f7008c006800101f6045c03d8fe0822f0034018800081f7008c00680010c8a09ac272827081431b7c05081230dd237a206ccebb00c221b205fc05700a502ae7ef807b0659029e5aa86790cfa09842f1835b091d027602e81530a9a053428e842d03ed024e069911924263c740078413199200541708276812303a42a6814c80ff003435480c880cf0224195405f8336064c0a3405792ae43045ef90030346005412b805f01f5012629b81cb1741011602780228067496c09d4023801a0114007802100a6008c0198001009202740338057027601dc18b921d0736055c08e814080cf00840338fbd0039019e000858d00ce0c4c1744067a3420df4139404980a6008c024803381b2029a011c05309b6014c04e8023062e0e6c12b8045001e005401082790dbe15840a88b550cbe1984006800100660a540244033827e04f40a78179236205a40b6832d008206a40d7855a80470034022800f002a014c01086df0002008c01980670126015c2c4925e80cf17248b38eeb0121008e0008045001e00542e480530dbe0a5426d802280670584019819e80a70054029865300ce011400785c91ece1bdc2318585026a01f435892050321019e03f8015001a019a03fc053002a) (q (ReplayFast.packedGroup 6 0x47ac0004019800a25ea00bc6db0001005659980008027155c00040119e060002007c0050789002e36c80008013001442c4007870a0002002caeb0001000e013849b01c90006000800705a20034000800b000600140178150800b001c0008485000a041c0048010800b0054001800b021a001406a8133225207949128180800b002c0be812502fe01d40038577201a104c002819700b9001600391f70a45000e0008003000e001402e843a8007001400e8003001e0046003815300ba000440493410baa174c0689123002e004a007c175001e09dc0038005000210f499e91f30151003e00280070bf600540d185cb0c72118c7c8801880070014001801d000e0044007810b000e054c054818324e2006a007c005000e002c000805d020e0044001800f02e205cc0548ded038e006c05a81f08037000400392650b4a0062008c007000a049a007c007000a0174000800f086a1faa007c00500c237dc000400989ca002c028859523c2003c00d4005802200142ca81a30ded0016002800109ca01a400e80090022002c003801b028204ac09e91a301d214e4155401b84ee493c00a4011803a16548f0800f8002001c00a871323ce06b2004c15f02dd0016000800726aa165437b809b23ce0662000cb4b005a00040058023000e007404e4001800e0174448800109ca002c008800f000e01740a98949001a001c02e81530042007400780c3003601ac04891ba8003000401680050012002c008400580620084000802d001e001c02e81530172151483082bb082610b4004811101ea46dc13b800d0192001406d8065002d00c6000802d000e017401890bf01d2002403f4031800200b4010800b0012047c481402d800e017444840018016008c003805d005a000413880ad00610006010800d1ed20002018c02d001e002c011800700ba007413880ef217e4184209842d236e09dc009800700ba418421681530a8a0aec00580230172007401d83510002022c0da402d8016008c016809b24b500b68c68020803700b41c04009803a00840078009003500860058031004606040068021026500c6007800b021a00c40918181001a41740994031801a003c005801d02a200c40868133001e001c2bb8949000e2d2c02e403180160354086818b001605fc2c685b1035606140d8925b0df60ad403a848b096207d4235900d082e48fc5a5879e805b001c4a4810e80430c0c005800706522d2c074815300ba147c01085391fa205fa010d033000d0026006800b073a003c004813901860e840808163019645b401c4009801e002418d8021002900261d0800b073a06f4098916d00110046008810f023216c200dc007005a47b400d402d8016001c81391ed02a601744a4818a8043001c0a191290037054c02e81488017001c3d28007008e006c0058035002a1654389803c8037001c0058035001a006c2a681a10299002e00a800d0016000401a8031005a14dc180800d00420002016c0070ca601f437b85850b2a054c00c8159008a118c0fc8f670656003c07492630445002e00e800b00d200c401684130066043c092811080670034007814b001e08040c780d6805b00c401a800706fe087c2a6846118a612ec271400b805a001c2e89159006e002c2f8841300d20054329925d012e00ca005c02d000e00fc105821d006e174437486f10bde0054329853500163c847a68e42807f00b499e8006806f00b40039159006201a407f81110272050c2c6933d03f200fc00a403584c600b2018c007008e00b417b92c7000e00d401b800d117a0bdc00a803100c6003c0208381028204ec100803f80ea00fc37b40418e0e1bec1ce8dd707e500fe3ac923c8063005445e800d006e003c01a803d0036080401880ed23aa02da018c035002a41cc0ec8030807b05040bb8dcb01f100de00391e7005900d65ef801100632dbc37d402d84ee0054062802d17be00c401a802d03fe001a01ac00d018a00b413b8015001e001c32d86f708ce018c0ec4031974e043a016c0c5001a001c01681a30062153401a80570d861bdc36f80070b0a16540a9805d029a056400c8045013e100428e4035801e09dc92d803e80630eec003402f87fe001a016c01d0346001c6f791e101390076023800680370e040978dcb0261006602e8190802f0564016401382a601740fb40118b1a043a003c01300220034003803d0631001e00381e08023001c00680170cea0254089800780220064003801b011d0066009801900ae001c008801d00ee04ec8ba80fc8043488c022401d802a497400b40198032001c010810e8033001c0088017002a006492e813a803300640fc8201001e005c00e867501e2469c2098cc901190076003801d002d006600380170032007609280768033004442080d9000f004c1dc8013003a00f41908013000e007419681f90036005c33a80f503be4d341ed80150346006200ec3190025006e181801b0652004400980070111006e0088fbd002e006c00e402180220c8408a81d11fc100460088021005e004c073827105d60dfc0e490d107d900be981801100260084175837f03920f2411b4011802600bc01881f9002e004c1bf82550596004433e403180620c84034801700260dfc01a80dd052222bc13b40318062005c0078c7104ee048c0098263006b038c84281cc8063004c2d3800f0402) (ReplayFast.packedGroup 3 0x1ba400586a50006001400a839b0eee46d2002c01900461f1403783cb004d000e00d80170006003c00c80790009000e017800b0d4a006c01680150002000c1cd8777201e064c012824d0012031a012c48309e9000e00d8017005a0054000800d0062009400480cd1af61c3c001801d08ae00ac1284003801a000c0944031803600b400682550936433c006802d0906089c0f38252805b0054000801b0016005c35092f3269e00b2017c015000219a2016c5f3005a1ce200ec00f015e00740818e8a800b0014892402d800a21f2013c00522c5009600280e080470014012400197c60002010c00511b900760028a568037))) (q (ReplayFast.packedGroup 2 0x116425d90a509c600a400f8c6502360892002c0170a4e006c0008015005a001423080090be6087c4738cb90252089400e88990095002600d8001002a005c001800508c2149c067800d099a12843348009016206540df8145003a4c149b2400980221ba48cd8009048644f2004c2ed04a5001600b801b0022) (q (ReplayFast.packedGroup 1 0x5400080cf000a000c00484cd0e1e021c3c1849108c100262f9821f2082211404340058f1e011c01084e28007006c0008015002e000c00680050f06) (ReplayFast.packedGroup 0 0xe004c00d800100be314a000c00b0d460044375801b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35341 : (runProg 6 (evenMask 217) (s35341,get4 s35341 0) p35341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h94 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4329,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z882,Z5349,Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z6006 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z6961 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z291,Z4650,Z291,Z291⟩,⟨Z1088,Z5466,Z1088,Z1088⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6194 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u104 Z2907 104),(R (R Z7595 u28 28) u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z472,Z4972,Z472,Z472⟩,⟨(R u57 Z1239 57),Z5601,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6434,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z696,Z5236,Z696,Z696⟩,⟨(R u84 Z1438 84),Z5774,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2394 126),Z6618,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4406 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z5380,Z908,Z908⟩,⟨Z1732,Z6052,Z1732,Z1732⟩,⟨Z2665,Z7003,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),Z4686,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5492,Z1129,Z1129⟩,⟨(R u104 Z1963 104),Z6300,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2955 121),Z7654,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u43 Z512 43),Z5014,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1288,Z5632,Z1288,Z1288⟩,⟨Z2186,Z6484,Z2186,Z2186⟩,Z3353⟩,⟨⟨(R u71 Z748 71),Z5272,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1557 63),(R Z5824 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6670,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4454 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z5408 u117 117),Z969,Z969⟩,⟨(R u100 Z1754 100),Z6098,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z2809 126),(R Z7253 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4924,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5516,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),(R Z6344 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R (R Z7764 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5042,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z5711,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z2254,Z6524,Z2254,Z2254⟩,Z3425⟩,⟨⟨Z788,Z5300,Z788,Z788⟩,⟨Z1591,(R Z5847 u117 117),Z1591,Z1591⟩,⟨(R u104 Z2500 104),(R Z6761 u68 68),(R u104 Z2500 104),(R u104 Z2500 104)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4566,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1038,Z5433,Z1038,Z1038⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6142,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R u63 Z2840 63),(R Z7491 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4948 u117 117),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1210,Z5567,Z1210,Z1210⟩,⟨(R u104 Z2071 104),(R Z6394 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5204 u117 117),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u84 Z1422 84),Z5741,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R Z6564 u28 28) u116 116),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨(R u1 Z823 1),Z5329,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1641,(R Z5962 u68 68),Z1641,Z1641⟩,⟨Z2570,Z6888,Z2570,Z2570⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4342,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),Z5366,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),(R Z6020 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6973,Z2651,Z2651⟩⟩,⟨⟨(R Z295 u69 69),(R Z4658 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5470,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6202,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u104 Z2924 104),Z7614,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u76 Z478 76),Z4977,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1248 57),Z5610,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R Z6444 u116 116),Z2145,Z2145⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z713 7),Z5241,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1458,(R Z5779 u117 117),Z1458,Z1458⟩,⟨(R u63 Z2404 63),Z6630,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4414,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5393 u117 117),Z917,Z917⟩,⟨(R Z1738 u36 36),(R Z6062 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2677,Z7023,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z322 71),Z4701,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z5497,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,(R Z6310 u28 28),Z1975,Z1975⟩,⟨(R u121 Z2959 121),(R Z7696 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z545 u107 107),Z5018,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5636,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2194 43),Z6492,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3372⟩,⟨⟨Z761,Z5285,Z761,Z761⟩,⟨(R u63 Z1562 63),Z5829,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2454,Z6698,Z2454,Z2454⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4461,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),(R Z5413 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1758,Z6112,Z1758,Z1758⟩,⟨(R u126 Z2816 126),Z7262,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4931,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5540,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z6360,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z7778,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5047 u117 117),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1375,Z5715,Z1375,Z1375⟩,⟨(R u76 Z2281 76),Z6532,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3470⟩,⟨⟨(R u76 Z796 76),(R Z5307 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1603 u127 127),Z5855,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4199⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4578,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1051,Z5438,Z1051,Z1051⟩,⟨Z1879,(R Z6162 u116 116),Z1879,Z1879⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7530 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z440,Z4953,Z440,Z440⟩,⟨Z1217,Z5572,Z1217,Z1217⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6402,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5211,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1426 76),Z5750,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u77 Z2336 77),Z6574,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3524⟩,⟨⟨(R u65 Z843 65),Z5334,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1651,(R Z5974 u68 68),Z1651,Z1651⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6892,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4350,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,Z5370,Z899,Z899⟩,⟨Z1706,Z6030,Z1706,Z1706⟩,⟨Z2657,Z6981,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),Z4666,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1112,Z5483,Z1112,Z1112⟩,⟨(R u104 Z1951 104),Z6222,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2947 57),(R Z7630 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4985,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),Z5614,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6454 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3319⟩,⟨⟨(R u7 Z725 7),Z5261,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R Z5784 u117 117),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2409 63),Z6644,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4437,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z5398,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1743,Z6070,Z1743,Z1743⟩,⟨(R (R Z2692 u20 20) u36 36),Z7078,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4711 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5503 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6318,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7735 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5032 u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1336 u94 94),Z5641,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 Z2204 43),Z6500,(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3382⟩,⟨⟨Z773,Z5290,Z773,Z773⟩,⟨(R u63 Z1571 63),Z5835,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6710 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4079⟩⟩,⟨⟨⟨Z88,Z4535,Z88,Z88⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5423,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u100 Z1792 100),Z6122,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2826,(R Z7288 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4935,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1196,(R Z5547 u117 117),Z1196,Z1196⟩,⟨(R u104 Z2059 104),Z6370,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3116,Z7829,Z3116,Z3116⟩⟩,⟨⟨(R u77 Z632 77),Z5054,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1387,Z5732,Z1387,Z1387⟩,⟨(R u100 Z2285 100),(R Z6542 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3488⟩,⟨⟨Z800,Z5317,Z800,Z800⟩,⟨Z1614,(R Z5863 u117 117),Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4227⟩⟩,⟨⟨⟨Z247,Z4622,Z247,Z247⟩,⟨(R (R Z1072 u69 69) u117 117),Z5456,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1897,Z6176,Z1897,Z1897⟩,⟨(R Z2876 u127 127),(R Z7568 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z459,Z4959,Z459,Z459⟩,⟨Z1223,(R Z5577 u117 117),Z1223,Z1223⟩,⟨(R u57 Z2089 57),(R Z6410 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u77 Z679 77),Z5216,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R u76 Z1430 76),(R Z5764 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2380 126),Z6590,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3548⟩,⟨⟨(R u65 Z851 65),Z5338,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1655 u94 94),(R Z5988 u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2607 u116 116),Z6897,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4371,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z5376,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1720,Z6044,Z1720,Z1720⟩,⟨(R Z2661 u116 116),(R Z6997 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4679 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1124 u94 94),Z5488,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1957,Z6232,Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7649 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z486,Z5006,Z486,Z486⟩,⟨(R u121 Z1276 121),Z5627,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z6468,Z2177,Z2177⟩,Z3325⟩,⟨⟨(R u71 Z740 71),Z5265,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u77 Z1490 77),(R Z5819 u117 117),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6658,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4446,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),Z5403,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1750 100),Z6080,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7217 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,Z4722,Z334,Z334⟩,⟨(R u71 Z1161 71),Z5511,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6328,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7750 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z585 76),Z5037,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1340 u94 94),(R Z5647 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2242,Z6510,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R Z780 u12 12),Z5295,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1582,Z5841,Z1582,Z1582⟩,⟨(R u104 Z2489 104),(R Z6719 u68 68),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4098⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R Z5427 u117 117),Z1025,Z1025⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6132 u28 28),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2834 63),(R Z7452 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4944,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),(R Z5562 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6380,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R Z3121 u116 116),(R Z7851 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u77 Z644 77),Z5198,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1391,Z5736,Z1391,Z1391⟩,⟨Z2295,(R Z6554 u28 28),Z2295,Z2295⟩,Z3500⟩,⟨⟨Z811,Z5322,Z811,Z811⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5954 u68 68),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2548 121),(R Z6878 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4245⟩⟩,⟨⟨⟨Z269,Z4639,Z269,Z269⟩,⟨Z1076,(R Z5460 u117 117),Z1076,Z1076⟩,⟨Z1908,Z6186,Z1908,Z1908⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7590 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z464 u12 12),Z4963,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1227 84),(R Z5582 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2100 57),Z6418,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u77 Z685 77),Z5220,(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5769,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 Z2388 126),Z6598,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3613⟩,⟨⟨Z864,Z5345,Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5996 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),Z6905,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4330,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),Z5350,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1694 65),(R Z6008 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6962,Z2623,Z2623⟩⟩,⟨⟨Z292,Z4651,Z292,Z292⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5467,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6196 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u104 Z2912 104),(R Z7596 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z473,Z4973,Z473,Z473⟩,⟨(R u57 Z1242 57),Z5602,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6438,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z704 u94 94),Z5237,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u76 Z1439 76),(R Z5775 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2396,Z6620,Z2396,Z2396⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4407 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z5390,Z909,Z909⟩,⟨(R Z1734 u36 36),Z6056,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2667,Z7008,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z319 71),Z4687,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z5494,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1965 104),Z6304,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2956 121),Z7657,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z514 u12 12),Z5015,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1296,Z5633,Z1296,Z1296⟩,⟨Z2187,(R Z6486 u116 116),Z2187,Z2187⟩,Z3355⟩,⟨⟨(R u71 Z749 71),(R Z5273 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,Z5825,Z1558,Z1558⟩,⟨(R Z2451 u127 127),Z6672,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4455 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),Z5409,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1755,Z6100,Z1755,Z1755⟩,⟨(R u126 Z2812 126),(R Z7254 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4926,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5517 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z6348,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7765 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5043 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z5712,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6526 u116 116),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3427⟩,⟨⟨(R u76 Z790 76),Z5301,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1600,(R Z5848 u117 117),Z1600,Z1600⟩,⟨Z2503,(R Z6794 u68 68),Z2503,Z2503⟩,Z4111⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4570,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1044,Z5435,Z1044,Z1044⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨Z2848,Z7519,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z428 65),Z4949,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R Z5568 u117 117),Z1212,Z1212⟩,⟨(R u104 Z2072 104),(R Z6396 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5205,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u76 Z1423 76),Z5744,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2321 u13 13) u61 61) u173 173),(R Z6566 u28 28),(R (R (R Z2321 u13 13) u61 61) u173 173),(R (R (R Z2321 u13 13) u61 61) u173 173)⟩,Z3517⟩,⟨⟨(R u1 Z825 1),Z5330,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1642,(R Z5964 u68 68),Z1642,Z1642⟩,⟨Z2576,Z6889,Z2576,Z2576⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4343,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z894 84),Z5367,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),(R (R Z6022 u68 68) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z6975,Z2652,Z2652⟩⟩,⟨⟨(R Z296 u69 69),(R Z4659 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1103,Z5471,Z1103,Z1103⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6206,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z2926 u116 116),Z7615,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z479 76),Z4981,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1250 57),Z5611,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,Z6446,Z2151,Z2151⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z5243 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5780,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2406 43),Z6632,(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5394,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1739 100),(R Z6064 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7024,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5499 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R Z6312 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z7699,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z573 76),Z5019,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5638,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2196 43),(R Z6494 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3373⟩,⟨⟨Z762,Z5287,Z762,Z762⟩,⟨(R u63 Z1563 63),Z5830,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2461,(R Z6702 u116 116),Z2461,Z2461⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5415,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1763,Z6114,Z1763,Z1763⟩,⟨(R u126 Z2818 126),(R Z7276 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4932,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1182,Z5544,Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z6362 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z7779,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u77 Z628 77),Z5049,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1381,Z5725,Z1381,Z1381⟩,⟨(R u100 Z2282 100),(R Z6534 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3471⟩,⟨⟨(R u76 Z797 76),(R Z5308 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1604 u127 127),(R Z5857 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2518 57),(R Z6818 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4210⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4579,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z5439 u117 117),Z1054,Z1054⟩,⟨Z1885,(R Z6164 u116 116),Z1885,Z1885⟩,⟨(R (R Z2873 u117 117) u127 127),Z7531,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z446,Z4955,Z446,Z446⟩,⟨(R u84 Z1219 84),(R Z5573 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2080 104),Z6404,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z5212,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1427,Z5761,Z1427,Z1427⟩,⟨(R u77 Z2339 77),Z6576,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3545⟩,⟨⟨(R u65 Z845 65),Z5335,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1652,(R Z5978 u68 68),Z1652,Z1652⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6893,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5371,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,Z6032,Z1712,Z1712⟩,⟨Z2658,Z6986,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z4667,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R Z5484 u117 117),Z1114,Z1114⟩,⟨(R u104 Z1952 104),Z6224,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z7631,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z483,(R Z4987 u117 117),Z483,Z483⟩,⟨(R u121 Z1270 121),Z5615,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6456 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3320⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5262,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1484,Z5786,Z1484,Z1484⟩,⟨(R u63 Z2411 63),(R Z6646 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4439,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5399 u117 117),Z943,Z943⟩,⟨Z1744,Z6074,Z1744,Z1744⟩,⟨Z2731,(R Z7097 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z331 71),(R Z4714 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5504 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z6322,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),(R Z7737 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z579 76),Z5033,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1337 u94 94),(R Z5643 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u43 Z2207 43),Z6502,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3384⟩,⟨⟨Z774,Z5292,Z774,Z774⟩,⟨Z1574,Z5838,Z1574,Z1574⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6713 u68 68),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5424,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u100 Z1794 100),Z6124,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u63 Z2827 63),Z7289,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z387,Z4937,Z387,Z387⟩,⟨Z1197,Z5548,Z1197,Z1197⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6374,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z3118 u116 116),(R Z7830 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u77 Z635 77),Z5193,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1388,Z5733,Z1388,Z1388⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6544 u28 28),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3489⟩,⟨⟨(R u76 Z801 76),Z5319,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5864 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z6853 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4231⟩⟩,⟨⟨⟨Z265,Z4623,Z265,Z265⟩,⟨(R (R Z1073 u69 69) u117 117),Z5457,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1898,Z6180,Z1898,Z1898⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7578 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z460,Z4960,Z460,Z460⟩,⟨Z1224,Z5578,Z1224,Z1224⟩,⟨(R u57 Z2091 57),(R Z6412 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u77 Z680 77),Z5217,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u84 Z1431 84),Z5765,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2382 126),Z6592,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3550⟩,⟨⟨(R u65 Z854 65),Z5341,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1656 u94 94),(R (R Z5990 u28 28) u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2608 u116 116),Z6898,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4399,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z5377,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,Z6046,Z1729,Z1729⟩,⟨(R Z2662 u116 116),(R Z7000 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z313 7),Z4682,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1126 u94 94),Z5489,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1960,Z6294,Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R Z7651 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z491,Z5007,Z491,Z491⟩,⟨(R u121 Z1277 121),(R Z5628 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,Z6472,Z2180,Z2180⟩,Z3326⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5266,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R Z1495 u94 94),Z5820,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2431,Z6662,Z2431,Z2431⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4447,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R Z5404 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1751 100),Z6092,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7220,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),Z4723,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5513,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6338,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7751 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z5038 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1341,(R Z5648 u117 117),Z1341,Z1341⟩,⟨(R u43 Z2243 43),Z6512,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3390⟩,⟨⟨Z782,Z5296,Z782,Z782⟩,⟨Z1584,(R Z5843 u117 117),Z1584,Z1584⟩,⟨(R u104 Z2495 104),(R Z6720 u68 68),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4099⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4547,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,Z5428,Z1027,Z1027⟩,⟨(R u100 Z1846 100),Z6134,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2836 63),Z7471,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4945,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1205 u20 20),Z5563,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6386,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R Z3123 u116 116),(R Z7852 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5201,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1392,Z5738,Z1392,Z1392⟩,⟨Z2306,(R Z6558 u28 28),Z2306,Z2306⟩,Z3501⟩,⟨⟨(R u1 Z814 1),(R Z5323 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,(R Z5956 u68 68),Z1637,Z1637⟩,⟨(R Z2556 u117 117),Z6884,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4246⟩⟩,⟨⟨⟨Z270,Z4641,Z270,Z270⟩,⟨Z1077,Z5461,Z1077,Z1077⟩,⟨(R Z1919 u69 69),Z6188,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7591 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z467 76),Z4964,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1228,Z5584,Z1228,Z1228⟩,⟨(R u121 Z2115 121),Z6422,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u77 Z687 77),Z5222,(R u77 Z687 77),(R u77 Z687 77)⟩,⟨(R u84 Z1435 84),(R Z5770 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2390 126),Z6600,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3633⟩,⟨⟨Z869,Z5346,Z869,Z869⟩,⟨(R u1 Z1666 1),(R Z5998 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6911,Z2613,Z2613⟩,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4331,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z5363,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),(R Z6014 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6968,Z2632,Z2632⟩⟩,⟨⟨Z293,Z4654,Z293,Z293⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5468,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1924,Z6198,Z1924,Z1924⟩,⟨(R u104 Z2914 104),Z7602,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z476,(R Z4975 u117 117),Z476,Z476⟩,⟨(R u57 Z1244 57),Z5606,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2131 u107 107),Z6440,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3304 126)⟩,⟨⟨Z705,Z5239,Z705,Z705⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5776,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2401,(R Z6622 u116 116),Z2401,Z2401⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4411,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,Z5391,Z910,Z910⟩,⟨(R Z1735 u36 36),Z6058,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2668,Z7019,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),(R Z4695 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5495 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1966 104),Z6306,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2957 121),Z7659,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z522 76),Z5016,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z5634 u117 117),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2188,(R Z6488 u116 116),Z2188,Z2188⟩,Z3357⟩,⟨⟨(R u71 Z751 71),Z5274,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,Z5826,Z1559,Z1559⟩,⟨(R (R Z2452 u107 107) u127 127),Z6690,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4458,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),Z5410,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1756,Z6104,Z1756,Z1756⟩,⟨(R u126 Z2813 126),Z7258,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4927,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z5519,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z6356,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R (R Z7768 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5044,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1372,(R Z5713 u117 117),Z1372,Z1372⟩,⟨(R u100 Z2279 100),(R Z6528 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3428⟩,⟨⟨(R u76 Z791 76),(R Z5303 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1601 u127 127),Z5850,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2507,(R Z6795 u68 68),Z2507,Z2507⟩,Z4114⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4571,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1046,Z5436,Z1046,Z1046⟩,⟨Z1874,Z6148,Z1874,Z1874⟩,⟨Z2857,(R Z7528 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4950,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u84 Z1213 84),Z5569,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6398,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u126 Z3198 126)⟩,⟨⟨Z652,Z5206,Z652,Z652⟩,⟨Z1424,Z5745,Z1424,Z1424⟩,⟨Z2326,(R Z6568 u28 28),Z2326,Z2326⟩,Z3519⟩,⟨⟨(R u1 Z827 1),Z5332,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1649,(R Z5970 u68 68),Z1649,Z1649⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6890,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4346,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,Z5368,Z895,Z895⟩,⟨(R u65 Z1703 65),(R Z6026 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6976,Z2655,Z2655⟩⟩,⟨⟨(R Z297 u69 69),Z4662,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1105,Z5481,Z1105,Z1105⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6208,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z7627,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z480 76),Z4983,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1254 57),Z5612,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6448,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3317⟩,⟨⟨(R u7 Z722 7),Z5245,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5781,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6638,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3729⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4430,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z940 u20 20),Z5395,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1740 100),Z6066,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7026,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z328 71),Z4703,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5500,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6314,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7702,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z575 76),Z5029,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5639 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2198 43),(R Z6496 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3375⟩,⟨⟨Z768,(R Z5288 u117 117),Z768,Z768⟩,⟨(R u63 Z1566 63),(R Z5832 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6706,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5420,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,⟨(R Z2821 u117 117),Z7277,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4933 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,Z5545,Z1184,Z1184⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6366,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7791,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 Z629 77),(R Z5051 u117 117),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1384,Z5729,Z1384,Z1384⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6536 u28 28),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3472⟩,⟨⟨Z798,Z5310,Z798,Z798⟩,⟨(R Z1605 u127 127),(R Z5858 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2524 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4225⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4582,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,Z5441,Z1060,Z1060⟩,⟨Z1893,Z6168,Z1893,Z1893⟩,⟨(R Z2874 u117 117),Z7536,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z450,Z4956,Z450,Z450⟩,⟨(R u84 Z1220 84),Z5574,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5214,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5762,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2342,Z6580,Z2342,Z2342⟩,Z3546⟩,⟨⟨(R u65 Z847 65),(R Z5336 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1653 u94 94),(R Z5984 u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2596,Z6894,Z2596,Z2596⟩,Z4295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4358,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z5374,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1717,Z6034,Z1717,Z1717⟩,⟨Z2659,(R Z6992 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z308 7),Z4675,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1118,Z5485,Z1118,Z1118⟩,⟨(R u104 Z1953 104),(R Z6226 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2949 121),(R Z7643 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z484,Z4989,Z484,Z484⟩,⟨(R u121 Z1271 121),Z5625,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z6458,Z2164,Z2164⟩,Z3321⟩,⟨⟨(R u71 Z736 71),Z5263,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u77 Z1485 77),Z5817,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6650,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4442,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z5400,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1746,Z6076,Z1746,Z1746⟩,⟨Z2735,(R Z7136 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R Z4715 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5506,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6324,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7738 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),Z5034,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1338,Z5644,Z1338,Z1338⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z6506,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3385⟩,⟨⟨Z778,Z5293,Z778,Z778⟩,⟨Z1580,(R Z5839 u117 117),Z1580,Z1580⟩,⟨(R u104 Z2485 104),(R Z6717 u68 68),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4543,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5425,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u100 Z1797 100),Z6126,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2830 63),(R Z7413 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4941,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,Z5549,Z1198,Z1198⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6376,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z3119 u116 116),Z7831,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u77 Z637 77),Z5195,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1389,(R Z5734 u117 117),Z1389,Z1389⟩,⟨(R u76 Z2287 76),(R Z6546 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3491⟩,⟨⟨(R u76 Z803 76),Z5320,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5866,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z6855 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4233⟩⟩,⟨⟨⟨Z267,Z4631,Z267,Z267⟩,⟨(R (R Z1074 u69 69) u117 117),Z5458,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1899,Z6182,Z1899,Z1899⟩,⟨Z2878,(R Z7588 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z461 u12 12),Z4961,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1225 84),Z5579,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2093 57),Z6414,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u77 Z682 77),(R Z5218 u117 117),(R u77 Z682 77),(R u77 Z682 77)⟩,⟨(R u76 Z1432 76),Z5766,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 Z2384 126),(R Z6594 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3609⟩,⟨⟨(R u65 Z856 65),Z5342,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1658 u94 94),(R (R Z5992 u28 28) u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2610 u116 116),(R Z6899 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4403,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),(R Z5378 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1730,Z6048,Z1730,Z1730⟩,⟨(R Z2663 u116 116),Z7001,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4683,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R Z5490 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z1961 104),Z6296,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2953 121),Z7652,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,(R Z5008 u117 117),Z493,Z493⟩,⟨(R u121 Z1279 121),Z5629,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2183,Z6478,Z2183,Z2183⟩,Z3351⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z5270,(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1553,Z5821,Z1553,Z1553⟩,⟨(R (R Z2448 u107 107) u127 127),Z6664,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4450,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z5405,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1752 100),(R Z6094 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7248 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z336 7),Z4921,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5514,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6340,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3046 121),(R Z7753 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z591 76),Z5039,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1358,Z5650,Z1358,Z1358⟩,⟨(R u43 Z2245 43),Z6518,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3413⟩,⟨⟨(R Z783 u12 12),Z5298,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1585,Z5844,Z1585,Z1585⟩,⟨(R u104 Z2498 104),(R (R Z6721 u28 28) u68 68),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4103⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4561,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,Z5429,Z1030,Z1030⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6136,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2838,Z7483,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),Z4946,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),Z5564,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6390,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5202,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1393,(R Z5739 u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6560 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3503⟩,⟨⟨(R u1 Z817 1),Z5324,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,(R Z5958 u68 68),Z1638,Z1638⟩,⟨Z2560,Z6886,Z2560,Z2560⟩,Z4247⟩⟩,⟨⟨⟨Z287,Z4642,Z287,Z287⟩,⟨Z1079,Z5462,Z1079,Z1079⟩,⟨(R (R Z1920 u69 69) u117 117),Z6190,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7593 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z469 76),Z4966,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1232,Z5598,Z1232,Z1232⟩,⟨(R u121 Z2117 121),Z6424,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z689,(R Z5231 u117 117),Z689,Z689⟩,⟨(R u76 Z1436 76),Z5771,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2391 126),Z6602,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3641⟩,⟨⟨Z873,Z5347,Z873,Z873⟩,⟨(R u1 Z1672 1),(R Z6002 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2617,Z6916,Z2617,Z2617⟩,Z4315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4341,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),Z5365,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R Z6018 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2639 u59 59) u179 179),(R Z6972 u28 28),(R (R Z2639 u59 59) u179 179),(R (R Z2639 u59 59) u179 179)⟩⟩,⟨⟨(R Z294 u69 69),Z4655,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5469 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1931,Z6200,Z1931,Z1931⟩,⟨(R u104 Z2920 104),Z7604,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u76 Z477 76),Z4976,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1245 57),Z5609,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,(R Z6442 u116 116),Z2136,Z2136⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z710 7),Z5240,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1447,Z5777,Z1447,Z1447⟩,⟨(R u43 Z2402 43),Z6626,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,Z5392,Z915,Z915⟩,⟨(R Z1736 u36 36),Z6060,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2671,Z7021,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z321 71),Z4699,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z5496,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1969,Z6308,Z1969,Z1969⟩,⟨(R u121 Z2958 121),(R Z7691 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5017 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5635,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2190 43),Z6490,(R u43 Z2190 43),(R u43 Z2190 43)⟩,Z3359⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨(R u63 Z1560 63),(R Z5828 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6694 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4459,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R Z5412 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1757,Z6110,Z1757,Z1757⟩,⟨(R u126 Z2815 126),Z7261,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4930,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5535,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z6358,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z7776,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5045,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1373,Z5714,Z1373,Z1373⟩,⟨Z2280,Z6530,Z2280,Z2280⟩,Z3469⟩,⟨⟨(R u76 Z795 76),Z5305,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1602 u127 127),(R Z5853 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2509 57),(R Z6803 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4115⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4574 u117 117),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1049,Z5437,Z1049,Z1049⟩,⟨Z1877,Z6158,Z1877,Z1877⟩,⟨Z2858,(R (R Z7529 u28 28) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4952,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u84 Z1215 84),Z5570,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6400,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u126 Z3200 126)⟩,⟨⟨Z663,Z5208,Z663,Z663⟩,⟨(R u84 Z1425 84),(R Z5748 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u77 Z2330 77),Z6570,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3521⟩,⟨⟨(R u65 Z840 65),Z5333,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1650,(R Z5972 u68 68),Z1650,Z1650⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6891 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4349,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5369 u117 117),Z897,Z897⟩,⟨(R u65 Z1704 65),(R Z6028 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z6979,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),Z4663,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z5482,Z1108,Z1108⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6212,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z7629,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4984,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),(R Z5613 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6452,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3318⟩,⟨⟨(R u7 Z723 7),Z5258,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R Z5783 u117 117),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2408 43),Z6642,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3756⟩⟩,⟨⟨⟨Z35,Z4431,Z35,Z35⟩,⟨(R Z941 u20 20),Z5397,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1741 100),Z6068,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7035,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4710 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5501,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6316,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7734 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z576 76),Z5030,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1328,Z5640,Z1328,Z1328⟩,⟨(R u43 Z2202 43),Z6498,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3376⟩,⟨⟨Z772,Z5289,Z772,Z772⟩,⟨(R u63 Z1569 63),(R Z5833 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6708,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4071⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4531,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5421,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R Z1788 u36 36),Z6120,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2825,Z7287,Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4934,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1186,Z5546,Z1186,Z1186⟩,⟨(R u104 Z2058 104),Z6368,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3103,(R Z7828 u116 116),Z3103,Z3103⟩⟩,⟨⟨(R u77 Z631 77),(R Z5052 u117 117),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1385,Z5730,Z1385,Z1385⟩,⟨(R u76 Z2284 76),(R Z6538 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3473⟩,⟨⟨Z799,Z5316,Z799,Z799⟩,⟨Z1606,Z5860,Z1606,Z1606⟩,⟨(R u57 Z2525 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4226⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4583,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u69 69),Z5454,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1894,Z6174,Z1894,Z1894⟩,⟨(R (R Z2875 u117 117) u127 127),Z7538,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z457,Z4958,Z457,Z457⟩,⟨(R u84 Z1221 84),Z5575,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6408,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5215,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1429 84),Z5763,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2377 126),Z6586,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3547⟩,⟨⟨(R u65 Z849 65),Z5337,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1654 u94 94),(R Z5986 u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2605,Z6895,Z2605,Z2605⟩,(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z5375,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1718,Z6036,Z1718,Z1718⟩,⟨(R Z2660 u116 116),(R Z6995 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4678 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),Z5486,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z1954 104),(R Z6228 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2950 121),(R Z7646 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z485,Z5005,Z485,Z485⟩,⟨(R u121 Z1274 121),Z5626,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z6460,Z2171,Z2171⟩,Z3322⟩,⟨⟨(R u71 Z739 71),(R Z5264 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u77 Z1487 77),Z5818,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6652,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4443,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z5401,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1749 100),Z6078,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2738,Z7199,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4721,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1158 71),Z5510,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6326,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7747 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z5036,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1339 u94 94),Z5645,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),Z6508,(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,Z3386⟩,⟨⟨(R Z779 u12 12),(R Z5294 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1581,Z5840,Z1581,Z1581⟩,⟨Z2487,(R Z6718 u68 68),Z2487,Z2487⟩,Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5426,Z1023,Z1023⟩,⟨(R Z1817 u107 107),(R Z6130 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2833 63),(R Z7447 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z401 1),Z4942,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1202,Z5560,Z1202,Z1202⟩,⟨(R u104 Z2064 104),Z6378,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3120,Z7850,Z3120,Z3120⟩⟩,⟨⟨(R u77 Z641 77),Z5197,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1390,Z5735,Z1390,Z1390⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6548 u28 28),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3498⟩,⟨⟨Z808,Z5321,Z808,Z808⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5869 u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),(R Z6866 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z4635 u117 117),Z268,Z268⟩,⟨(R (R Z1075 u69 69) u117 117),Z5459,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1902,Z6184,Z1902,Z1902⟩,⟨Z2885,(R Z7589 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z462 u12 12),(R Z4962 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1226 84),(R Z5581 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6416,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u77 Z683 77),Z5219,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1433,Z5768,Z1433,Z1433⟩,⟨(R u126 Z2386 126),(R Z6596 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3611⟩,⟨⟨Z859,Z5344,Z859,Z859⟩,⟨Z1659,(R Z5994 u68 68),Z1659,Z1659⟩,⟨Z2611,Z6900,Z2611,Z2611⟩,Z4305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4405 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z5379,Z907,Z907⟩,⟨Z1731,Z6050,Z1731,Z1731⟩,⟨(R Z2664 u116 116),Z7002,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4685,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),Z5491,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1962 104),Z6298,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2954 121),Z7653,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u43 Z509 43),Z5010,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u121 Z1280 121),Z5630,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2185,Z6482,Z2185,Z2185⟩,Z3352⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5271,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1554,Z5823,Z1554,Z1554⟩,⟨(R Z2449 u107 107),(R Z6666 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,Z5406,Z958,Z958⟩,⟨(R u100 Z1753 100),(R Z6096 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7250 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),Z4922,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5515,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6342 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3048 121),(R Z7763 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5040,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z5710,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u43 Z2248 43),Z6522,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3422⟩,⟨⟨(R u76 Z785 76),(R Z5299 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1590,Z5845,Z1590,Z1590⟩,⟨Z2499,(R (R Z6754 u28 28) u68 68),Z2499,Z2499⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4562,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5432,Z1032,Z1032⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6138,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u63 Z2839 63),Z7487,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4947,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z5566,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2070 104),Z6392,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5203,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1421,Z5740,Z1421,Z1421⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,Z3505⟩,⟨⟨(R u1 Z821 1),Z5325,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1640,(R Z5960 u68 68),Z1640,Z1640⟩,⟨Z2564,Z6887,Z2564,Z2564⟩,Z4254⟩⟩,⟨⟨⟨Z290,Z4643,Z290,Z290⟩,⟨Z1082,Z5465,Z1082,Z1082⟩,⟨(R (R Z1921 u69 69) u117 117),Z6192,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7594 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z470 76),Z4971,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,Z5600,Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6428,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3301 126)⟩,⟨⟨Z691,Z5233,Z691,Z691⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5772,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z2393 126),Z6614,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3642⟩,⟨⟨Z881,(R Z5348 u117 117),Z881,Z881⟩,⟨(R u65 Z1689 65),(R Z6004 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z6940,Z2619,Z2619⟩,Z4319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35341 ok35341)
