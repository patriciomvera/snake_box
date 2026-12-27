import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39377 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 6375612447) (lf 8043645201829859950636) (lf 6375612447) (lf 6375612447)) (node (lf 11732696719620923834398) (lf 1103503965234642976) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 66526426865737) (lf 936831191771381782) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 7379382255801213173892) (lf 136349643497592) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185285) (lf 8486529193584326639668) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 134704133767248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1071944679627227168) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7674638256168252833928) (lf 954848893110747164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470564) (lf 8043735289215570313288) (lf 96768634470564) (lf 96768634470564)) (node (lf 114362699792580) (lf 74773770731528) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911023) (lf 8191291210914331230250) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122774184073) (lf 1144039659879252068) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557179428) (lf 9371981942711529554020) (lf 3557179428) (lf 3557179428)) (node (lf 5436465229) (lf 891789697939456012) (lf 5436465229) (lf 5436465229)) (node (lf 69826371108926) (lf 936857581124190278) (lf 69826371108926) (lf 69826371108926)))) (node (node (node (lf 1204359) (lf 3244351) (lf 1204359) (lf 1204359)) (node (lf 14966841503) (lf 8486484153190006341676) (lf 14966841503) (lf 14966841503)) (node (lf 17114325167) (lf 1103489671985922086) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253867162) (lf 765696604954247194) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 112710479093893) (lf 864790088797028363) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433767) (lf 8486403096093294919738) (lf 1433767) (lf 1433767)) (node (lf 117111747289221) (lf 5903651732698609958920) (lf 117111747289221) (lf 117111747289221)) (node (lf 4058752127208773959718) (lf 792723701350400036) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 7748434236364146507923) (lf 837768496938434612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 9150620998433449492552) (lf 11879702695) (lf 11879702695)) (node (lf 14698537163) (lf 666609717644263436) (lf 14698537163) (lf 14698537163)) (node (lf 132507191877809) (lf 882809992917844030) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738724379) (lf 8486313007608072929308) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416508055) (lf 1103489669972656136) (lf 12416508055) (lf 12416508055)) (node (lf 114912724066449) (lf 101165002588180) (lf 114912724066449) (lf 114912724066449)) (lf 1157564758855909568))) (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (node (lf 864779649745649816) (lf 9150422829054728552500) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695665) (lf 1103503966308384816) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913288357382577569822) (lf 765699903489130528) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 1187975) (lf 1116998268757737483) (lf 1187975) (lf 1187975)) (node (lf 101166882275492) (lf 9371981919621785370682) (lf 101166882275492) (lf 101166882275492)) (node (lf 127007083520195) (lf 7231862342004387381256) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454227529) (lf 6494019617145101828134) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117108525670547) (lf 900825488791502912) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333678096) (lf 9371972922318135263308) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 112713566560397) (lf 828750301761896460) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 108864000032838) (lf 2007219) (lf 2007219))) (node (node (lf 837756402579759250) (lf 8855337961075482624028) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2039993) (lf 1103464382010146836) (lf 2039993) (lf 2039993)) (node (lf 14295916691) (lf 8781370837496880168982) (lf 14295916691) (lf 14295916691)) (lf 3326217))) (node (node (node (lf 1122439) (lf 3309935) (lf 1122439) (lf 1122439)) (node (lf 8338730055520019054755) (lf 7822338320538517733428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 134702925938750) (lf 13624729795) (lf 13624729795)) (node (lf 5906235424) (lf 7453340377673756033056) (lf 5906235424) (lf 5906235424))) (node (node (lf 2214731785) (lf 1117012562409111559) (lf 2214731785) (lf 2214731785)) (node (lf 12550758563) (lf 9150566950839874437184) (lf 12550758563) (lf 12550758563)) (node (lf 48933166964745) (lf 891813890416492552) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574823) (lf 8781587019075087368230) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230220957683957892) (lf 1035940074682630220) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607889) (lf 9150621005030519259220) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449731147) (lf 765688908372852748) (lf 7449731147) (lf 7449731147)) (node (lf 8121139288) (lf 130854232637544) (lf 8121139288) (lf 8121139288))) (node (node (lf 121506840682651) (lf 9150611967044938924060) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911276699) (lf 134702523662358) (lf 105015911276699) (lf 105015911276699)) (node (lf 1098999269653364932) (lf 765694405930991638) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326229)))) (node (node (node (node (lf 155655) (lf 3309863) (lf 155655) (lf 155655)) (node (lf 4228112407) (lf 8412616112101741101100) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405471) (lf 134702523777060) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909840411) (lf 6272613645666841002010) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 614411) (lf 864776894657298443) (lf 614411) (lf 614411)) (node (lf 15369281669) (lf 8855473082258443518004) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853827) (lf 16442523736) (lf 117111478853827) (lf 117111478853827)) (node (lf 57181383196708) (lf 7010528450110397169700) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 3422724115) (lf 1080949682677350428) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 9150539933640156676168) (lf 1433647) (lf 1433647)) (node (lf 114362699792520) (lf 6051198665889813790732) (lf 114362699792520) (lf 114362699792520)) (node (lf 9372026984762097385646) (lf 101166881636400) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 101715094462601) (lf 1117024659184746608) (lf 101715094462601) (lf 101715094462601)) (node (lf 99517816152213) (lf 9150666050922397696102) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 675621313871790100) (lf 5436448841) (lf 5436448841)) (node (lf 140203773386943) (lf 999910174259609674) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 35736342732817) (lf 8486529189186280128556) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356162593) (lf 1103478677137915946) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 101165405241370) (lf 14832853205) (lf 14832853205))) (node (node (lf 918820095555379332) (lf 1116991671687872523) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503581351) (lf 8043735281518988918842) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 6051252706886319079432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130857387704518) (lf 101166076330020) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 46732801122323) (lf 954862087250280500) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 9372062992111659581512) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921925) (lf 6272568601973985820684) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 104465953390654) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590831888008332066826) (lf 7379535384781250838556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819161239) (lf 134699301928968) (lf 12819161239) (lf 12819161239)) (node (lf 941365585509941392) (lf 909808494495481876) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 2617548835) (lf 8412580087702768582708) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231119024) (lf 134703329247300) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140202699612367) (lf 7674638256163890004000) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1302663) (lf 1117002666804314119) (lf 1302663) (lf 1302663)) (node (lf 101166882259080) (lf 7527172407557188288576) (lf 101166882259080) (lf 101166882259080)) (node (lf 15503777987) (lf 6494019600652427411464) (lf 15503777987) (lf 15503777987)) (node (lf 13282196226605860044872) (lf 8781442903887011250214) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 117108525703317) (lf 1035933477612863552) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460911) (lf 9150666036628746534988) (lf 12953460911) (lf 12953460911)) (node (lf 990906280989769924) (lf 7674566187574735667212) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 134155586912434) (lf 999910180299456586) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 981886983952621714) (lf 9150503880653881835548) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622745) (lf 1103478675661520916) (lf 12416622745) (lf 12416622745)) (node (lf 14698569923) (lf 7231862349700968775702) (lf 14698569923) (lf 14698569923)) (lf 3326221))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 55528894275619) (lf 9150503893848021368884) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 1103503967650562116) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 855771897110446112) (lf 6778806307) (lf 6778806307))) (node (node (lf 5436088337) (lf 1144039658134208523) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 9150611986836148224064) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 101164197412872) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361578709332299202606) (lf 7231916403891613597738) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1252017190627065862) (lf 1026937273474383956) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557187619) (lf 8486529214475047567450) (lf 3557187619) (lf 3557187619)) (node (lf 14027448523) (lf 7674638245168773726220) (lf 14027448523) (lf 14027448523)) (node (lf 140754200461496) (lf 999903577189843006) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 121506840682645) (lf 9150666010240467468316) (lf 121506840682645) (lf 121506840682645)) (node (lf 104466155454618) (lf 134700241584150) (lf 104466155454618) (lf 104466155454618)) (node (lf 1098999269653250196) (lf 792716004769005590) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277079)))) (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 8043699245025388494892) (lf 10805829783) (lf 10805829783)) (node (lf 17114341567) (lf 1103492970386636836) (lf 17114341567) (lf 17114341567)) (node (lf 50033282596890) (lf 7453205266386399789082) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 81000833945388945089052676) (lf 1080949679992307723) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8412526040113556504708) (lf 9372026952319524274228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 5460866824533992112136) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 765702102512386084) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403094675) (lf 900814493675225132) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 8855419050058031251528) (lf 7449485359) (lf 7449485359)) (node (lf 12175202411205714526218) (lf 828743704692031500) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856716849) (lf 7231979457584931782704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715631349897) (lf 8412490002516081475612) (lf 101715631349897) (lf 101715631349897)) (node (lf 9002839869819446395028) (lf 1103458883646619656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965257) (lf 828753600833699860) (lf 7583965257) (lf 7583965257)) (node (lf 1153061708313116862) (lf 130849266532440) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (node (lf 106113677910173) (lf 9371981911925203976236) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362469408) (lf 134701583761450) (lf 4362469408) (lf 4362469408)) (node (lf 14832803997) (lf 936833390794637338) (lf 14832803997) (lf 14832803997))) (node (node (lf 253969) (lf 1116994970222804999) (lf 253969) (lf 253969)) (node (lf 12416589991) (lf 8412697184591615311930) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172896167501956) (lf 7305631303900850290696) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1071983720075411622) (lf 7231979450987862016036) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10182836931262867980292) (lf 1116991673835913268) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040583343) (lf 9150539935839179931724) (lf 16040583343) (lf 16040583343)) (node (lf 43985633099844) (lf 675616915825278988) (lf 43985633099844) (lf 43985633099844)) (node (lf 974931) (lf 936856486981271620) (lf 974931) (lf 974931))) (node (node (lf 102815008792731) (lf 7379562406379015110684) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954029718) (lf 1103472078054785036) (lf 104465954029718) (lf 104465954029718)) (node (lf 1080978823225868432) (lf 7010456384819777716246) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 11476967587) (lf 7527172400960118521908) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 16443179096) (lf 1597507) (lf 1597507)) (node (lf 1144036915530023070) (lf 882806692772347936) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1695903) (lf 1117004865827602443) (lf 1695903) (lf 1695903)) (node (lf 10994520702000933650442) (lf 8486403099391829803072) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535120453701) (lf 7674611221371986198536) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 909828290939273254) (lf 16040681643) (lf 16040681643))) (node (node (lf 99516339626117) (lf 981894680130830408) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879686289) (lf 8855419056655101018196) (lf 11879686289) (lf 11879686289)) (node (lf 990906280989720716) (lf 828752500785184780) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007221) (lf 999913478834339920) (lf 2007221) (lf 2007221))) (node (node (lf 15944730714125) (lf 8855392004271011168284) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184537) (lf 1103492969312894996) (lf 136902151184537) (lf 136902151184537)) (node (lf 46734814781461) (lf 828753600967917590) (lf 46734814781461) (lf 46734814781461)) (lf 3260687))) (node (node (node (lf 1188989884648439812) (lf 105563317338123) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 10773348923200854310916) (lf 8855392017465150701620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128323) (lf 1103496271203270726) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 7674737335355692335136) (lf 15369789635) (lf 15369789635))) (node (node (lf 11879456909) (lf 1117024657037197319) (lf 11879456909) (lf 11879456909)) (node (lf 26391299309580) (lf 9372062987713613070400) (lf 26391299309580) (lf 26391299309580)) (node (lf 57730333810761) (lf 7674728314962298044424) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194287) (lf 101166478983210) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268893331) (lf 1144030863786229844) (lf 10268893331) (lf 10268893331)) (node (lf 12148170915) (lf 8855473103149164445786) (lf 12148170915) (lf 12148170915)) (node (lf 13893198023) (lf 882806691430170636) (lf 13893198023) (lf 13893198023)) (node (lf 2105565) (lf 909834883848290372) (lf 2105565) (lf 2105565))) (node (node (lf 990879889489084564) (lf 7822230229749414133804) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564735) (lf 1103472079396962336) (lf 1564735) (lf 1564735)) (node (lf 14966907031) (lf 909828289865531414) (lf 14966907031) (lf 14966907031)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 8486457131592242069548) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 134701181108260) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 7453223280784909303834) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 95118293082253) (lf 954857684640038923) (lf 95118293082253) (lf 95118293082253)) (node (lf 1324114368157466630) (lf 9150449853951027707962) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125908377215173) (lf 6272568599774962565128) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 7231916400593078714404) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013723795) (lf 1035922482496585772) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 8855464086054305038408) (lf 4228243495) (lf 4228243495)) (node (lf 120410282221763) (lf 7453151215494289850380) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129789599792) (lf 7674755358550294872112) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 828746454143238280) (lf 7527082315773431414812) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416606375) (lf 1103472077786349576) (lf 12416606375) (lf 12416606375)) (node (lf 114912858317001) (lf 855785094202769428) (lf 114912858317001) (lf 114912858317001)) (lf 17249067201))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893777) (lf 7379535397975390371892) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 1103490772168654896) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376087631) (lf 828753601639006240) (lf 6376087631) (lf 6376087631))) (node (node (lf 385055) (lf 981890277923356683) (lf 385055) (lf 385055)) (node (lf 11879620745) (lf 8486529196882861523002) (lf 11879620745) (lf 11879620745)) (node (lf 12027736542807803314182) (lf 6272631650169745866760) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642343) (lf 891802892078989348) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 86321931657363) (lf 954865385785163834) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 9371927886321861476428) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082885) (lf 6051225687487578062860) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 1071964475802632260) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 7822320292945868685340) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622745) (lf 1103490769752735756) (lf 12416622745) (lf 12416622745)) (node (lf 5704933395) (lf 828750302432985110) (lf 5704933395) (lf 5704933395)) (lf 3211529))) (node (node (node (lf 73735) (lf 3309929) (lf 73735) (lf 73735)) (node (lf 12013854883) (lf 8486403092794760036404) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1103489673596534846) (lf 13356277955) (lf 13356277955)) (node (lf 5973352481) (lf 101165807894560) (lf 5973352481) (lf 5973352481))) (node (node (lf 1140957193) (lf 1117009264881107028) (lf 1140957193) (lf 1140957193)) (node (lf 11611234467) (lf 8412670166292385923136) (lf 11611234467) (lf 11611234467)) (node (lf 48933703852103) (lf 7231916385199915925512) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973564586) (lf 101166210678822) (lf 15973564586) (lf 15973564586))) (node (node (lf 6641530511650192507012) (lf 1117002668952191048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833297) (lf 8855464092651374805076) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376005711) (lf 747674509863337996) (lf 6376005711) (lf 6376005711)) (node (lf 1684415537923154022) (lf 12348883032) (lf 1684415537923154022) (lf 1684415537923154022))) (node (node (lf 15944663597068) (lf 9150566931048665137180) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820293674) (lf 1103469879702585366) (lf 34088820293674) (lf 34088820293674)) (node (lf 46734747664404) (lf 7010528442413815775254) (lf 46734747664404) (lf 46734747664404)) (lf 3195157))) (node (node (node (lf 13490004101) (lf 125354526933003) (lf 13490004101) (lf 13490004101)) (node (lf 15369281699) (lf 8486484157588052852788) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 1103512763877933126) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 8781559994178788212768) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940553) (lf 810733705034629148) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 8486421118188385828936) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 891787498916200456) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203907735759) (lf 882798991359115306) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 1144034162321113178) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 9372026973210245202010) (lf 1466515) (lf 1466515)) (node (lf 16040714439) (lf 999900281742016524) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 1071964470836396100) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302559) (lf 9371756731943835041836) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 1103489671583268896) (lf 69823350956079) (lf 69823350956079)) (node (lf 14899789974) (lf 7674701301061115166742) (lf 14899789974) (lf 14899789974)) (lf 3244321))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 2080595991) (lf 9150449846254446313516) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070832476190) (lf 134700912672800) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 8120901705) (lf 82470352125974) (lf 8120901705) (lf 8120901705))) (node (node (lf 106507) (lf 136349643374603) (lf 106507) (lf 106507)) (node (lf 15369347237) (lf 8855464075059188760628) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115941660810297348) (lf 134704133898320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57181383442500) (lf 828753601907441700) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1204243) (lf 981870490875019292) (lf 1204243) (lf 1204243)) (node (lf 96768634470540) (lf 8412670170690432434248) (lf 96768634470540) (lf 96768634470540)) (node (lf 936859236700815496) (lf 5534689831825006821388) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718415) (lf 93465468403754) (lf 17114718415) (lf 17114718415))) (node (node (lf 101715094462613) (lf 1080990364607578214) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557179412) (lf 9150666049822886068324) (lf 3557179412) (lf 3557179412)) (node (lf 5436465225) (lf 909804096448970764) (lf 5436465225) (lf 5436465225)) (node (lf 141304358887647) (lf 108858631192646) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843104918) (lf 8855419034664868462636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 1103490771497566246) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253801626) (lf 7674638252865355120666) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 112711552835717) (lf 900818890580885556) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503581351) (lf 8855337977568157040698) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 6051225685288554807304) (lf 125907840311429) (lf 125907840311429)) (node (lf 4353927054535982366758) (lf 855785095276511268) (lf 4353927054535982366758) (lf 4353927054535982366758))) (node (node (lf 1220629) (lf 864790094702706740) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 9371981927318366765128) (lf 12819243183) (lf 12819243183)) (node (lf 14698504387) (lf 8781316788803793485836) (lf 14698504387) (lf 14698504387)) (node (lf 141303419117745) (lf 891817192172601406) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738740763) (lf 8855247889082935050268) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819259559) (lf 1103490769484300296) (lf 12819259559) (lf 12819259559)) (node (lf 132505178579089) (lf 999900282278887444) (lf 132505178579089) (lf 132505178579089)) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (node (lf 864779649745649808) (lf 7379562419573154644020) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197695649) (lf 134701986414640) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967070927) (lf 765699904562872352) (lf 14967070927) (lf 14967070927))) (node (node (lf 1302673) (lf 1144019866924613643) (lf 1302673) (lf 1302673)) (node (lf 96768164659336) (lf 9150666026733141884986) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893181639) (lf 7453223270889304653832) (lf 13893181639) (lf 13893181639)) (node (lf 66527500738633) (lf 828755801064947750) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136283283) (lf 954868684320047168) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 8855473095452583051340) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301381) (lf 7010483400919983849484) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859795) (lf 1071965575314260038) (lf 1859795) (lf 1859795))) (node (node (lf 981871590655615122) (lf 9150485866255372320796) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 1103469879568367636) (lf 16711622809) (lf 16711622809)) (node (lf 1794259) (lf 6272631657866327261206) (lf 1794259) (lf 1794259)) (lf 3178765))) (node (node (node (lf 1237127) (lf 3342703) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 8412634130898297126964) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1103490773510832196) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 7674701306558673305632) (lf 1859683) (lf 1859683))) (node (node (lf 3288473609) (lf 1117012562409111563) (lf 3288473609) (lf 3288473609)) (node (lf 837765199746654370) (lf 9371927879724791709760) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57729259986953) (lf 936849886690279432) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856897071) (lf 1071947978161979430) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230220957885309060) (lf 1117004867975446604) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8855301943827497320592) (lf 9371981933915436531796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6375989319) (lf 765688909446594572) (lf 6375989319) (lf 6375989319)) (node (lf 8121024600) (lf 909831584239665214) (lf 8121024600) (lf 8121024600))) (node (node (lf 86322065875085) (lf 9371972895929856196636) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 1103486372377247766) (lf 105015911211163) (lf 105015911211163)) (node (lf 1098999269653364884) (lf 7231916392896497319958) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162391)))) (node (node (node (node (lf 155659) (lf 3326247) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 8486403088396713525292) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117051) (lf 1103486373316771876) (lf 140200686117051) (lf 140200686117051)) (node (lf 51683154083914) (lf 6493974574551758274586) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 1155085) (lf 918820090991050763) (lf 1155085) (lf 1155085)) (node (lf 99517413499013) (lf 9150620987438333214772) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571876035) (lf 134706147213400) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 7231889378995314442276) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5570207763) (lf 1116978479696379932) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 9371900862525073948744) (lf 3288719403) (lf 3288719403)) (node (lf 114362699776136) (lf 6124985642184786214924) (lf 114362699776136) (lf 114362699776136)) (node (lf 1974385) (lf 999900284157935664) (lf 1974385) (lf 1974385))) (node (node (lf 88520954912905) (lf 1144050654995529848) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716973625493) (lf 9372026979807314968678) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 828747003763834900) (lf 62127843418185) (lf 62127843418185)) (node (lf 140754603065566) (lf 1071967769371279434) (lf 140754603065566) (lf 140754603065566)))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 4362346525) (lf 8855464070661142249516) (lf 4362346525) (lf 4362346525)) (node (lf 4362584112) (lf 134702523826218) (lf 4362584112) (lf 4362584112)) (node (lf 14832853197) (lf 882790196339834906) (lf 14832853197) (lf 14832853197))) (node (node (lf 918828891648401540) (lf 1144013269854748683) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879637157) (lf 8412670162993851039802) (lf 11879637157) (lf 11879637157)) (node (lf 8412634141899923931268) (lf 6272613635771236352008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130857387704486) (lf 999900283352629284) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 29139004465157) (lf 1026919681288339508) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452267) (lf 8412670172889455689804) (lf 16040452267) (lf 16040452267)) (node (lf 44535388921869) (lf 6493929530858903093260) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731607728) (lf 104465953521726) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 85232590957988797898440714) (lf 8043618171436002656284) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 104465954128038) (lf 134699302060040) (lf 104465954128038) (lf 104465954128038)) (node (lf 8855378520966094717072) (lf 1071938082557329428) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 2885984291) (lf 8486367063997741006900) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119008) (lf 134703463465030) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140202699612319) (lf 792721502327144480) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1433735) (lf 1144024264971190283) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 7822320312737077985344) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 7010528434717234380808) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860028488) (lf 855785095410728998) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 99516071190661) (lf 1116998270905679936) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686383) (lf 9372062994310682837068) (lf 16174686383) (lf 16174686383)) (node (lf 936861435992506508) (lf 720652912099065868) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 111063023288394) (lf 2040053) (lf 2040053))) (node (node (lf 1286173) (lf 9371864809538799108124) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 134702523645972) (lf 16711622837) (lf 16711622837)) (node (lf 14698569875) (lf 7453223278585886048278) (lf 14698569875) (lf 14698569875)) (lf 3162383))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 55528894341157) (lf 9371864822732938641460) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 134703328591940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13060754226330580041762) (lf 8781505950983259668512) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 5436219409) (lf 1080990361923141643) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 9371972915721065496640) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745221) (lf 1071957875511640072) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194343) (lf 7674638261661448142890) (lf 16175194343) (lf 16175194343))) (node (node (lf 152833659912198) (lf 1035944472729141332) (lf 152833659912198) (lf 152833659912198)) (node (lf 3557187603) (lf 8855464095949909688410) (lf 3557187603) (lf 3557187603)) (node (lf 14027448519) (lf 792710506137124876) (lf 14027448519) (lf 14027448519)) (node (lf 16712106168) (lf 7674737355146901635140) (lf 16712106168) (lf 16712106168))) (node (node (lf 121506840682637) (lf 9372026939125384740892) (lf 121506840682637) (lf 121506840682637)) (node (lf 104466155389082) (lf 1103478676064174106) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967005383) (lf 8781442895090918227990) (lf 14967005383) (lf 14967005383)) (lf 3293463)))) (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 9150503889449974857772) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117039) (lf 1103496268921569316) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610379350171) (lf 7674566195271317061658) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 9372062981116543303732) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 6051162634893771505672) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788124324) (lf 765702103586127908) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 12013707411) (lf 918828892184739884) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 9150566955237920948296) (lf 3154468903) (lf 3154468903)) (node (lf 12175256455500754599946) (lf 7010429357724455305228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454063665) (lf 7674701315354766327856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6789122479188201341064) (lf 9150359765465805717532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098977826827436180) (lf 1103463281693196296) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62127843385361) (lf 828755799856988180) (lf 62127843385361) (lf 62127843385361)) (lf 140203706269886))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910169) (lf 9150666019036560490540) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691389105) (lf 134702523875376) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 6272631663363885400096) (lf 14832738461) (lf 14832738461))) (node (node (lf 385041) (lf 1116994970222805003) (lf 385041) (lf 385041)) (node (lf 11879637129) (lf 8486484160886587736122) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 7453205256490795139080) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 7453340379872779288612) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10182981046450943836164) (lf 1144013271600185396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450033) (lf 9371900864724097204300) (lf 1450033) (lf 1450033)) (node (lf 43985633099788) (lf 675616916899020812) (lf 43985633099788) (lf 43985633099788)) (node (lf 974899) (lf 107764488273988) (lf 974899) (lf 974899))) (node (node (lf 120407194837147) (lf 8043645193033766928412) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465551376534) (lf 1103475376589717516) (lf 104465551376534) (lf 104465551376534)) (node (lf 1728595) (lf 7453178242589612261398) (lf 1728595) (lf 1728595)) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (node (lf 12013838499) (lf 7822320306140008218676) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 134705074077790) (lf 4765294659) (lf 4765294659)) (node (lf 6376071249) (lf 891813892027105312) (lf 6376071249) (lf 6376071249))) (node (node (lf 1695919) (lf 1026937269984591883) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 8855337980866691924032) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964805) (lf 765686709349597192) (lf 48933166964805) (lf 48933166964805)) (node (lf 15235375275) (lf 936849888703545382) (lf 15235375275) (lf 15235375275))) (node (node (lf 117108525670533) (lf 1026930676404617288) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174686381) (lf 9150566961834990714964) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 738667310608580620) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 114361558171728) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888187405) (lf 9150539909450900865052) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 134700107235348) (lf 16711622809) (lf 16711622809)) (node (lf 48933972254741) (lf 747680007421476886) (lf 48933972254741) (lf 48933972254741)) (lf 3293455))) (node (node (node (lf 1188989885118226438) (lf 109961364430920) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 10773348927598900822020) (lf 9150539922645040398388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505150531) (lf 134703462678598) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 891800694129475616) (lf 15369789603) (lf 15369789603))) (node (node (lf 14026940557) (lf 1117024657037197323) (lf 14026940557) (lf 14026940557)) (node (lf 24741830492172) (lf 7822338331533634011208) (lf 24741830492172) (lf 24741830492172)) (node (lf 48933703852041) (lf 882780299661443080) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735783) (lf 7231979454286396899370) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671562903) (lf 1026940572009267290) (lf 10671562903) (lf 10671562903)) (node (lf 12148170899) (lf 9150621008329054142554) (lf 12148170899) (lf 12148170899)) (node (lf 14966972619) (lf 909828289194442764) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 936856480538820676) (lf 2007261) (lf 2007261))) (node (node (lf 990879889489084556) (lf 8043591158634331406380) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356244527) (lf 1103478676466827296) (lf 35738356244527) (lf 35738356244527)) (node (lf 14899888326) (lf 936849887629803542) (lf 14899888326) (lf 14899888326)) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 14966579355) (lf 9150539918246993887276) (lf 14966579355) (lf 14966579355)) (node (lf 17114325179) (lf 1103512761596231716) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 7674584209669826576410) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112710479126669) (lf 1035922479140667403) (lf 112710479126669) (lf 112710479126669)) (node (lf 1324114368627269638) (lf 7822320309438543102010) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117111478853765) (lf 6493929528659879837704) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 7453277329477995986980) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 1080958478770372652) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 9150611991234194735176) (lf 7449468967) (lf 7449468967)) (node (lf 13758980291) (lf 7674512144379207122956) (lf 13758980291) (lf 13758980291)) (node (lf 62129386946608) (lf 909823887658270768) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 828750302635278472) (lf 7822230220953321111580) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416606359) (lf 1103478674856214536) (lf 12416606359) (lf 12416606359)) (node (lf 132505178595533) (lf 891813891221798932) (lf 132505178595533) (lf 132505178595533)) (lf 17249018097))) (node (node (node (lf 2483134469) (lf 3260743) (lf 2483134469) (lf 2483134469)) (node (lf 106113677861009) (lf 8043618184630142189620) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744817) (lf 1103492971191943216) (lf 141300197744817) (lf 141300197744817)) (node (lf 8523604059) (lf 7231889376796291186720) (lf 8523604059) (lf 8523604059))) (node (node (lf 647199) (lf 1026926274868150283) (lf 647199) (lf 647199)) (node (lf 12416491657) (lf 8855464078357723643962) (lf 12416491657) (lf 12416491657)) (node (lf 12027736546106405347334) (lf 6493992579054663139336) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129454243913) (lf 909817290588504100) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516071190675) (lf 1026922979823222842) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446929) (lf 8486529206778466173004) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510062301387) (lf 6272586616372495335436) (lf 121510062301387) (lf 121510062301387)) (node (lf 64877763379250) (lf 936857586492899398) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 120407194820755) (lf 8043681221830785957916) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581241) (lf 1103492968776024076) (lf 1581241) (lf 1581241)) (node (lf 1745107) (lf 7010483406417541988374) (lf 1745107) (lf 1745107)) (lf 3227913))) (node (node (node (lf 188423) (lf 3342697) (lf 188423) (lf 188423)) (node (lf 15235080355) (lf 8855337974269622157364) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 1103490773108179006) (lf 13624713411) (lf 13624713411)) (node (lf 6308954192) (lf 101165808025632) (lf 6308954192) (lf 6308954192))) (node (node (lf 2214731789) (lf 1117009263874179083) (lf 2214731789) (lf 2214731789)) (node (lf 12550774955) (lf 9150539929242110165056) (lf 12550774955) (lf 12550774955)) (node (lf 57729796874311) (lf 7453277314084833198088) (lf 57729796874311) (lf 57729796874311)) (node (lf 15168258218) (lf 1071957877524906022) (lf 15168258218) (lf 15168258218))) (node (node (lf 7822122132367603810436) (lf 1144024266716463176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460881) (lf 9150611997831264501844) (lf 12953460881) (lf 12953460881)) (node (lf 7449747535) (lf 6494019602851450667020) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 130854232637528) (lf 2039929) (lf 2039929))) (node (node (lf 17594132365324) (lf 9371927859933582409756) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293658) (lf 1103472078725873686) (lf 34088820293658) (lf 34088820293658)) (node (lf 48384216432660) (lf 7231889371298733047830) (lf 48384216432660) (lf 48384216432660)) (lf 3227925))) (node (node (node (lf 10268844169) (lf 126454038847590) (lf 10268844169) (lf 10268844169)) (node (lf 99517413499043) (lf 8855419039062914973748) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 134703731114058) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 936836690403262496) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 837755302798901276) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 8855355999663247949896) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 891787499989942280) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735727) (lf 891806190613872682) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237139) (lf 1035953268822163556) (lf 1237139) (lf 1237139)) (node (lf 12550824099) (lf 9372063002007264231514) (lf 12550824099) (lf 12550824099)) (node (lf 16040845519) (lf 101164465848332) (lf 16040845519) (lf 16040845519)) (node (lf 69826908110942) (lf 999906876395864132) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 2214846491) (lf 7379535393577343860780) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956063) (lf 1103490771094913056) (lf 69823350956063) (lf 69823350956063)) (node (lf 122059885166742) (lf 882787996242837526) (lf 122059885166742) (lf 122059885166742)) (lf 3277089))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (node (lf 4228112411) (lf 7822320301741961707564) (lf 4228112411) (lf 4228112411)) (node (lf 12953575611) (lf 1103475378200330276) (lf 12953575611) (lf 12953575611)) (node (lf 1549304248486494280) (lf 1071939182068957206) (lf 1549304248486494280) (lf 1549304248486494280))) (node (node (lf 221195) (lf 774704900767711243) (lf 221195) (lf 221195)) (node (lf 12148056197) (lf 9150611980239078457396) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115943860034904068) (lf 1103512764549021776) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57181383442468) (lf 6494019616045590200356) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1543675923) (lf 1026906487148806172) (lf 1543675923) (lf 1543675923)) (node (lf 95119165653132) (lf 8486457146985404858440) (lf 95119165653132) (lf 95119165653132)) (node (lf 936859236700815496) (lf 5682263784414951669772) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718383) (lf 1071950177185234986) (lf 17114718383) (lf 17114718383))) (node (node (lf 88520954929289) (lf 1117019161626607718) (lf 88520954929289) (lf 88520954929289)) (node (lf 29140413874196) (lf 9372026978707803340900) (lf 29140413874196) (lf 29140413874196)) (node (lf 62127843434569) (lf 936825695286984716) (lf 62127843434569) (lf 62127843434569)) (node (lf 141304358887615) (lf 1071965570348023878) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597575) (lf 3309887) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 9150566939844758159404) (lf 1318945) (lf 1318945)) (node (lf 9371810785588751483038) (lf 134701315325990) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 990912328639266970) (lf 909828290133966874) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112711552966797) (lf 1035926877187244043) (lf 112711552966797) (lf 112711552966797)) (node (lf 1892519) (lf 9150485882748046737466) (lf 1892519) (lf 1892519)) (node (lf 125908377182341) (lf 6493947543058389352456) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 891813892295540772) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 29139004465171) (lf 900818891721736244) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 9150666034429723279432) (lf 16040468655) (lf 16040468655)) (node (lf 981897982156300482) (lf 5903633720499123699724) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 140753663541456) (lf 909831590682116158) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 50031738707987) (lf 9150395794262824747036) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819259543) (lf 1103492968507588616) (lf 12819259543) (lf 12819259543)) (node (lf 132505178546321) (lf 101165002719252) (lf 132505178546321) (lf 132505178546321)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 864779649745617040) (lf 7822284277342989189172) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 141300197630113) (lf 1103512762401538096) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114587355) (lf 7231916398394055458848) (lf 17114587355) (lf 17114587355))) (node (node (lf 1433745) (lf 954873077803057159) (lf 1433745) (lf 1433745)) (node (lf 101166211170440) (lf 9372026955618059157562) (lf 101166211170440) (lf 101166211170440)) (node (lf 15503794375) (lf 7674584199774221926408) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 828759099599880230) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321931657349) (lf 981890282084319296) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783085) (lf 9150621000632472748108) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 7305631306099873546252) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 936859785516154954) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952629915) (lf 7822338307344378200092) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526453) (lf 1103472078591655956) (lf 12953526453) (lf 12953526453)) (node (lf 1728707) (lf 6493992586751244533782) (lf 1728707) (lf 1728707)) (lf 3195149))) (node (node (node (lf 1368199) (lf 3162487) (lf 1368199) (lf 1368199)) (node (lf 29140078338083) (lf 8486421107193269551156) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 1103496271069052996) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 855771896036704288) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957257) (lf 1144034160575987723) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 8486529200181396406336) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 101164197281800) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503521126143398363182) (lf 1071947978162110502) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1237015) (lf 1144026465739718732) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 9150666041026793046100) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 828759097855049740) (lf 7449731143) (lf 7449731143)) (node (lf 17181909236) (lf 936853182003937342) (lf 17181909236) (lf 17181909236))) (node (node (lf 121506572230805) (lf 9150620974244193681436) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816351084699) (lf 1103489670912180246) (lf 102816351084699) (lf 102816351084699)) (node (lf 1098995421161226388) (lf 7453277321781414592534) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211543)))) (node (node (node (node (lf 286731) (lf 3162411) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 9150485875051465343020) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 1103489671851704356) (lf 12953575599) (lf 12953575599)) (node (lf 51683154083866) (lf 828750302701420570) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 42334217805837) (lf 981870486713761803) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229502117) (lf 9371981916323250487348) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 134705073422430) (lf 117111747289283) (lf 117111747289283)) (node (lf 134155788370116) (lf 7453250307880231714852) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1812127763) (lf 1144000077460652060) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 8412697192288196706376) (lf 3288719399) (lf 3288719399)) (node (lf 1663051) (lf 6272559594774731063308) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 101166881767472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715631349909) (lf 7379472334386467536924) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098979476296319140) (lf 9372063008604333998182) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7583965261) (lf 828750302298767380) (lf 7583965261) (lf 7583965261)) (node (lf 140754603065534) (lf 114356189331536) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 873787397950718084) (lf 3195205) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10625612834976808796176) (lf 9150611975841031946284) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362584096) (lf 1103489672254357546) (lf 4362584096) (lf 4362584096)) (node (lf 14832853149) (lf 891797394520850458) (lf 14832853149) (lf 14832853149))) (node (node (lf 918828892453732493) (lf 900822189115768890) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416508069) (lf 8486457139288823463994) (lf 12416508069) (lf 12416508069)) (node (lf 8412670170696942895236) (lf 828750301493461000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008761233574) (lf 101166076461092) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 46732801187861) (lf 1035926880543096884) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 8486457149184428113996) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 7010438364923710062604) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663295664) (lf 891820490707484740) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 85232590957989897410068490) (lf 8412553052910864777244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104465954128022) (lf 1103463281961631756) (lf 104465954128022) (lf 104465954128022)) (node (lf 1080978823360118928) (lf 5903651740395191353366) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3260675))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 9150449850652492824628) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231053472) (lf 134703731900490) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 17114587343) (lf 8781442900588476366880) (lf 17114587343) (lf 17114587343))) (node (node (lf 1695879) (lf 1035940071326973963) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 8043681241621995257920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 7231889363602151653384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878283) (lf 882806693175001126) (lf 16040878283) (lf 16040878283))) (node (node (lf 117108257235077) (lf 1144019868669952064) (lf 117108257235077) (lf 117108257235077)) (node (lf 132504104607919) (lf 8412697198885266473044) (lf 132504104607919) (lf 132504104607919)) (node (lf 990906280989769868) (lf 720652913172807692) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007269) (lf 1071967774337515594) (lf 2007269) (lf 2007269))) (node (node (lf 18143888236565) (lf 8043735265026314502172) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 1103489670777962516) (lf 12953526425) (lf 12953526425)) (node (lf 1744981) (lf 7674584207470803320854) (lf 1744981) (lf 1744981)) (lf 3211535))) (node (node (node (lf 9740205138888510980100) (lf 85772107743243) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528357404677) (lf 8412670159695316156468) (lf 55528357404677) (lf 55528357404677)) (node (lf 1613893) (lf 1103512763743715396) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 7453367399271520305184) (lf 15504023779) (lf 15504023779))) (node (node (lf 9731940489) (lf 1117019159478976523) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 9150620994035402981440) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 7305793433487435923464) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114734831) (lf 792726998811541546) (lf 17114734831) (lf 17114734831))) (node (node (lf 152834129715206) (lf 1080980469002928212) (lf 152834129715206) (lf 152834129715206)) (node (lf 1482931) (lf 9150612001129799385178) (lf 1482931) (lf 1482931)) (node (lf 14966989007) (lf 792710507210866700) (lf 14966989007) (lf 14966989007)) (node (lf 140754200461496) (lf 891820484265033796) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 121506572181645) (lf 9372062967922403770396) (lf 121506572181645) (lf 121506572181645)) (node (lf 102816283967642) (lf 1103486372645683226) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967005335) (lf 855785094336987158) (lf 14967005335) (lf 14967005335)) (lf 3326231)))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 9371864818334892130348) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117023) (lf 134701180977188) (lf 140200686117023) (lf 140200686117023)) (node (lf 121510733373595) (lf 6272631660065350516762) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 95117487743109) (lf 1144000075715018763) (lf 95117487743109) (lf 95117487743109)) (node (lf 1324083581831888902) (lf 7379562422871689527354) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 125907840344261) (lf 6493884492663606050824) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 828759099465662500) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 954857689203769388) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 9371927884122838220872) (lf 4228243499) (lf 4228243499)) (node (lf 120410416455883) (lf 7231790286609372577804) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129789796432) (lf 7674728336952530599984) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 720660063086346376) (lf 9371720694350722990108) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1098979476296204436) (lf 1103464381204840456) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7583965201) (lf 765693306419363860) (lf 7583965201) (lf 7583965201)) (lf 17249067257))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 9372062976718496792620) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691389089) (lf 1103486374122078256) (lf 106115691389089) (lf 106115691389089)) (node (lf 995415378645057692) (lf 6493992592248802672672) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 647185) (lf 918839882200645643) (lf 647185) (lf 647185)) (node (lf 12416508041) (lf 8855419042361449857082) (lf 12416508041) (lf 12416508041)) (node (lf 12027628456416746422278) (lf 7674566185375712411656) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755045) (lf 7674701308757696561188) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10182981059645083369476) (lf 864793393237590074) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737416622125) (lf 8855419052257054507084) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336164282380) (lf 8781325796003048243212) (lf 42336164282380) (lf 42336164282380)) (node (lf 811091) (lf 999906881764573252) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 8412580074508629049372) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526453) (lf 1103478675124649996) (lf 12953526453) (lf 12953526453)) (node (lf 6107603027) (lf 6051252714582900473878) (lf 6107603027) (lf 6107603027)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 15235063971) (lf 8043681235024925491252) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 16443179112) (lf 5033730115) (lf 5033730115)) (node (lf 6376071201) (lf 909828290536620064) (lf 6376071201) (lf 6376071201))) (node (node (lf 927837191354318982) (lf 1035944469373550603) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745468587) (lf 9150485886046581620800) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 765686710423339016) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973761226) (lf 101166210547750) (lf 15973761226) (lf 15973761226))) (node (node (lf 117110136348821) (lf 1035937875659374664) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766673) (lf 9371927890719907987540) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465227) (lf 738667311682322444) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 1071971072872398928) (lf 8121147495) (lf 8121147495))) (node (node (lf 17594132414484) (lf 8486484144393913319452) (lf 17594132414484) (lf 17594132414484)) (node (lf 1531963) (lf 134700107366420) (lf 1531963) (lf 1531963)) (node (lf 48384216547396) (lf 8781397859094644441110) (lf 48384216547396) (lf 48384216547396)) (lf 3326223))) (node (node (node (lf 10268778629) (lf 116558434197588) (lf 10268778629) (lf 10268778629)) (node (lf 11611185315) (lf 9371900851529957670964) (lf 11611185315) (lf 11611185315)) (node (lf 55531042021443) (lf 1103503967784779846) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 7674755349754201849888) (lf 1892579) (lf 1892579))) (node (node (lf 10805715081) (lf 1144050653250650123) (lf 10805715081) (lf 10805715081)) (node (lf 26391299260428) (lf 8043699260418551283784) (lf 26391299260428) (lf 26391299260428)) (node (lf 57729796874249) (lf 882780300735184904) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192058063) (lf 7674701312056231444522) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671562903) (lf 1035947771264024666) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 9371981937213971415130) (lf 1532083) (lf 1532083)) (node (lf 16040714443) (lf 936849886958714892) (lf 16040714443) (lf 16040714443)) (node (lf 17181868252) (lf 936856481612562500) (lf 17181868252) (lf 17181868252))) (node (node (lf 990878240020267148) (lf 8855247897879028072492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356244511) (lf 134702523744288) (lf 35738356244511) (lf 35738356244511)) (node (lf 14899888278) (lf 101165136805910) (lf 14899888278) (lf 14899888278)) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 1335429) (lf 1335429)) (node (lf 12819095703) (lf 9371900847131911159852) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866543) (lf 1103478676869480486) (lf 140200551866543) (lf 140200551866543)) (node (lf 120410684874907) (lf 828753601236353050) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 112711552868493) (lf 1116987273641295879) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368227) (lf 8043681238323460374586) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 7453160220494521352200) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 7674638258362913259556) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013756563) (lf 1116987275789402156) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 9371972920119112007752) (lf 7449600047) (lf 7449600047)) (node (lf 14698520779) (lf 666609716570521612) (lf 14698520779) (lf 14698520779)) (node (lf 141303419363537) (lf 8191291214212866113584) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 828750302635262088) (lf 8043591149838238384156) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819308711) (lf 134702523547656) (lf 12819308711) (lf 12819308711)) (node (lf 132505178595529) (lf 909828289731313684) (lf 132505178595529) (lf 132505178595529)) (lf 17249018049))) (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (node (lf 7084274890716363292816) (lf 8486340042399976734772) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197744801) (lf 1103496269726875696) (lf 141300197744801) (lf 141300197744801)) (node (lf 8523604047) (lf 7453250305681208459296) (lf 8523604047) (lf 8523604047))) (node (node (lf 647215) (lf 1035933474257109003) (lf 647215) (lf 647215)) (node (lf 12416589961) (lf 9150611983537613340730) (lf 12416589961) (lf 12416589961)) (node (lf 12027736546106338197510) (lf 828752500516749320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755017) (lf 936838888352776228) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108257235091) (lf 1035930179077980218) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215908654132681342992) (lf 8855464088253328293964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082829) (lf 828747003226963980) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 108863999901766) (lf 2007267) (lf 2007267))) (node (node (lf 120409073901723) (lf 8412616103305648078876) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 134699570364428) (lf 12953526425) (lf 12953526425)) (node (lf 14698586323) (lf 7453205264187376533526) (lf 14698586323) (lf 14698586323)) (lf 3260681))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (node (lf 12013887651) (lf 9150485879449511854132) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 134702925807678) (lf 14161584323) (lf 14161584323)) (node (lf 6308954144) (lf 1071957877122252832) (lf 6308954144) (lf 6308954144))) (node (node (lf 3288473613) (lf 1144030862041055243) (lf 3288473613) (lf 3288473613)) (node (lf 102816082649251) (lf 8486484164185122619456) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120453641) (lf 792708308187611144) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857051963562) (lf 8781541983078813581350) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7822230220957885309074) (lf 954875281389813836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174817457) (lf 9371972926716181774420) (lf 16174817457) (lf 16174817457)) (node (lf 5302214727) (lf 828755799320117260) (lf 5302214727) (lf 5302214727)) (node (lf 66528373178456) (lf 122058139566174) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 88521223397525) (lf 8486529180390187106332) (lf 88521223397525) (lf 88521223397525)) (node (lf 34088820228122) (lf 1103475377260806166) (lf 34088820228122) (lf 34088820228122)) (node (lf 117112149942421) (lf 7453250300183650320406) (lf 117112149942421) (lf 117112149942421)) (lf 3277077))) (node (node (node (lf 13490069641) (lf 126454038577163) (lf 13490069641) (lf 13490069641)) (node (lf 125905692565667) (lf 9150566944242804670516) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 134703731245130) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 8781587015776552484896) (lf 1859747) (lf 1859747))) (node (node (lf 14027071633) (lf 864776900563173404) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 9150503904843137646664) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 936823495189987336) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718439) (lf 909820589123387434) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302679) (lf 1080989265095950436) (lf 1302679) (lf 1302679)) (node (lf 12550824083) (lf 8855473108646722584676) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297862) (lf 1071957875780075532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826908110910) (lf 909835982286176326) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 2214846487) (lf 8043618180232095678508) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893935505438) (lf 1103496268653133856) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 5973385289) (lf 891795195497594902) (lf 5973385289) (lf 5973385289)) (lf 3195173))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 548869) (lf 548869)) (node (lf 6375596059) (lf 8043681230626878980140) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405487) (lf 1103478676735262756) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794139) (lf 6051252716781923729434) (lf 1794139) (lf 1794139))) (node (node (lf 352267) (lf 837755296490422283) (lf 352267) (lf 352267)) (node (lf 15369412773) (lf 9371972909123995729972) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342723) (lf 134705073340504) (lf 112713432342723) (lf 112713432342723)) (node (lf 55531914428452) (lf 828755800930730020) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1812111379) (lf 1035913686403563548) (lf 1812111379) (lf 1812111379)) (node (lf 96768634421388) (lf 8855392028460266979400) (lf 96768634421388) (lf 96768634421388)) (node (lf 110514207752328) (lf 5903624713299868942348) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203773452495) (lf 855785096081817648) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 101715631349911) (lf 1144040759390879846) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557064724) (lf 9372063007504822370404) (lf 3557064724) (lf 3557064724)) (node (lf 7583965263) (lf 1071933684510818316) (lf 7583965263) (lf 7583965263)) (node (lf 141304358756543) (lf 936859779073704010) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335443) (lf 3326271) (lf 1335443) (lf 1335443)) (node (lf 4362346527) (lf 9371927868729675431980) (lf 4362346527) (lf 4362346527)) (node (lf 1581121) (lf 1103512761730449446) (lf 1581121) (lf 1581121)) (node (lf 999919527894007962) (lf 936849887898239002) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 774704907479523460) (lf 1116991671687872519) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503515811) (lf 9150503897146556252218) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 7674539163777948139528) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 936849888569327652) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46731190509587) (lf 918833290231250996) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452199) (lf 9372026963314640552008) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 6051207673089068548108) (lf 1679437) (lf 1679437)) (node (lf 140753663541424) (lf 936853188446388286) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 85231410240267290920763402) (lf 9371756723147742019612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12013854871) (lf 1103496267042521096) (lf 12013854871) (lf 12013854871)) (node (lf 1080978823360118984) (lf 1071957876316946452) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 864779649611399312) (lf 8043645206227906461748) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 869299194036617376) (lf 134702926594110) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14967070879) (lf 7453277327278972731424) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695889) (lf 1035937872303685643) (lf 1695889) (lf 1695889)) (node (lf 101166882275464) (lf 9372062984415078187066) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893165251) (lf 828753600028393480) (lf 13893165251) (lf 13893165251)) (node (lf 13282160193960349040712) (lf 792724799788285990) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516339658901) (lf 1026926278358106176) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 9371981929517390020684) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510062301325) (lf 7453205258689818394636) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 111063023157322) (lf 1728691) (lf 1728691))) (node (node (lf 981886983818403986) (lf 8412634117704157593628) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288703129) (lf 1103475377126588436) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728659) (lf 7010501420816051503126) (lf 1728659) (lf 1728659)) (lf 3244301))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 55528357404707) (lf 8855355988668131672116) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161633475) (lf 134703328460868) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 8191210140623480274976) (lf 6778806339) (lf 6778806339))) (node (node (lf 3288604689) (lf 1117018059967332363) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 8855464081656258527296) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 999900281473581064) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584177088541343790) (lf 828759099868315690) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1252017190627065862) (lf 981901277200597076) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3959857203) (lf 9372062998708729348180) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 7010555458514021908492) (lf 7449862223) (lf 7449862223)) (node (lf 140754200461496) (lf 8191291221909447508030) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 88521223348365) (lf 9371981903129110954012) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155454634) (lf 134700241453078) (lf 104466155454634) (lf 104466155454634)) (node (lf 9003002017000365523092) (lf 792716003695263766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227927)))) (node (node (node (node (lf 548875) (lf 3195179) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 9371846803936382615596) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 1103490771363348516) (lf 12953575583) (lf 12953575583)) (node (lf 51683154018330) (lf 7010483408616565243930) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 80999653353768227677749252) (lf 1035913683047514123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 9150666023434607001652) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 134706147213416) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370084) (lf 7674611236765148987428) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 10134659219) (lf 810742501127651372) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 8486484168583169130568) (lf 4228259887) (lf 4228259887)) (node (lf 99739700883462732043010058) (lf 6493920523659648335884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913457) (lf 1071957878195994672) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094446217) (lf 8043555121041219354652) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098979476296319124) (lf 9372063014101892137072) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5436448785) (lf 720657311219318804) (lf 5436448785) (lf 5436448785)) (node (lf 140754602934462) (lf 1071971067906162768) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 88521357631641) (lf 9150620983040286703660) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738289045536) (lf 134701583630378) (lf 35738289045536) (lf 35738289045536)) (node (lf 14832804045) (lf 909811793030365210) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828892453707908) (lf 1035930175722176523) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11208532105) (lf 9150539925943575281722) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172895966150788) (lf 7231844327605877866504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857387475110) (lf 1071957877390688292) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 46732801122309) (lf 1080962876816883764) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040452263) (lf 8855392030659290234956) (lf 16040452263) (lf 16040452263)) (node (lf 44535388872717) (lf 7305586270103599759372) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 909834889216999492) (lf 974947) (lf 974947))) (node (node (lf 87421711769747) (lf 9150422815860589019164) (lf 87421711769747) (lf 87421711769747)) (node (lf 101167016493206) (lf 1103464381473275916) (lf 101167016493206) (lf 101167016493206)) (node (lf 1080978823360086160) (lf 828747003898052630) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3178841) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 9371810779537410097204) (lf 11208532131) (lf 11208532131)) (node (lf 1153027619828400288) (lf 134704134553680) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 17114587295) (lf 855785095008075808) (lf 17114587295) (lf 17114587295))) (node (node (lf 1433759) (lf 1117004866834595916) (lf 1433759) (lf 1433759)) (node (lf 10994466657705893576714) (lf 8412616123096857378880) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1646665) (lf 7453250292487068925960) (lf 1646665) (lf 1646665)) (node (lf 16040878251) (lf 891813892429758502) (lf 16040878251) (lf 16040878251))) (node (node (lf 117110136316053) (lf 954873082366558280) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460909) (lf 8486484175180238897236) (lf 12953460909) (lf 12953460909)) (node (lf 990904631520952460) (lf 8781370831999322030092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 114361558040656) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236557) (lf 8412670146501176623132) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 1103490770289606676) (lf 16711688377) (lf 16711688377)) (node (lf 48933972369429) (lf 738672808166719510) (lf 48933972369429) (lf 48933972369429)) (lf 3244303))) (node (node (node (lf 9740205138888510980100) (lf 94568200896523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528894275589) (lf 8486457135990288580660) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530236715075) (lf 1103492972668338246) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876195) (lf 882793494874718240) (lf 1876195) (lf 1876195))) (node (node (lf 10805715085) (lf 1144040757645852683) (lf 10805715085) (lf 10805715085)) (node (lf 26391299309604) (lf 9150666030031676768320) (lf 26391299309604) (lf 26391299309604)) (node (lf 57729259970569) (lf 7453367386077380771848) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194319) (lf 792726999885283370) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893331) (lf 1117009266021957716) (lf 10268893331) (lf 10268893331)) (node (lf 12550840499) (lf 9371972930014716657754) (lf 12550840499) (lf 12550840499)) (node (lf 16040730831) (lf 855785093665898508) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 891820485338775620) (lf 2105589) (lf 2105589))) (node (node (lf 720662262378037388) (lf 7379508371979579588652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 134700510019610) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14161600663) (lf 882806692101259286) (lf 14161600663) (lf 14161600663)) (lf 3162395)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 8043735273822407524396) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 1103503965503078436) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 7231862351899992031258) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 112709673787525) (lf 900814488306286603) (lf 112709673787525) (lf 112709673787525)) (node (lf 10847144907794593103878) (lf 8043645209526441345082) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 6051207670890045292552) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616135) (lf 7010555471708161441828) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 1026915283241828396) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 8486529204579442917448) (lf 7449468971) (lf 7449468971)) (node (lf 13893214411) (lf 7305577262904345001996) (lf 13893214411) (lf 13893214411)) (node (lf 62129789796400) (lf 891809489148756016) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 828750302635278484) (lf 7379508363183486566428) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819308723) (lf 1103469878763061256) (lf 12819308723) (lf 12819308723)) (node (lf 101553901283135817486237712) (lf 792714904183635988) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17249067249))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893785) (lf 7084387492795500675124) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744825) (lf 1103489672657010736) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 7453223284083444187168) (lf 1826911) (lf 1826911))) (node (node (lf 253963) (lf 954868679756480523) (lf 253963) (lf 253963)) (node (lf 12416589989) (lf 9150566947541339553850) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 720650714149552136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 7453367401470543560740) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10182981059645553156100) (lf 900822190256619578) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 62126769446959) (lf 9150566957436944203852) (lf 62126769446959) (lf 62126769446959)) (node (lf 43985633050636) (lf 5903651734897633214476) (lf 43985633050636) (lf 43985633050636)) (node (lf 811059) (lf 107764488405060) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 9150449837458353291292) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515701) (lf 134702523580428) (lf 1515701) (lf 1515701)) (node (lf 5704933443) (lf 6493974572352735019030) (lf 5704933443) (lf 5704933443)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 11476983971) (lf 8412616116499787612212) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 134706147819630) (lf 5033746499) (lf 5033746499)) (node (lf 6376005665) (lf 936849888300892192) (lf 6376005665) (lf 6376005665))) (node (node (lf 1187857) (lf 1117009263874179079) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 9150503900445091135552) (lf 102815948431523) (lf 102815948431523)) (node (lf 40136939708425) (lf 7010555456314998652936) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973761194) (lf 999900283486847014) (lf 15973761194) (lf 15973761194))) (node (node (lf 117110136283269) (lf 1080973871933161544) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607917) (lf 8486529211176512684116) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436465223) (lf 828753600296828940) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 122058139484248) (lf 8523800679) (lf 8523800679))) (node (node (lf 17594132414476) (lf 8855419025868775440412) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576050203) (lf 1103512760522489876) (lf 34638576050203) (lf 34638576050203)) (node (lf 48384216547348) (lf 6494019608349008805910) (lf 48384216547348) (lf 48384216547348)) (lf 3178773))) (node (node (node (lf 110511187370117) (lf 125354527219812) (lf 110511187370117) (lf 110511187370117)) (node (lf 12148056227) (lf 8412697181293080428596) (lf 12148056227) (lf 12148056227)) (node (lf 46734412161093) (lf 134703462809670) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 909815091565248544) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456905) (lf 774704908015599644) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 8412634141893413404744) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745161) (lf 7674737322161552801800) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058031) (lf 855777393594843178) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1253527) (lf 1117012564556841050) (lf 1253527) (lf 1253527)) (node (lf 1466531) (lf 9150666044325327929434) (lf 1466531) (lf 1466531)) (node (lf 14966972615) (lf 101164465717260) (lf 14966972615) (lf 14966972615)) (node (lf 2089087) (lf 107759119564868) (lf 2089087) (lf 2089087))) (node (node (lf 990879889489035404) (lf 9150395803058917769260) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 69823350956091) (lf 1103486373048336416) (lf 69823350956091) (lf 69823350956091)) (node (lf 14094483606) (lf 7453340372176197894166) (lf 14094483606) (lf 14094483606)) (lf 3178785)))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 1597573) (lf 1597573)) (node (lf 14966579351) (lf 8412697176895033917484) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866527) (lf 134702523793446) (lf 140200551866527) (lf 140200551866527)) (node (lf 999920078253867210) (lf 7453250302382673575962) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 95118293049477) (lf 1116987273641295883) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503515811) (lf 8412616119798322495546) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 7674521149379438624776) (lf 125908377247941) (lf 125908377247941)) (node (lf 4353927054535982596134) (lf 792723700276658212) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 14161240211) (lf 1144008873553674284) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 8855473093253559795784) (lf 11879702699) (lf 11879702699)) (node (lf 13893198019) (lf 8191020978444014092300) (lf 13893198019) (lf 13893198019)) (node (lf 141303419363505) (lf 1071953475720118320) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 8412526031313100505116) (lf 1269787) (lf 1269787)) (node (lf 12819308695) (lf 1103486371437723656) (lf 12819308695) (lf 12819308695)) (node (lf 132505178579145) (lf 936849887495585812) (lf 132505178579145) (lf 132505178579145)) (lf 17248952513))) (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (node (lf 725166411895472272) (lf 8855274923874838855732) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 106115288670369) (lf 134701986283568) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523603999) (lf 7674611234566125731872) (lf 8523603999) (lf 8523603999))) (node (node (lf 81605370723245044590002182) (lf 1080969471201902603) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 828759099600830600) (lf 9150620990736868098106) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490512067) (lf 7010501413119470108680) (lf 13490512067) (lf 13490512067)) (node (lf 66528037642341) (lf 1071946878650351652) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 99516339626131) (lf 1116994972370796602) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914795126800) (lf 9150611993433217990732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121509793849541) (lf 6272613637970259607564) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007251) (lf 999907981276201030) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 8486403079600620503068) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515673) (lf 134699570495500) (lf 1515673) (lf 1515673)) (node (lf 14295916739) (lf 7674566193072293806102) (lf 14295916739) (lf 14295916739)) (lf 3293449))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 15235113123) (lf 9371846808334429126708) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 1103503967247908926) (lf 15235326147) (lf 15235326147)) (node (lf 6308888608) (lf 7305766425083811184672) (lf 6308888608) (lf 6308888608))) (node (node (lf 5435957261) (lf 1035947767908483083) (lf 5435957261) (lf 5435957261)) (node (lf 12550791339) (lf 8855419045659984740416) (lf 12550791339) (lf 12550791339)) (node (lf 57730333745223) (lf 882806691161735176) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 936839987864404006) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 1026932875427872844) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686353) (lf 8855473099850629562452) (lf 16174686353) (lf 16174686353)) (node (lf 6375989323) (lf 7010528436916257636364) (lf 6375989323) (lf 6375989323)) (node (lf 8121139304) (lf 1071978769453793374) (lf 8121139304) (lf 8121139304))) (node (node (lf 88521223397517) (lf 8855464061865049227292) (lf 88521223397517) (lf 88521223397517)) (node (lf 32438948806682) (lf 1103478675795738646) (lf 32438948806682) (lf 32438948806682)) (node (lf 121510330671253) (lf 7674611229068567592982) (lf 121510330671253) (lf 121510330671253)) (lf 3293461))) (node (node (node (lf 13490135177) (lf 136349643374599) (lf 13490135177) (lf 13490135177)) (node (lf 12148121765) (lf 9371927873127721943092) (lf 12148121765) (lf 12148121765)) (node (lf 97926090784102505085681668) (lf 1103512764146368586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1071944679627096096) (lf 1876069) (lf 1876069))) (node (node (lf 14027202705) (lf 900805697582202908) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 9371864833728054919240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912455598217) (lf 936823496263729160) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911055) (lf 936842186887659562) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520954929301) (lf 1117018062114979940) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 9150621013826612281444) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 855760900920426508) (lf 1712209) (lf 1712209)) (node (lf 69826907979838) (lf 936857580050448454) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 4228128799) (lf 9150422824656682041388) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608856825886) (lf 134700912541728) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8120901717) (lf 909809594007109654) (lf 8120901717) (lf 8120901717)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p39377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8e10280e300b20f5c18790a10fc621a43db8059010e417c42a881321ba0b4281ec2d1207a2042889c6512223170c31247918dda1e5c3c8502da0be209642a882490431dc42244805863208141eb902d080620144338820908f20a442347ef90d21fba404c08301ba0bb401d808e8f5f005c3d78808a21f04140b3510d805212ba885c21b21f1442610880d4a20f00ac257510582de0482881c4c50bed420e84182d09f5b012c7d6429780ba0a5a880c211042a17d287fc17d04451f4610f83b2817f1f4405f47ab80ba1eaa87ec0ff21f715ac06a50f981fe43de2b680d4a0e341c404950f58af20352879c34901a943c61a580d4a1df15e42f950ed81ee03523eec85f0fb943ae214822ca1d3021c81f50e7906a1eda867c059219d43961df83aaa1c703cc05650e181e6029a86fc4570a254376002806aa1b70c4c81650d9906e210e43588428f970c7c06a406f80b202fc3e588690f6e01bc002902e86b30d6406a50d781f608fa41cc05101511f3e05f87cb0f9e21a443387b7107201b400384b4a1ab019419080d4a1a7013c05750d18062024a835c0e30aba41aa867c3411fb240b2866c55500b2115c26e84b6909321242cb50cb81e21cb2864c5a301a91f563ea80be8c831de432050c78ef2100a862c0bf0f9621a43db806ea1870144053416980b205a2860c7bb109541ae271805920d542fe3e580bea05f40bc14b50b580b242d285ec319207542ee3dd8818a173016403687b710d21f8c0b450b781c201ce02c8072a16b00d403550b381c20c3481d50b184420eca857c05920a142b62148340a077016482f885510120a5400880052075417e02c87bf0fd6417a855c05902d9208e42f8822a08b005c05f90450f4d20be433882ea1530944181483f905220fa838d071017d1f363e680bea08f0f5c05f9047034d429e1928724a0f741ec11650a580b20364047806d21471eec3e350a1821a059a166c3d70599427e10c909d8646109284dc087059942661fb842aa12f016407081fd045a059c3f387f8a12b213441487c8a0eb03c417e90748f5f21543d747d38fa602fa849c36707053f5e079872c901b20347eb833ca1230d9c1ef508f85620eca846c3bb0759422e15683b2a04b03bc81247d98fb221ac3dc50898ade0352843c57b0ca142160c8843501ea08f2841c0bf208a203a840c869101941fe11080d4a0fb219c402507b8ff21eee43387baa07f016c81f507986ce0e0283bc80f20b20cfa7e7c0471f9d1f1643587c4902b205419f5075809e029a3d5c0bf0f9e1eac402829aa0e721ac407506380ba418a838c7cb10d21f0a837c0f30a8a415602880aa90030374176833e8f6b011402381f48f6320fc05f87b50fa91e9640088090f4a1ec43db883d20a941b63e780bea0d702fc3e587cf0f4a1eac3db883920ab41540375069817e12dc3e7906790ce20e2832c80910aa20f2831c24d052d418622b84bca0bf01ac0018166a0bb023c19e905b8f8a41664358816a0af15a406a47e790ce1f9a40dc7b11035415600384b6a04b079c812505390d21f8a820c05b208141460359027817e409c3db47f590be1fd2819c05d206602fa81bd0371001413e1018166a09b0cb41d7504b90d220023f8c86b0fe120d64348834a09302fc823c7f1208b21ac3e6504388721092819d0330fa54106086903f817e1f3c81ec7ab0fce05a23f4c7e910be201a81dc16700d640e63f1903790d21eda81ac86b0fb140ce14a90318f622022817c809017e1ec43e9502d849a0a52815c117039140a619e8815817e2054813c8690f95409602680a6a0471d5c3be50218ea61d7a80fc0d1084940763cb86f30f19406e3a784930c5e17823b4c74f0ed1096612c825b0e913fb63198feca033164432d5017847640561ad844ea02701ec0cd50118e721832807c177075d403604d8550a01706840ea50098ea61dfa802c7512009401e199842aa00b0db41c750038eae1dfa3b3c74b0f361d9a3b2c74b0f361d92800c74b07861daa7ffc25300593ff62da860c9ff71d3c2dd86310292178a7fcc22b08593fde1e48ff29feb01fc2844ff38e9e0dbc0a7838e9fe31e743a583cf0ed13fbe07e844e86c31d2c3b2434d86c20d3406a4fed8472026c0f94feb86520b8a2d8c62b0a3a15222d3c5a7018e16c27f4c7950ecd3f9e00d802909513f962f885eb02413f8e3b88241047e084c2244fb588c23ed27f0c17f1fbf043c0ac4b439fbe2d0c35986bf16892d0e5a486b516853f7e59f8b3d0d722cea7eecfdd19fa136c67c4fdd9fa233fc26f8cf69fb70cfc7ecc8011faf21a440a481f90d2207a7eac7990ee93f4e06380d1047d3f4627884d919f53f3e03080f5031602027e6c83b1f97217c3f44fc986de0e32066c0cd0059094e12982550e913f1e392872d064a3f162bd80d49f871d0c2fa476d8f3a1db27e0c0f50422061411f424782fe043c0ad4241848e030c1204fbf8e961da27dec56d0b5d3eee06782429f7303ec1b14fb7864a1c227dac5710a493eae22d8faa9f6715ac03384f908b213327d3c56b1f4d3ec610a856d0ca13ebe030856b09fa13327d6c06101f213fc0404fab8a723ea62b485249f4f13f42d74fa58c661dd27d1c25705c53e863a383bf1f3f0a941d74f9d823e070a7cdc5bf0b8200b27ccc7611f2f1ccc1c04f9586721c6a7c9c33905dd) (q (ReplayFast.packedGroup 6 0xce4178521f825a076290ec51d0c3d486e39f8774a43347e446a521587e210b2908c2db0dad481e1ef88ae914b481c90888df242a22f445288af0eea1cfc8ff888f0372191431052178cde1a3a90ad207242a22bc452c775010a021c3a890911149485690888df0816484e322878ea423481c042808923f223543a78774a4170b6c1f35207810a0224903920b111d481e90391ff117948263768724a40f4824457840b0f1e1e3431b86ed11d64834903520fa40a2332906c0850112183a905c6310c5a23548fc88dea4130214044808707ba0fc43c7878d0c6e1bb430788eb240f237c902862b1199481604480832401480e1a78448a403163429951ff810a020c8fec22b03ad47ee0aa85e2a3f316d430851f780ba20f4833903120da003414b51f58112158442d51f381de03528f8cfed01a947be3158624a3db03f412151eb8f8a20da6b4c0e501b2038c6b451e988ae138c8f3d1d7096d479610a80fd21ed3f4602d8fd11f9a059a8f1d0530f8547860e9808e87fb0c3c21483fca3bf00dc07184ef00d9477633a86d4a3b70c3c21487d3104a0ff28ecc0dd0a5a00f404951d7a1ce01b28eac0450151474e32185c30c3d474610b81170381473e30c8f9ca39b031c33a914ea3971c3434b86e4a3931db412151c7885247160ff907aa38708240b351c18222083c0ee81c0a37f07040e2811f0c3d41de173824b20ed46f601a806ca3770c944325167a2ce1c2288ac67d222946e602982c4a36f18c43ba446388ca118c3a447d5810e0c5484187d5002a46d641f84b4a08f021c18a9046a107021c18a83d7210540de81b82969027204c3f48294a36711143ba51b18ad613328d7c5bb0bc146460f39190a35b1be43c551ab8b6a182a8d4c06701a9469e124913d216946961b6838ca347018c10e80d4a34301b48cfd0a301214676029810f0716466e0c18158a333061c11e51978e061e2a8cac66f0d19464e37686d8a0670c4c1268087206546460bf823ca213018c88447238e461dd28c7c6650d0d463606c803100d5462e18b906ca313034c2d451878f321e328c2c62f0ee9460e1eb83150fde42048c0801105a146061eb8205034d45fe212917d86ea0fb2204c40901a945ee191822121f145e61108fc48fff092c16787ff04e145de38486750db545d62dd901aa2e7114c25a51718dde035288bc21d00c6445a8b7c031039e41ea8b1c57b22c545b618686990e1e1b927e2c3311f8945ae33786daa2d31f6c3e351678cea1ab28b2c7e905353e267c585671f11458e3c4914ea2c31fbc0d4515f86ce0f628aec52f0121456e31785e2a2b3412c86d51578ad616a2890d121216907b607981ed0a8e02a28aac02b0955454e27b80729fb70c3434c870f1fb60a5a8a8c80b107e12e2424c85b1091453e1988708a29b04fc13b802ca297174c09950cf85ca433a8a4c6db0cde19f41485147a24201ca8a2c2530521450e036903721b545063dd806ca27f15e422c84cca247038c2799122a27b1edc89dd04b052944e619890f4a26f167c3965077861641dc167513586621e142125133a0a6413a898c1fb039a00cc83d512f88b212aa896c459095905a603587b720a605a2406c08705ce092c406512b81fa08fa894c45f08ba1d22893c06b224b40e482751238e22156c2cb51218f6e447e82981668fff1ffc408505d81ba00ec176905ca23b03f42d4511b8b1614c2887c671005943f623b85d4a1bf1f9c0b350d1900e3f2c0b350cf8396029a85fd07d052942ce14d90ada0ca12da406c30b10194176041905ca0e3020c838502f80ba40ba835c08920d5429618690ce8f4b017c3d2480580ba2012166c0870599418618790ac9fc7022486f46418ace19027e8c55f20c121ae04190a490d318c47f1486783fa443a432c06721f905a60fe816890c707f485948618106434242fc4f31fa101ae02c806a80e30164038406d80b201b20d3c085034d0a5602e82948127020c04942cf810e0b3a0d4c085035106b604281ac8973017c25c44b780be12da047c083011d14460448510896b017c25a44bd80be12f225dc05f09750a6602e82988537017414d416b80b605aa0b6c05b02d9059e02d81668a1f022428740918106024242ec58d0a610b4604382d08a27022428941ab810a06aa3d4c8670f511ffe43387fe8fb7219c3ed475990d21d62335c8690cd5216e43490be8f4721a43d1485990d22172420c869108120a6414886290af20a442d484d90522132419c8291065215642a886090a7215442c485190be214a416c85f10a11fee42f87fa8f4f21ac3d347fd90d620b23d9c86b0ff91d6643287588cd7215c33540178f66005a3d6c7ad002d1ea63d480168f4f1e9c00b47a38f46005a83dc0e100b241ea86dc05d21b5413e086805b209d421610990849fd31d2c7f4476d8e961db27d3c0f91f4d446607e8fbc8d1f1d3434743918ea20e421c9c7510725178e3a785e2899b019c266408180c20202346c74d0d191a4e3a686928d231d3434845e98e9e17a22f2c74f0bc917863a785e08bcf1d3c2f3438f8ea20e3a1cac75107290e363a8838c8ed71d2c3b54fc98ea23f2288bc3312111203640682cea0f741ec03551158cf600b286ec63303e1416618780e708520cf2407d059101d42861729024a07b021410283d7021a017418c824d2079204e102805d2141) (ReplayFast.packedGroup 6 0x5400291e6a6f700dc036937989021ff43dc537786ae113a9bac7b7106a12d28f5d1eb01214dce85d833ea6e3019c03185bb0bed4dbe3ab936d8dc21dea868d0d1052d4dae9b383c101960324032806307620ebc3b6837508494da631681b903e14d9e1e08fe8a6cb019c03286f30d5d4d8e205844ca6c318b43ba535f80ce01949aec66d0d594d6e36886d30d510ff60ff83fca6b340e40b65357861a40ba3d2c7a5052d4d5631681f6a6a7114c26984b4a6a309249a7c31b052d4d360af8159269718c42f05141a282212a9a4c04501da02029a3c5550a52143c23f8845905e21129a2c0cd09994d0e2bc84cca35b1e5c8d653418cea1aa299fc541267b116c292533b820e07440d446198c3207220d6c6090359431e106831d218d4ce607781df014d4cde2e284690e914cd6060845b00aa00b2999c61b1f694cc602a850909554cbe315851523a54cb625280530d214cae112842ca6531b343a4532792562414992c12d12d14c8e04681daa6431bcc3c5531f8eaa1d7298ec5bb0e914c6e35f9020a6331cdc1c253178e62175a98ac3b920094c4e20892cea62311e43618682a61f1afc986c6850e5e1d7a985c21325094c263a9875c8ba31cd42e88686a60f14742a753058cda1a32981c6b72603199434152738d1e1a3402b9272a5ff023429b526fa4de0e0a97ec7710a2e153297dc37302860e4a97cc63b0c154bde0528302a5eb122c24e802ca21b006c88652f380a202ba978c3330e2d4bbe1318684a5db13143565037a06e01b2975c6370cbd4ba603f82c8a5cf0fc480e4d5d85da3572972c79d0ed1162e2c58714a5c7199439d516f83f645ba970c58d0cb54b7e03f819aa5bb11f434152db8c66153296cc6df0ef94b5e03f84c50a0d4b566c68d8b039e3442969c12325a317fc90352cf8f321e3a91ec79524794b3601891e98aba47a2965c7510ee94b2631d860ca58f00c403690a310c14b162da85d6a5871bb439552c1810e0c2c3e950d98aba115c25e90d90a254afe07f85aca57b158422b869d09794aee34e84baa57302242af885aa56f0c64106906ca56b038c0728e9ca56703c417c80aaa56308641f181c0a55f03ec93f52ad81f64aae10a80d4a5530c7c17b92a784a20b8a952cd7b00723692951c04901014a8636186bf163d4a7e35c86bd0d6a2c6294ec4bf00594a560319294a3f716ec8fd529b8a5614a468a5299867210aa94bd1d709694a5603385f8a52703f40778d1aa523155c26e91d709754a3e3889076a51b00c4945c52b01214a26029815e834f080c08681a6a18343042cb4dd585623752943d0a3011d452e020914aa50b0ca406a47d989da174c3ec806ca50704140868d048fb31f640995281823a07223d3c7a70f7149fe10980d4a447015c016509b8cee1d22407c30b067a203c84d520f8616092c17382ce9a77159434b84b691df1c441a048ed8ae24a02475c3e31fd5237e1f882cb07cd235607880aa919b10141ba83e6917b18cc05281f6915f15ec7db48a58a52196a44dc6650d09223e13f838c82c704440e0415d82c6006c0ae43d191360f44447489b8112021445288ef113648c446f489b91aa23b4316874b0eea1e7445e920f11d6020c043922311aa23b4316874b0eea1e7445e88a511de021404388af0372226c0428083010e233416d8d3aa41f18b4941489b8c5a2354476874b113649fc475489b8c5a2354476874b114a23bc04280870eea1e7444d88bd03ea06e4457d26b115d226e942889b014a483a942c8d511da1e7493488bc919b18b40f188cca50723544768e1f8e9649fa466c8d511da1d2c93f88a5010a022404388cd0a3a18943118e1f0e861b54195857b0e1121f607985ac87a3235447691ff117a21f43ce83d11f7d4a0623084cca4ff1e6c3ba527d84d60bca258c7370d0d129e253801f096149ee07980aaa4f301442a0927388b612a291ec3d31f7d235691e927311aa49d446f88a5246623ba93bc63b0cb949d631485bd0bc549ce452924311dd49c6044808308fa14d2937c7370d0549b62de85e6a4d70fdc1ee52698106021c9105267837207d2932c6df0ef5498e24f85e6a4c3180c3b0525f8f3e0d7439348cd919a4814475525d8932496e2dd85e4a4b317fc3b05257877e067292ac5bb0bc5494e24a9194a4a305c47e1524f893e1a42926c1770759492e16d83eca49319bc36a5247837249161ba83e8a43b18ac90e523b8c5a48ea91ec8a511de48f446a92438bfe48aa91ec123010a020c91e81d9111d490623685e0a47f05dc2fa523d829221f291dc1b90c4148e61b28382a46f097412f8748a46b19cc0165233810a0224918c63b0c1d48be03f850aa4571d4c3b052198f3e0d74227520d86521092903c5d70e621d82887c72f0d0538960a985e6918f19cc88748a5914a231c32288de918f229431b920c914b0214044922b11be486491588df245e22943ca88ed0ee2021404492070c0617842f1887d118e04f42fa85f31ff6124c0ba81831f6a070c7125207a456237c91788a50f2a23b43b792070e9248c4457841b0f261b3c1f35231810a021c1ef87330ec1481e042808706ca0dd4903522f810a02242d98610a45b08942bf8660a457170c452879711d61dc404480830c3e147490088cca45306e4913c5c30c410d6636f878a868f0d1c1ac52258df60352911c89b2443))) (q (ReplayFast.packedGroup 6 0x54260518302aa0f0214041921eaa0b15a42d755038b7617caa80c6bf0d86296aa7fc60312a553f608785f49c4b18bc2508e24a9f70eec1d854f982220562a7bc7950f1d53d610c8424a9e7048c84954f1a63e2a32a77c5ff0ec553b62d080d4a9d715fc38d54e98b8a00b2a73c123070553961a98306a9c708bc06a54e1833e07d2a6fc1b103e553763cc878aa9b70fc43c954d983424242a6bc12d2125530e23494c2a9ab097c128868ea9a7171c01654d18d724082a67c6b9263d533624a9304a9970eb4a64c217022e070aa63c7390bad531607e85aea987116c34652cf88164b3aa60c6bf0e2d52fe0bb85f8a97b17fca1854bba73a1d7aa5cc41b0f2552262da9488a96f1254a3854b587e2067c1f454b3825a52c611581daa95f1aa4a56c7430be552ae33286b30d0552a60248306a94b0dd4a5254a786ea10641d654a58e961d22a51c12d12195286016837d1fbb171c3a4485f9fba217aa4fc5b525f152762e3817b0bf523f609688fca93708ac32e549981d62122a4bc4c5283552561aa8306a9270fdc55e549187ee457aa47c34f060d523602b8550a917125c2a85489825a175aa43c4a3051e1a426d3cd991b4e1de46d1548593d204b45b254838dc2408aa40c20f01a951fe2518550a8fb098c1c3547b825a0e0aa3cc12d070d51de1418690a8eb08aca39c3f70859228e46788a2a8e30a0c349546f93861afc4e0546d8bfa17fc4e1546b8bfa17fc58d546985061a3aa33c12d0bb551962c88660a8c708ac0ea546182220582a2fc22b15dd51761078242a8b7159c838545986a20c1aa2bd1d10be9515639c8382a8a717f42ff8a5ca8a317fc498514d850a4532823c205208d420e1029082826b010409a53c38d6a4fc29a3c455268d4ee62e1923ea60711e498148ef81d623ba95bc05d256d4a4607292909fa3082c7e851cb8aca472a409c3191025429607190a4a75b041c9e1403b80764ee29d0d3ad274106b610381aca60f18ac983531d8e9e4c7295dc56525754a8635a92a0a2bb037c8ae52af86464aba8f0c03923c10b3618a82cca0c3039c8304fe38aba3f8a320c20d0c8121ae018886aa88718b4a2154018aaa50029fec21b27f94f9e10d93e6a78f00e49e353878c664e1a9bbc79f26ed513e359889aa45318b491451ed842a47b2433c05b10cd218606c8860a52f1e6494b544d86de0f9a30cc21b0c314c560a39314a6431e5c990544b8436473a0f6c04d03d951263ca878c9f470c9c7d15447809e0a42a22c69d0f49510e0dc8622a88306e4a1fc6210e8e0fb2a1ec085010e4242a1dc57b28730cac06a543784d64c3aa1ac123070d50ce1ba83aaa8631afc3b1542f8c8a1e2a94bc4110f1904d62e981348f9f1f3c000800f252d50b625691e7a71e12aa14cd1e7053150ae3a286aca853038c3d254278e8e0ebaa12c033238d508e1b783e8a843114c25c541f85ce41623d2d1e70f4950762bd82210f121942a0dc5c30c8a17ca913c645244d5066029816095731afc35c8ab8a74f1b0435d86c516fd4e6e07882fd06c53f769cd8fdc90bf4e6c67f885f1a014e6e9d3939a968f2c8c23c8b46a82f2d8423e8b44a82b1acc36086bf1641504e58d929f162d4ffe01893fe8c33047c30c4fc580c203b47e254118fd205b2a07c249281b0c6414a51d581da4752a05c5bd0c41058e10d8162a8131d2489494078cf200b2a02c5ff0eb9500e3cf872aa8031154294850ea7ff0364943806aa32308440779190a7fb15cc30d8650a7f719ec28d86d4a7f3018c1d382590e9211a401653f7803e116c99b836d26994fd616d8300a7e708dc3cc844aa7e31d543af534f8d3a4d3a9f7c63303ed4fb631785e6a7d7077c05453e98dd61aba9f3c61b03854f8e0fe93e2a7cb1e5c3c553e381ce40fa9f0c7970ee94f7e2a285a8a7bb04140b353db8a723eac9ecd27509514f5e1058166a7ab18c42f453d3867210c29e8c2b70d1d4f3e2778c62a79b082485e53cb83fa41ea0b4c10501c200cc0b453c98c5615329e3c1d301b602429e2c63124a94f0e01c81d102654f063ed87f2a77f14b404851698072036c8b453bd8e86179a9ddc06700ca1ab29dcc2ed01254ede2208774a76b092414a53b3a70a16ba796d3b319c213b479653b389c2134c66f529584561982467c8cf0c6e4a529d8c0e3061a216c81f87b7000601aa9d7c4df09d633b29d0d3a11eda13dc7b753a189da4e829d6c4d709c613847bb53ab849a40ba9d4c26b070d4e9e27084e309ba3e329d2c69926a1418e1899062902f1ecc40b4cfb99f6134c67a53a3a74633e200cc02100321d443a7815ea74733cc26a8d00a74313bc7c1539f8c5e46ba9cec73307054e6e9cd84f309ea3e0a9cdcf7f09ee3e0246cc62f0bd1233e9b588d9119e196a9ccc66d0d1d4e5e3a185f6a72b1d447d2539383fa40ea46cc6030bfa4dc446c53918f3e1dd29c7c62f24a94e360189050a70b1c8c16348cf80ce01849c288cf19c213d47a0516983a645a2931c5bb0c5e498a9c5c7530ef54e2628e86d4919f233c27a84f3270a019c7c148cfa70a16249b5806700c24e2430185fd0cb2233c46c8881196218bc0c69254a7134e14030806719f14e1e0528550a6af09249ab538589ba136c26c80611a014e0e1fb9008a703115c2875041840641029bfc5b50ba94df61358688a2d302448b48132a3cf) (q (ReplayFast.packedGroup 6 0x17ea204c75f20425852012c66f05b61b5c0128409037218b4a1f83eb06621e24110917e881310ec204535f94ce162452d443b85b602941418304804b19bc16d86d70e9a5ae401281b90c5a50fc1f5939122f24d7c8b1402588121d3416d866f0db61b5c2ba96b9004a18cca4392f70a365a047ea960726be3eda204c2db0cde1b6c36b857528ee1492203c407081100961f683e7036206e420380d5004a1494af6843b25ed5ae604c835506054b7e0bb83bf25bd5ade48a860112212a2635a86bf15115ad60dc8624ad6728bc1358a8aad630a741d756af951e1b0452e56ad8d6e2e22b55d68d07195a9623e96a4ad530aa406a56a7946609ac54756a588f62bf257ac47d15e95a8e20e86fb0f192bd623d8af4abff1074aff83e6ad4318c42f14847908e1442b44c2372d11539ea739254ad3f1d24a03c677280d5a761df956782ee559ab18c6792c615a6e03f82c4a3f718c48fd5699891a179ab4bc3812d2b067c8085693877655ae3cf956aad2316ec318968f84d659821acc63706b159861c3838102461cdcb3085e6ad1b09dc142802c89830a9433b84c10d595a2e286860aad130f3490c56878372553ab42c4c50a015a0e31d8976ad031e7c7d2567f8bfe3e649bf86810ec5577e13595deacfb01fc283567b8f2e1bcc990872722f61c92b3cc51110821f0ab3bc7610e5e1a12b3ac6370dbe1e4ab39c0eb0e220c4440a56718f2e3e92b37d29916c959b623e847b15f559ae05093eeacd3067c0f856678e6218329a0c4c5268159962c68660acc7118c99b85c5225219dc23543cb87961daab30c46d0d0d4e769ce877eacbf051405081f4879f1e541e78768a9db1664a7650f580ce43d2b2ec26b0701596e2fe847b26fd59660dc8f669fd30f2c7f456578bea17dc2bb8650acab01340af565381a216a2b28c2a5076e50cab27c5c5097e11aab26c63b2011592e2e28748ac9314348fc5647a06a20dab22c58d0b122c1ab21c05103e959062c68718ac7f4bd4346563d86721c5aa7bc63729ed58ee3708716ac7355947c956378b861d22b1ac12303e158ce2628508ac630a7c356562f877e403ab16c3bd249958ae26286a8ac530f340ce50fd8bfa43f2b13c637264158960f881f501de02aab11c4052865588600e802b0951587e3b087310ba958762da92c8ac370a2434956198c8a48a2a3fc633014251fab0bc603161558563aa8a8ca8a7514c52e85fd14e5514ea29860314a5584e3018acaac2325642fe896e90e7233c439560fac0e0f9ab06c0fd2019582e3018924ac1316342c88a509ed31b1435d8a8a9ecf58041f4821303e13d96b0383e89ccf3d947b386591ccd3d9632a86531cc539967328f650cae3da2b03c37b06fa00b2b02c4291ced580e2c88f94ac0307c40fa80ef048957fe195878cabfb0f9c3678748abf71d349f055f98d8a1d8aafbcf491e6a14b46bc558f8292563aafac2a50cda1aaaabfd57f070157ce31891aea8fb048ca3e55f18dc257be35c8714abdb1d347d255eb855e1abaaf4c19f0c21579e39b8380abcb0ce4ab655e3833e57861ba841b07d1577e7c982cb2bbb0dd420d83e6abb7174c3b155d987821daaaebc6df0e31575604694b0aba70ce4ab455d18b1a573e0468532ab9b0ce438c55cb8cda1a42ad7d5af005957262c69294ab8f0bb41c355c58c764dbaae1c63b0efd570613583872b7f048c92a55bd84d650d493a55bb893e1a32adcc2b30d5d56de2d992f8aaef55dc08883ecab6b18bc05084a10aa156ce39c92f8ab6318bc24f91aeab5f0deca0455ad89e213ac26f8f6aab571d141f355a986ea4c72ad3c6290b7a178493a845b2b4b015425546738ce609e434755a38b7a18a42f055a18ce609f4347559f811a47f2acec3bf2b05566e14f867904c1559e1529566ab330dd420b83e6aa83550421555978c5216f402b80530bcd56561999558ab2711e4341500d8c664032ac8c8551079563e11b81f6ab1b1434a4f44b189620e02ac5c47d0ba956262fe847b0ba9561e02b84acab0b1d543b05583854a50caac0c5ff04d63e62abfc36507cd55f62cf9386aaf70d4c97b557988fa1762abbc3752a2155d639e86a8aae71d143545215844a4852ab8c35f0e5955b6218956d05e948d6349868f094648d2ab7c3f1200d49863a99260aadb074c1c3556b86ba1122aaec79f2ab955a61158430a14f429c396556786ea0ebaab2c2630d1d558e30e8748aac3033c11e555f81160bd2aaec35d226d556e1359478a98f531c1c25559844a10c2878c35f21e1555e2cf8724aaab0a9487255538eaa4962a20c62d2881554631681b90eea1cfc310554f86ea10141f4554d8246481aaa5c08d05e555260468534aa8f013c0545545854a1ac2a9bd5370709550e1a98300aa830ccc180531f8d6a4c7aa9fc2a50d59546e1a9951aaa7b08ac1f683e7033e0fc48fe842f01160ccc181553b88fa54e60969454aa6f1ce42ec553586020c0c396828101e602a2a99c12d25a154c61318380aa5f0b24a96d1d5060d54ae2b485750e5554a62e581bf0c41549e0458306a8ab51542ec55258b1214c2a91c22b0b121982a90c73f0be5547e3a383e8aa3b14040258508aa370a0c180547788b651da8bec1c322f954661ba951788320f9aa8ac7530eae2dfaa89d49d038554461f6950f87ce08640e1550d86621caaa85c08b23f9) (ReplayFast.packedGroup 6 0xd74be0c3bb054a0b02bdfc2a52f7b19d435557bb9f361782bdcc2cb22bd54aea9586ef0da941fe2d1907eaf6f08ccbdac40f088d5ece291861eaf63171c2fb57af877a08dc22357ad876a4012bd5c3b523495ea6075855920515e9e3cf844caf4b015cb8757a38a7a21f2bd0c6452db95e7e0318f65022e00b2653c0e301d6329abcec69d0d323d02a14c30d28515e6e8f297998ad617cabcbc20f01fa415a8c0c1eb0ee9433e0ef820f038200848f942cda302433c166579588aa010c3d650438426410a862c05921893efe7df879b0b5d2076075833f0b2e213440e57938066041c0e680e103521fc4036579184164f72bc7c56326a55e362ab9352af1703e4030822121ed5e262ae845709695e1e08381fb03514686276852d2341097e171825f0da95e1608b93e6af0708440c3823e8fb300cc3ec5781887a1dd2bbfc45309a6174c23f577d81e615a429e80a9003e1492bbdc66f0dad5de6ab7872aaeef1bb439357758b1a197abb9c6ed0dad502e314940aaee3038c036576f81b247a21f9c3f308555db613182c4aed719d490856598c5a5962856c565049242b2bb4c50d0da95d9e135944eaecb0d9c1ed576389321a32bb0c06500c65d7e3a283ae8f4f1e9c036575d8f2e1e32badc2cb06015d663769248aeaf1e7c1ab8726ad77484416d95aa8f5f09243d7940e91df0c4447756a38f2e5a8ab5ac0a52d7550fe31696b49f8b08847e2403b81ba00ea8f0c0db23c14fde316943e88cf119c9fb47d5840a1f528edc1ff23b55d56832829aa15b1a74856934eaea713a401b806cab8f001414b5041810a41021aad5c708610d161aa834501a95d461419398ae9f011c040574d8d1a19cc97a574b81fa4222affc78d065657fc1f5811d038510be19c842ea44b1be491245158a2a187aba4c3252559104e20a841301a95d1e03f96e382ee0662a4ac0992929228e028805503dd032606481af850e0edcb7140c991460324052828329c903260648873114649e43198673035e4c1434686712e7a4e5c0bd802ca7474e849d1573d91da46c42a441af914649e4339848f035e19b4b9e574582f64e5ab9ec743005a5a060bd85f72e0217d20d7c1af114649e4247874d2e314e060bd83aea117422c1d64ee78abe18249c041af835e1a3cb4080c91dce5bfc451867324f25cf4247802d0c66171cba2810f02f25802ba2c8ed0bed06be33988a324f2123c016811f022e06bcb2b416f82de0ebaba1c177247e5d063a383acae670d2c37b8728adab032c7ee40c9914619bcadd80c8a4f3128cb0d40c991465a04b9e86730cde1a3434784a32dfe49e429c85172e7e5b541df80c8adab5c3cb6a80d529c60d7cb99573f86961bc4394573d8c661d349c85681914619bc346848f09461d34b4086332e7a21cc33786730e9a581c01681b52d863d9ab9ec8a30cde1a34251848f0ce65ceeb9d8065077e5c7ab9dd607005a04e40da85c72209228eb0a88a2ae7303b405557278ce2124434656b98c5a5ae2b29c4a52c35233e1d882ab0d1e22b63a283ac9147594cb93866f0d1a1a3c24884a504c609e4b6388a3119e41e44565653ae4e594a3f8c7f10f715cde0bb85f6ae6b088421256b9ad7218948e9821b01a95c9e33795a90e9a19bc346868f05125c9ab99c07b02015cc607c82c6ae4f5c9c254572fa41a084c10c81f2ae5b083c0e4572b83ee07cc0889288ae5301540af572786ea592ab92c21303dd5c8e01681b51ec95c862e2846aae3f0dd4807571d8596067c1ee571b8dd61b5a79cc2e722bd3b9e33786eb0dae3a1e7d186aa9abb3b9c6ae8e869de33bc478482e91aed3cd66ba86571a813a7e7908f350ef23ce20a3c147046a07da748c22107d135ae0da813f03e9354e6a98eed1ad60bac74f4d539aa60b9c1768d609aa7354c1748e90ae33032cb1b543f836e50fab89c31f064a1b5ab29d713242d3c1e06196529d473c1c6b782ed1d455c5e02b868ca2bb00f48ae571586de0e3ab89c66f24e65bfab88c21903915c3e22d802caddb17fcb7648278dce20a4413570d8cde1b5c36d86ef29861492b85c357060d5c262ff8938ae0f103cb2b570588ce1492b81c1df03c60672b80c57709995bfe33792490db60944b7056fd86da1d22b7dc5190a915be62e38120adef3ca47ab87791eb506ce0d98620a52300d494856f5955e41e453956f381961d22b78c03300d95bbeb709248addb180c54d56eb875e046c3a456e9818a030c21256e79e123aa41738ef0adcb136c27a8ce0adc71a3c3a2838cadc31b6c37882e2adb704fc01643738bfe28121b8c37106e600b2065c3772db5032603280cb01915b7e50685fd14355b762e196b8adb70de401656d98ada16a2b5ec5ff129d4ec602e93b09e4f5af4b004e4f9e4e196472756d7836e1892b6ac1af027208bc0f756d38b8e0de43a456c78c623e6c01681410bc5585eb6385ff2c2d5b460bb923f0bf2171426647d1a83a1f4432856cf82e60652b66c781204618ec5b956cb814a4b6ab64c1770761584eb098ad50bfa2b6ab09c5ff2c255b1e59485fd16cd1f3e02f87cead8b0fdc1ec56c3822604543a456c1818e034412254e3846a538ab5fc21308495af610a81f0ad7718cc2a756b98c5a187ab0ac66f28d1388e78983d71c45420e12690828193018c0648425076151de04c81f2a87f172c310443b82fa)))) (q (q (ReplayFast.packedGroup 6 0x2ab4632874f2d7a1d343a78601310d31965fe874b0e9e3f5c26f84f109ee13acb088c652c526192632c74d0e9e31945d38c7130e7012c89658658246619403a9873310a6234c45988f877e065ac46c1911891622e0c48c48b10b1d343a7912cb0e71cfc2fb818918956196c3a876f032a2e845d1856b1f66035437b834b0e4d58a63a6874f00f62e845d385a3094d3f5e091874b0e9e1d445848a5d025a270c4ac96290ee61dbc11a835f1fae07dab14d8750ede1cfcb1498250be615ac2bc8724b04b03443b7856d1f8d58a6c3a87410ede58a4c12986386961c9c198832f21c958a639f923e97fb61d4091874d0e961d4439f9865310a61cc2e9988b164a297458d9415025a270cb14988d0c6e195432985f30bea132c2d78bfd030e313ab14c7730e9a1d2c3a780c50186031c03d823530c658a40fb96130132026cb6f84a7067230dac46d8750ee61d343a7873f311a17cc2fa8c690992132c0ba84ad01aa01d40288057054607dc0c382c4b11b61d439e988d304a132c2bd86a8b04b538c06a821b3049623639e874105461ab435585f106620ecac45d8850bfa61ce3a6874b0e9e61cac42c74d0e9e17fcc4286c30d8a2d62c44c6df271561963a69865311218044ab86bf12a562263a6874f310a621e3618968b10b1d343a78b030d7e2c1ac39cb5b16ca1b0458458658e9a1d2c4bf89890d822562556d881310652445569864b0d31d343a5874f30fd2ab6556876f06965f463788726a1630eec1d54aadb1065244556986530f661a4c3a873f01a25f443a098730be242c2c39d87b30d21cfcc37c17d0be9440639f9100b0d361d4c3480d4955b61d4c41949102461d0439f986f09860a74556817b0bea048410d80d530f66192a48c5ff2921607635c897ca9231d343a7896b0d6a25a285dc93104d625fa556d86f098612fcc41987502461dcc3a6873d0e821dbc3a787510e7e00b403c988501aa05f42fa821b042a191c74882210c9e07c41d6908b264e61cc1dd82b10e5a44dc39384f91f6a1b6cb7082cb05ca2ab4a4885d3174230dc62c8bf9181a0c3c0718429217552463a5874f12dd2ab63a5873d0e9e1d4435a981d0bfe2ab4537949116c56216c3d98650bfe61f2c39c74d0e961d3c3a8932730e61afc35a8982b0df1cfc2f985f7043e61d439e986f00fa03542bd85730da961fe5ad8b650d662d82c32c74d0e9661944c486b312fd61be39f85f30bee087cc41987502461d343a5874f0ea261dc28480d52fa203f4c37932730fe61cec39890ab0ff1ad4c3f8982b1071cf4be7588182465d1ab14c2372c511bee37d8726ae8f0efcba3587f8e9a1d2c3a786b90d7e5fa2c3ec74d0e9e61f435c86bf16ad61f63a6874f16b21ad45af41958e7e05d42fa8215032961ee3b798798b4a55c2c3bc73f098617cc2b68508b0eb1cfc03180670bed61ce3a5874f0ea261cc3598b65025a2a3ac39c74b0e9e1d445b0812d151561c64f286b313d161be3b981f701da0352c36c34b05420b1ac35d7490e4961a63b7873f018e130c2ce8fc70be5619e2d2872cb0cb1d2c4c258638ee6538c06a986181e207dac2fc6f72e9503b607980ed0a115dfe020977eb0bb19d436b50d7841e435ac2dc3e5289657f2c2cc6750dfa1b5ac2bc2db2bb9615633a82a5307946de3a791b6b0a71e642089202b0a3058c30f584f84d64c32c26c6750e91612e36f8714b0930db41c958478dfa1aa28aac01d22a9611602680aeb0871bf494b584181ea08fab6ad6d500595d262bd9748a8871474a21583f8c9e1e3a748c21b1d2160f637e86aab077170cb82583981ca0384724583788520c3c82e50bba17642d2c1ac5bb2e6d5eee3a786290ee9211631897ba89031154288884509015ce60229738b067013c93d519b8b7649542f080552335608e2dd923eb02b01542f05563aac60fb2b8dc6752e3534f6c1198151a7960c629e804d24f560be08881150c4160b631885e6b0570edc8d258298dd64772c13c32b2e9560963b981f0b047074c69e5821a906262ac0fc319053541968329420b03b252c4a486b50d1a251a859c69b063242cac0dd6310cee00b2a22c56528894de601b84550a5a4de4c0cc0d900d9599e31d96670ef5605e3cc84130f1d5fde15997f69a7b35040e68d3cb02b074470658138062023ac07c66f301d604608681a8b01f5c4c87c580da46e0b8ac05c21907c646fac04c5732679601e30381c2b00b48dc7f550bba1760cf26d8c1ff1b61600e18c885aa337043c8cd580188ae157425b57ff818603442d557fd811a2472bf8c01b2fe15fee10d81c0aff3206c83057f787520e8422357f58d165f32407c24b05ce203abf9cd0f1a12203468657f1805212aa81ecd131a063414685903d1a191f2641987c8afdf03d4733c211048939967338e649fbf011c7ef57ed808e057abf5c0f504895fa65ab85ff16fd215e34c93511016215c36357e7a3ee12dcbf2c00f2fc70054817494d929a08ac4865591ab221b92bf0d349057d5f7e28e91eeafbb101ca2687cb08915f6e0bb819aafb3038c9b9806ca20f015c8838290afaf19dc065900eafab19b4be757d38aaa165abe8c5f30bee087c06a85a500fa1422be7c4c52a7d5f3602b8290af970dc4016813b071d58ce03f96328cef19dc26486ac82ab055480257c98ae61492be3c7470be95f162ff8914af87) (q (ReplayFast.packedGroup 6 0x167c89b82b10566142c24b8c9899472b6c4db812d14993286be2891c993f528c4b84c9d8bde1d2264bc30b08c21a9c4768c971f6a167c89b82b105660194285849702fa326606583ac91ef245447b812d121d325e2e1986e836718b40d94c938f2e60fa3f1c6330a910c2e353832f0af201943858ca30e3e1c7436d87430e8a119412d83e7099a05f41d6908b056a0c04659830b192632bc64b8e8d1b963acc74d85f504361f8c70c4c97899e07e401a806d19561edc8409053192e483c0b68ddc992f391c10a8fc29927333c64e8c9919850c2e26784650e8a1d0c0fc808919260c2c64b8c9919923344665855501d60c3c2fa8cd3207e085410d8659021a328264cc24b1932327c82787e520e6483c66b831519370f5c1684c9984363f0a64bcc9b19310c2e04481f9018600d464b80e50aaa01b486287c1109a165c293852b194e0c2c1878d5f20aa3bca653cca720aa3ba418a8f10994f356c18a8d66992f325c0718d691e2a60e48128051219e633a64bc03500da329c83b8c97062a3c4a653c7bf10361edc82981f9194e3bac77a8ddf042a086c830904f1c11325e01a806d0f6e42040fc824b195241dc168821b1c45324e2678c93256a32e464b8dcd1d1e3ad474e85f504361f8c70d4c978112155464b4cb999723a141878e8899730c2c18a8e96992f01640fc80c3017e43144248fcb005e000c01885270156059c6934c93811207e40618cbb1972325c6628cc10616016c2aa80eb109220542939055192532ce236850a9953016403690770f6e3c7478983152571329e0448eeb1e023bd4071855f061e4312652c0e522825f4a64fcca5194e41da64dcc9b1952327a657c0e301ca3c62654c0eb20ed328e0fc86a70af21c2cc1f916b0db61d0c3a28465099a133c3b2817d075a422c15883bf07760ad43968fb30bea18dc10a821b07de328c6548cb31c6e330c01b8cae9967010c65f8ccf19b633546594cbf995638f46da8e611c221f8c7234cab81c201b43db908120a642ac6f2920f1bb932a675b8cef197e39b2651cca3195232ac65f8e3b31b2391265fc03501c201b43db908120a642ac6f1920f1bb532ae74c8e8b1d6237243f18e16995300dc6548cab195e38d47038db501c6449a657c0e100da1edc3df9053103642ac6e290611b8d32ae7428e331b8638540739126995300dc6548cab01c201b43db87bf20a6206c8558dd720c23762655d8f11c8532a61258ca91b6a5e54c6c8e0a9953038483b8073199a1edc340905302da37a2651ccab194632a4c788cdd19aa32da654ccd919aa32ba651ccbb1952328c65f842907ae24d2c78c68119995e56044805b021a413c7e5979499ab039c83b4ccd92fe24ec4a39383130132ae66a8cb9199a32ac6658cc90d0210a44a358ef982a05d45e258ed88a634eac75c1fd02d963a66478c770d3a3092c73c057095d4b1e06c92c682c301340b0582580a21d343a79824b1cb210c28858e380aa0582c12c45b30495f4e29497d298f30c6c0374c2798e605d45e74c2398461a6434d8c789847309c34b8c22b1c305d45c95095a12a165ac6fc0513109508e0de9422af7b1bacbde58dd802612d2c6dc21b0c260712a51d4a31265151e07985472db136de1a9826327e936d66db8db531b3038c83b58d7823a0702ba7c0f92e9d63562e984d3129d634e3408b02b1a35c4cbe858cf824200b2c66c4e71efd632e93984a6b19308ac80558c7854a0b1ac62c63303e5630e13183b90729630631b9822b17f023409681dab17b0a94b6458bb876e4012c5cc6372625555e24c91ae992b1e5caab4c93b172324c1738c94b1730ba41758cbab16f0b9c68758b59a121a0468a502f84920c6481758478cea611ac59c2a506a60b0416183bf26920c1a9dec13d02e20662927c62f093e4ef492757fb805217248f797fb0c3d62c6c5782d72c1d62be01681bf1ec962b6337802905b60df4908916b07da15d40df8524b1570b6c9fa830501e202a2c54c6c10b1562765d5989d1905629e19886d6a29f15d48a758a58b1a258a430d0a310c1625ec4b8a72b10f13742749886b14718dc90e58a18af24422c4fc76f0e59621ec438c76b13b137463b589b88720eaa544ca8915021ae4541589788fa29a2c46c4c30bed30f607280e31879435686a86aab0cb04140b5484f906a213aac8d591097505d6c46817530ca174c2ff874d0e961d3c4bf98972c21439e03890e72f11626629e80f30ad216aac4bd88326022612c46d86502ea1d2c3a7988d12dd62562c692eab1270b6c46658918c6e17cac46c603129e620cc46588f8c8e61ba237c66708de1a0ac46d3f112d5622e9e1892cb10f31ac02b9884b0cb0efcc32587589da31aac32c17518a9618e41a882ab04b150425740ed8a0e142407697998a8a20e2ba9c4f918d547ae06f97890a5647aab71c74d0e961d44542812d13c158a610493dca4af03ec183510181ca5d4a877c12d1385429e39f85f49faf19348d64c71a20261d439f979b01a931963a8874b0e9e514c3a696df04d62ff6a358b5a955b0efcb714195a8d62c0a0bac123155a2ff4632819502ea01ec07e925682eb2ff40ca8fd7024631c40ba9101311d3f5ec3a873f304a5e62638d8750e821dbcc3180d4832b048c3b7872d06be06543b78725214e61d439f8fc721de03520cac175032a440415e819698cb) (ReplayFast.packedGroup 6 0x3f2c00290310f7a3a3434a981e99371c842d745ab8b56100468581f91936345c34d84e32fce3ad618c8d131d6a40e40394c9b9936346404485ab1a3a3bae2008d0b1dd6347c27b80730f6e1eec82992b71d6a344a64dc4011a1616ac0fc8c9b099e13e468a80371dd2348c77a83130da2343277ac4011a1601740fc9051010a341410b88ee9dd30c6c63c4c9b8802342c47686951936345401b84ef00da1edc82590631a1a19d436886aa993714e478345ab81a2030c05a8ee91a463bac68f85630abe345c68c8c9b099e13bc4768d150a721bac2d54c9b9dd2348c05a8c9b1de71edc0394eeb8802342c0fc821f0442340c85e8d129dd302d405e84011a1607e42b38d1f043e23ba14dc0bd0802342c34d829a9937414c84080b50802342c0fc8eb51a26326c68f821f217a340a64dc0b5017a100468581f90abe346447782171a0a1b44686824d19353ade07380e31d37341c1388c909d170c44745440199de1002746c06b00e2039427784e31a3634547d98d16880334242008e9a9b9308441078e8c8803205c648803501c601ac3db90531d6a34441d08d211a06449c2008dc91a093ad610e82191d1b3a346814eb39b8e344a758c85110753a7640b8c909d373a6468744019d321002746d04f1a09100674d8d231922038468981f901a2033c687830f0852100482f8777104a206c1fe905906820f54172870b1f461c2468686a707ae345cbf98d051d1a086c68f4e9b992203846898e991a1e1c3c830881919de1eec85a8d089d330ac4688440181c210a481684009d1b03840fc84e30ac61f3c18782ab1a1d3a2e38783408dd3019c06a928506120cb41918d0d1a16343c1268e8b052e202c414916c8c7f0c6c2a985770ad615c43748d1f1a36346427a80e50c7e01ba14cc4e30d360a626f2c0fb2211377622a85109bb70acc6ed8d0e9b9b0acc2234271902e09c242bc32f3141205e15a8d1084e3347442b8d0b1a4203d40308e991a2a13ac1388d1b0ade205c68b84531b9a3434985832b1a26479468f8563216537366858d21102e345c34d8e991a2a13ac8329062902f09c468d84fd1bc909c674c88571a16348407a80611bba345c2bc8e8d1a1a09c406a91090426083c81e427190ae342c69083251a1e03ac3898d5f049a0c4c68a8d09316a010c1738dcd102e09c26f2cd0b10ae3a34686824d1a423a6407a8de52546020468498b5003e00bc9a1869520c6200c3d98d1104e20af4c5b485790ae3a666f28d1d0096348407a80811f5a13ec68d8ddd1a2d215e6908d0b1a46345474c8d1d09d6357c42b4e999a421c3c6f148579a1262d442b4e97a2ca05b2747c4cf09de133422c8d149d1b15e407a806126160cac68980d522120c641078d031a0a413c3f59031276a38f2745c69b0d32345c89c8d2290ab348c388855b01d61a541848cd71a06016c1048e351a160c9c68692c110aa1b9271ac20900b63a24836903f20fa38d2744c00b001a43426b3c71101d60c2419683291a1634346b38d0920c63f646e64e858e225262736cd030752344a69ec0ff1a36155c2ac8d3d1a2d391e01a935900d5391632c8d1c9c8350447208e438d323482720d3511c7b357c6844e3b802600548684e37907620f47e5903102ce38d600882969c67137470382989c4701848764e1b89c2347270cc3d50396070270ac087062a41b2705d1292445382668883a11a05381e34d8d209bd303940364de5832234426eec0f500c237a422b8d191c0e37742ba8e090d36342c19780d5042a3792704cdd90aae12ea6f4cde91c0f348c3648de29bd337642ab84b51bbb03d4030883d206237742bd8de58ca6347a6f1cd0f1bbf0af46884ddd8ca6347c10a80d506120cac1978d0d1a16093434d82969bb71b246904dd989b234726e6c2e7067d372e1d08d109b93083c6834dc7873a34426e2c0872755359e6b48d669b6b1a742b2906720fa12dc00a934e9ad303ac18d84dd2889349e03080f922f131e634c8d2718f1359e6488d5f857634426adcd031a7b17c468f4d2b873e3442693c001001a40da037c0890aaa01ba477d03b1a051b2669388ef0d2e136c18885570d9212dc41e885523951b26388831101d61a5c26d855700be003c25d883d20ce214c42a906d0d921ba41fd863f2011349e34b84db0aae206483384ba99bb3374677c2ad1a21337669086972522342266dcd1d09be348266cd34f1a2d335e2f88d1f19ab194c68e4cd383123442668c69d08a6159425e4ccf813207da666c79701aa48948d6856d0e55332e1af872d01f20b22664c79708361bb43c64cc5998a33cc26e8f72998b134426b8cfc99875844660c6032d790c2e18586a70af223b426684650db50c2e03284bf06161d0c2e185c70db63ed4660829d0059240648085ff121533062cf849700f2142a65fc38d200a014c0ad430b86160884c374cb98efa1d4cb664caf8bfe2b6264bcd3d25a90c2e1858c970ede1c740be86a70af21b344768461195e0e643a48fdd197260ea65dc4291c8132e6032829d056a00b424b850a9967524c5744caf8d4e23b42308caf00ca01e464c4caf8d4e23b42308065075a326428597c7092e191c7da4bdb946a17fc50e4baf97b60bac5d74cab81c208b2654cca905d60b9c6954ca99a4e0ba46e24ca7973610a45cf4c978d4e0c2c476846100ca325c10f86471f6a))) (q (ReplayFast.packedGroup 6 0x142a985770ae215ac68f8d191a36082c0448e8d207d001608c8d03062600a40c48005099a1a5408d8d1b02d632441388f011a0e07f41518e971a1505ae1f78d0f1d6e34740b58fcb0f7a454c69043ef8236346c0148005099a00840c480ff1a4e1f2cc2e411b80520014266869506263a344078d1f1a3a100464883ef02d613cc68787eb1f96046c81887bd1a16571c03643ef9a3a05ac7e584f30f7a0fba407ce8d0052001426686950b8e0464681831302062eb41058559207e02147448d051a16047478a4005899e05ac7e587bd101e32440028d0b0236343c1f7ceb700e5046e0c48bad07de0c844328eeb0236346a002c80f192205ac7e587bd0fd640c426783131006001468780b507dd203e13884fd1a0e391468d4005899e0c4c002806c90075dc4002c005052905ae08c8d03020605aa1f7c1191a06040c1f7832506420c8c18f8d231a16344c6868d210d32470c3f4c7e920c50fbe08c8d030626040c010818901aa219471180d701f6346c6488d0703fa059c81f8fcb00021ef474d806c835b3a64685411b8aaa348c7888d1882330c4c0818bad022e046408d8d05010a34ac82883ef1a460c94198832b065e343c6898d0d1a163adc1eb805d1006345c2f88d1f265234640d6855f2091200e69583ef1a460cbc685832b1a1a093418988031c0e0a5a401cd2b07de348c1978d0b022e34141988d13065634341eb824d062640e21f7cd2b101e343c18f83211a1a342c6da880307de1a5483143ef9b6a200c695880f1a1e0c84685831f1a1a093466c8d2b101e343c1908d0b022e34141918d13063e34341eb811907de1b7c7f287931a3e34843bc8699158136d608b8d051a56203c68783231a260c7c68683d70642342c12683132059203e70d8d171b6a342c4078c9100b2045c6828d2b1d6e41440698085062600a41518f1d099a41b426787bb00e5386e6da8d0b101e324402c81171a0a34ac1968d13064e343475b9051018a02141898103031215943e990471036072c70d84270852341c8cc8d109c373adc7458d20901f045c6828d2b1b6a342c1968d13064e34341eb8d1304e2341c2148eb7101e0abc6844db59d6e414408b8d05010a36d468f85671c3632447218eb726ae38f270dd0511c363484774c4f71a39386e7748d209b6b3c7402e8eb720a234ac08b8d05010a0c4c3e9881b206240dc6898db5192209c468390610e1e34826dad05100ba045c6828085062641b42f88d171c3636d281bc3291a1a09349a79036a0a334ac06281171a0a0c4c01080b1040e07ec1028d1f1a0e344c8bc8271065a348c6488d0b0be2345c70d9444a07b3764a228c909d63419cbc44d2b9d6234ac6895039900640b683982d09d633ac47ec81171a0a372c6858119023640b402e8bad0e921b3c8418d0ca05b2eb48168d1f0abe4092816cbad0be240b281bc5f11a2d40b668b855d204b4ca468c4fd98042062406b8e8d01aa15bc68d4eb1822e34146e58d0b004206246918fd901ae3a3406a8d1b0ad615b42b48d171a3e346430492bd1d6219027eccd23022e34141028dcb1a16017404283131fb23c7405f906d10a2419c8128d170d3a5f8c25e5025822e34140148021031217c468f8d1d0c82194c30386091a3634648d894ed1f693f6608d8119175a613278ec119022e159c2b28d1f1fca345a78cc6971a413c5635287489e27136c25d431386263a64687830f1d653c4636696d29e0f0f8c6824f01804203e487d4ef582ce3f34bc443139a160c4c686831b1a462eb436796d2905308341cf8d128c7f1a6418d8297101620a431f4eeb8ab6159468d88651a2d3ad62ad831d20d9390668582491a2e4d3c405883f0aca1a7466d84ba9a4f0c948444cd381c201b2232c317059d10066908e410802007c07c808108ca334c68144658802116468a8d1d09d603e400f808108ca09c46838165032e0aec15e83cd316a1a446878acf0852344c6938d2304e2341c0fe82b50576342c6849411274910062bb82711a0e01840c497011a3a100468586591a3603e4b544401880239066ef8d1a9b935044c0f440184e2341c2bb85f11a0607f4b80869500c2062407c84011a4603540b6832b0fd634342c1d03120c510061388d071a0607f4720418983f2100468581891a363a346e48eb51a3e087c110821b1a06344c6829283063202142c1903e9d6b062468d8eb5192209c432b8d069d6b37240c48d1b1d3713d46904dc99a3a062468d8dc90ab2347c10a86591a0d37260c48d1b1b923a3607280e91d3537260c48d1b1b9232446efc2711c8a341a6e4cdc908023ad46854dc99a3a348477580011de9204e04380891a1a1b4468c45ab89a245ca14dc6571a3d06260c48d0f0b56377c64841899a4216ac64882711a0e100468581f9061a039c0c484cf09fa13fc68b8d150d36114cbf391510535062606880c30b5e16ac6488d210e16357c40981891f5a62d434989528313100468585ab192234846af8d0904920ccc16082711a0e039c186805d03f206246818dc91032418468982190442341468f808520da504414d855f052e345c68c869511d937262008d0b061a42fa409cd210b5632444098dc9273234747d984df1a2d37260258d1d09be345c22c942c9027348468a84eb1a3916ae69084011a1616ac0708d070422083c1098d031a0a344c6e488130fd6) (q (ReplayFast.packedGroup 6 0x159466c458380de000c685830d04e2324475b8d210d36138c8358d190da23434831904b1de512f630981c2853300d403687b72102483a001c003064e34341978d2300de3adc690870f19de41dc684400380ca06240018d1b20ae346425e82991a2d12f60018d1b00ca062487d42998006346c0328189053243dc68f42998006346c0328d2100de09c4648818901aa15bc6918697062241ac126c24d1a21000e032806f066609c464881891a4213d406a87e91a2e1b24691857b0aea347c68c87ed1c123bd4bc48003107e1f04059424d9052082c681406f80de343a059c4dd1bd101be69081ad00de062434c869b1a46345c19290f480df09c4648806f00c6019403380b31a16345c2718d11056e3424124803500da1edc41a904b052e02f425d406f8532348c1388c9103120934685806f0f96035468684bd20c6412c3db807304e23ba4648424d854a06b414c8d2304e232440c4831b00de1f2c06a8d0d097a418c82587b7049a345c2b287a4849b09c46488e8f04e201cc648406f863609c4648818901a6154c2c187a51a2e21942bb85711a36347c68c870d09ea01bc31f8207041a09346828d131a1a0f8c95482491a111e9627187a48b0709c464897550b050a661388c9103120c4c1928d1b01aa3a342a985790aea345c68c90cd107a40c48f480351a120aac685827105323242151c31120d909c66f18d5f100e348c0308ddf1a3603e40c488050ad6035468482a31a421c3c1848eb704e2341c34c8249052e3f6c83e82e71032343483083291a25201e0308ddf1a3603e40c488050ad6035475b833304e2341c19583311a2610a46af97f287fb0ff40e048059bbe346c07c82711a0e01840c48d17100a201c691856f01aa0cbc19583311a163434689906320fa2064a0f8e3c900f357c68488171c81201607c8d2100c2062434d86971a16348c19790888fd3343c3898eb70fd2093c12b8d0920ee34323f4c5711a3215dc68f85791a463adc00287ed1d3a13d43f447ed8416083473647e980b2022418885531d0a431494d802f08b203321fec3d507f91f3e01a80d700d9190618687bb20fa200a25bcd03041223ba059cd031d6e343c7468d1b031201a425e88651a2e138c05a80b10166190468f90f900ca342c34d8e3b1c6e12da320cd031d6e343c7468d1b031201a425e88651a2e138c05a86410b0612ec032869b1a151906271883b107e3f2c3e093d7000601c225ecc911d6e343c1928321063e348c6858d0d0d32418c405883f097a345c27192ba897b3adc68783211a160c946918699063e3434831880710a2208c1918d130f9e00140c485f11a3e1de48638641100a0f5430384bc8f9f340c75b8d0f0642342c1918d13064a348c34c80b11b91160e0c480d71d1a346c75b8d0f1a4e348c43280d51a2e15a420084571a3112f60e48d048803138c69d43ef84024ae2189c0ff1a4d04666e38d0a801f60ec2fb4005975a001468b83ef1a0a047408f800f0aca15748128d22801f0fbc68281191a060c4c08180210312003c68f8583097a348c409857b01aa100468d92932216341c9f18d0e8803160c0078d1f08021f3c68580051a2e046468183130fd2341c0fe880e8fd3001468b87cf1a16376401084bd1a46003c68f97491a1e09c46488e07285112f62c1800f1a3e00841f78d050fd2343c8858d1b000a345c3e78d0b0d3a100408c8d03062612f40fe8d0704e240f23f4c0051a2e1f3c685869d001e347c2c184010232340c1898021097a07f4683827123ca32446b48d1a8b071f3c68580051a2e046468183130fd2160c3f68d230d3a38d468983230652343c6868d6720c6346c405883f257a334468c8fab1a29160e3e78d0b000a345c08c8d03020602c475b8d0f064a0c7c0b38d231a1a1fac34e85828fdb0464681831302060cc41958d131a1a082487447e9801e347c1f78d050232340c18981030c36346404487e90fda348c1988d13041240fa3f6c3ef1a0a003c68f861b1a32181c3e78d0b000a345c34e90d88fd3003c68f81191a06040c05881670fca210c1f78d05000a345c303861b1fc634623e7c7cf0642343c75b81191a060cb46898209064e34340438313020640fa3e7c00f1a3e04646818313020610043e78d23102640fc1048eb28f9f1f3c3f48c91000a337468b47e9800a376c68b47cf801e347c20081191a0600840c48d1b23ca15b468380d503fa03e4648800f1a3e0fbc68280051a2e04646818313020640fc3e7808909ae346468a861b1f551006010818901ae3a3406a856d1a35003e3f48d0b001e0cb408c8d0304160fbc682811f023a0c4c0818bad080240fc04380891a1a346436987488803001468b8fd91a463c64200400f801e04641f78d05023a0eb2007c0051a2e040c08c8d0327ae1fb441f87e91a16082c18982b11582343c25a8eb7001e40fa560c2b51a42138c64847e9994a343c0028d171a56348c34e8ac10232340c081831f1a1a1fa49eb4ac188022b02695cca51a1e0464681820b0626040c1928fd9102640fa66cc69d0979329675b8ac18232340c10580051a2e0c4c407ce07097b47dcbf284bc8803001468b81191a06040c010818901ae3a3406a8d1b0ada15a468f8fd11a310fbe0cf811906f25be2151c8171a1505ae01b8e8d194a165c68c85272665046e1f18d0c800b046468183130206) (ReplayFast.packedGroup 6 0x589214bc2db0db509c628e86da835b0a2c0ab839281830304b0680fd2f4a15320c4c7710a9243842a7416d8c620284250854e82d70cc493f416781ce0a8a08dc1d3306d046608c8eef05d63a8208cc2ed05d23a4a05dc77103ed02e610c9724816f0c94390836280df504c95094151649003638485750db5002e0509722800f145c8ee40038a824152000c00b035a344400080071a0609c4648800301ae003468490b50f6e414c05c816c801b000418682b71a1d002e6878001061e344c1868118800300040058d0b0176001c681800301ae09c481d8c90801702ec0038d030006035c1388c9119de391c68440018002342c6e3800a800b0dbc1c94001800a3424124913d0001001600580071a06000c06b827119220164002842700021edc3de800d0ff6341c0fe8cab10b602140ec40018006035c1388c9100d601bc0008166801b10d46884005801a343c00580071a06000c06282711922062405b81670406082c0fe8d051a3e341c949806f0f6e1f04825884d000a345c6b48d230f12109486d811a800b000c0038d0303fa341c949820b1a3e080c68280c104e232440028bad0bd60a5c14d8d1502d61c4c690429b80ae11647ff42978006001c68181fd1a0e4a4c1388e9b192101be00180071a0607f4683806f2525059e0068d0f000e340c13893b1192102de0038d030006035c1388c91016e40ea006c0071a06000c06b8271192203ec9c98d068017001c6818d130412000c06b80c104e23244002800d1a160a5c04380890016343468c825702ce3454bd291211a11059e14b800b0002001c68182090006035c1388c9102ce343c07f8d1b09d242e20b3c297010a341400580071a0608240018271192200140c4829b2526341c2148167212e1fac0e5882507f90a6e0038d03223e09c464887b722010a5e0038d030412000c06b82711922016442d906d0f6e1fdc3f3829b052e440468a429b800e340c104800301ae09c46488059000a062468d929301fe341c687904f0852476c6828e1919550a5e0038d03041209c4648800301ae03040028bad1a220e641268d09006a3a6c862424d849e382a006c0071a06344c104800301ae09c485e8c90800f0a6c126904b0006001c07f8d1b01ae09c46488bad1b96342c1ad90db052e34341ba800d0636348c36787491c6617bc68b400d9b96342c126904b21b63434001800706b60a5c14d80fb1a0e035c1388c9100b2469c14a8d09001a0adc42d943303f63c1a14dc0031a7a001a14bcdcb1a16093482590db1a1a000c00380fb1a0e03fc68d80d704e232449548d09234e503c18d8d131a465ba43c4829a849b1edc001800701fe346c037c0d704e2324468e84f300e5001e0038d170be2347c68e806f0ca6346a037c0071a2e17c468f8d1d000603f432a8d06800f343c6e58d0b061a001c3db88352096336c7038297002a12e2003c2711922343c6e58d0b0006035c0608005175a001c68f85ed1a3a13843e7806d1a1200dc3f682531c163452003c30d04e23244001856300de080468392931bb202cc4018007236a202a037c00301ae203a001c5831a2e000c0378577049a347a037c06f1a26000c36485831a2e019c0c484b71a06082c68f91790f4a348a25bc4b71a36160c66b8d1680df000c2c187e91a2d000e25b8d1b0d9201bc0018d0b061a09c46488eb70c82345401b84e9220243143db800d227519063748d0d096e346c36485831a2e019c03780031a160c341388c911d6e01640c484590c8241b40448d190ae24a1406a8d130656348c42a80031a16390c1e846418dd2343425b8d1b0b06345c033806f031219043d584cd250a0354689832b10a91eae2c18d170aee347c25b8cd51a351ba6364806f0006342c75b90328c8309c4648806f0006342c2678640896f1b242c18d1700ce01bc0018d0b061a09c46488eb700b206242b584b71a4203541958d0d010e1ba48368dc50f761a548ef8fb31a291ba625b85831a2e019c2b5818901aa0cc440244b79a4212dc68c80891a46160c68b856b0d9201bc0018d0b061a3adc0c486990dd21eac402cd130fd308241068d5a896f348c36485831a2e01bc0018d0b061a09c46488eb70fd2344c40288ed099e348425b8c790be2083468f48058d2a000c2c18d1700de348c3f48d130d92342c186827119223adc71a8d030be2347468f820d1a4213dc63c47ed873634423f4c5831a2e15ac36481890f4b1ba469046c98b06345c033806f0006342c186827119223adc0c485530d9212dc68992851a1a1e9468d87e90fda348c7d98d15006e01ac3db8d2120961a6483147a58f4a347c03780031a160c3475b827119221b2425b8d130b06345c033855b22f2348a3f6c1890b06345c03387e90aa601bc0018d0b061a3adc1388c910d9212dc689928530b91fa63d28d1f00de000c685830d1d6e09c464886c9096e344c2c18d1700ce45e23d2c06f0006342c1868eb704e2324436484b71a26160c68b8067031215642b3855f1a36348c68c833120ad1b262c18d1700ce09c4648806f0006342c0028189175a17bc2f88d1d1a3e15642b3855f1a36348c68c8d2108c2415c27b832b1a1a436c82587b72ee2477c0178d15019650247d945838d9202ec2c146c984e232440378eb70006342c1868e070f4a348231fd3972775160e03780031a160c3475b85831a46))))) (q (q (q (ReplayFast.packedGroup 6 0x45b60d08e8aa2cb5684b1f504d9f6a5c142fb4939819624e264cc275050200b249cd04d1931248649c8920a2a324c43bb9150a2a70fc4bb25151a45624ca8a0c96f121604b4498513d8e8a1aaa89dd07915493936a8096ae9c933934724870f1cf93936389870d1c992cce1cd85f69397272ca998b32933f267c1158a48927323ec0968938a273170c3229457244d449e18c83151d85447ea2f89e8a1f7098c83c50f7839a51ca87ac6ed285d43b61fb97649ac7358c31250e9827a05340164e8f81fa3a3a37dc3790df543860fd97929a130f3468450ab83fa42aa86fc5192ff532ae0fe8caaa1b3038c03950d1842a0912823d0472039326e07f8c9aa19f1e7cbdd4d1d80c234722d5c5570b5502de07f80b6a19b18bcb4c4fdf83023f7a85fc3bb30a542f633a983ca1730954bfa50b5b0fa61a2859c3570601425e0189818a1130614bf750438646410a841c5692f4541f60e69786a0ef0ef4bdb4cdb83ce336a66ec1dd19b940ae10b902aa0d703ccbcc5065883a57fa82fc10521bd1f5602f87d4a0bb170cb5c505186f25baa3e8c57b0fa141262ad9672a08f4d94b3d503d81c647a281dc62b2df540e63a896fca06f18ccb2f50338daa1b6c2bc9438a05b13e48ab4fffa6764f049d64f6b81de4faa789c0531ffd33de0ac815d00aa568a676c18f2e9d202e17498128d3b014c016815925120a442488844849309249a7880b107e1a742b28f131eb112f610c928483cb086c08881e50979331626a98ec8b07160c66284e109b2134c67845838b0633b427684e519ed33b67b584f319d9160e2c18f6ca04b054c0a09406a02b1d7c39787330d060e0c23681230bc9404e2ff88a49fcb1d743979310914b16d49bf88a50c153f8e39c83da9fb7196c3058fd98afe14343f146e3866e1b8c38b4fd18dbe57d278ec60328c93c6619994ea86b3164438a83590cb53c461dd84aa9e0f1314c1a44ab8f3212aa780c3e52a12581a77ac79f06ba1cb2721d7571c862142779c14d09361792777c6292cad3bae24485e09dd30eb4a6483e89d6f57841ba841b29953ace0d0860c9d4316d4962860d1d3b048cb344e9b898a52ba74cc2a529f53a5e26295029d271b8438a4e8f8ade05aa746d8890e51160e2c18f7e8c831e7c3204e8b825a0752744c26b113527ae5bc81a113d539b6041805901b24e3264dc56f1935393eb5c852101aa06ce32381b29c8f023417a4e458dfa4772721c56f2ad6486407e816a9c8319bc0648e3d892a1a3271dc6db0daa38de19587089c6b1b8425b4d5fb0d61cb2694c62f0bc132a66af8ca91a5138ce7278f289c4703ec1224e1b85c209821c2c3670709386633292dc8957359c3c7445f8b7649542f080550956117c22c85f707364c72704c3752499381e2c6871a9bd319149dc4ddd8dbe1c446ee4de38c8a377e2e1921c9bbb4bac3c94ddba01248ac32a842c8f9300f423f87c901213766af386849b9b198c39792d90dad372e13887432fbd1ec602f87b09b9316f4b304dc5869a5e9a011d1150db50066011876f003245e46e483bb20292cbe36086bf16510e5eb368b0708f22cba011c7891b8a07cc6e481f702221014b88801922f24e448b191cd2c6e0e8c1cb86772e32011c8dc40199b8a07cc6e481f700ce01946e2878904420cc42bd908722ce1e7c01180190ee9008e03380650046186c0dc83bd089e5d84356916306ae5b826e4c33104421e246e281f3084a06e4a0e4dc7ad6e24726e2c62d28391c7e38f87749b871d141bc83772c7d36d62098c93244935b624a86929ad317d42f9817b2539359e3cc844b08925d243c64d638382071c10d861e8ac315846ee4d5f811632a46e182ed1bad356e04582e91ab934f600e802702b534ae06295609a4f009c0159621246a12b2691c38b251125ae483896b025a24b2690c0ef0159347e37692969a3b03d49854d1b906e1ee425a80b500d934667da8fa90a05345e08387d89a2b07cc02681f09a27014c02781f49a23475cbc44d0f853a403a686c11529d1342e6e694fa9a1308ec8094d07877e0a8420696c89a0b0b6cc5680252a21340e3cd876899f312fc2dd874f093613ec06593bd201e09640164cefb0a2444266ec111041e070a66dc0ef19b301340544813854a403cb6481772e3e1d1c3a087450bea17dcb7485770442132406a96f3064601d440982be99af1bb4bae4cd58db60c142ba933e80df01bc9d38cd50d861af45be4cd5a74e2e0c33f93a72d59334601582e306564fea652c51d2325324633e82708f6363b42b287b098f30b6c1824bad8b1a1c52002c15100092b0614094e48df71014aa7811721190d2e3cb834b0df523beba68673118e4bd4b0d485582e6529a428c79f06ae1cb2414c6f122e1209625093ec90471dc42a84391af56014cbd6414b86da0ee40a5839090330db41dc924c902f16ec92a98350bc2053409e84c901965022409c05300920662407c36d0772403a403c27f305500161458004900b18043b148038052007c0ac47ed9466163450947eb8bfe25aa3f4c5732555046608c8d6d1aaa0b9c6b147cf863a41723d5c21b03911e961ba92808dd325742ff89628d930834bd4464186ae11222c1ccc509d233e225cc67b2c9512de3598714849b01941264435892623621fec7db02650e6617092f523290a8ec2e83010dbe4bc214dc01b027e) (q (ReplayFast.packedGroup 6 0x17542ff8b208f2b2be43ca8e2b8ee20d8257cc7950ee62be433a86fd1c8a1d247da957295f301bcb5c806f2d4a01bc2538af90a1a3ed47b88e2b08fa5b327b8cb0d0b6a62443054af980de129c57a8af91c572c94b558b1e95f311f457c94ab161d2be623e8e2b1ee2182457c56cd8b4e16347ba4af988fa52ac8098b208f2b4d9c3ca8fb52d9a2bf457d8af315ee1afca028755308e2be2b66c7951f6a611c3ca806f2d4a01bcb66850d2d5e5b5623e885cad9b2c7c58c839726011b7633a86fd0db95af63318682ad732bf49f88af895eb01bc58d93f1162d1e563ca8af4ad6f4c0458f4af59c8a01bc57a92dd95fa2bccb558af895eb391496e8b0d16022c445878af529554b76722806f094e5abc72292dd2d4b2c249f88b04a5bb11f463596a50eea1e0c36a866325b95abe0378b0316365ab658b96ab8eaa5012b54c47d29555a967bd8f710c1238aa3cac74b0f2a1dd2b51c0612fbe06f428e85b10b46432441482df0db15a6603097df037e487428e83e300461b648bc85a3012e4f22ad5c2db2b560a5a996c4a5265a179ab3dd66d07c65f7ab39c57b222559b628e82710db219d48b15669a43a510c3a1862b0a3a09c4c058622acbf2c24b528b1aa1eb1e5c87a564380c24eecbd9802cac7f106cace56218e9244560309114a1df43bc584561b827657fab08c6fd2ed557fe03096aaabcf18ac3ba55c788fa2b2a9f1c06104ee5a3433d93e2ab431074382878caac319ecbe4551181324e9aa86c6fd0f1551069908aa0a7270fc4926536b8c8a17d291dc061288248ec16b93baa4db5cb40fb5121929e2c14ace8a9a9d4312346944db399b6079c0ac815d022a406a440c0e3224121ee03081512db50c6e18d939290ef114c23f48758f3e1cb22c7c58f208921ce31d8ea08c7f18a493644b58e8e17da033c55709690196303852480c702240428db280c3018403380630c7e019443d4061a6d60184032888080c34f0c3aa806500ce01843b088730a0e17fc43b849910e921ce4398065877e0192a84c0a5060d0196033806500c6509c2fb54eb89324652358c6750dfa1ac2a3bc23928ed53a617083eca9a70154b2154af86ea492aa54c74907ca6032a53c4130955405e1e69016a9471b5436d832b30190f1e1e39499829e4012864c59b2191524e3a796c30bba3c4aa32c37920b5324e2118c92a8bf5a8c3cb975d0e4a1c9c3c5841f21f136d66da84132eb90086014802131764534c1554458ede1c9aa1ccac30d822a92a17c5ff2dbd50b631d8b6ca85315c4c1d534585ce3542352c4fb00961a94040804b09f60a7422c82a5268a171cb80923e8d4b116427d804b310a018406380cb099a0a9c3529408a8271354c664f839eee3e0c2688f8c8c2f185c2b99704a72f17dc9cb8747281150467cd85e6a81f11f429b5409ac965b52834c05f0aca41a29f6d0e90bc94fae2e9804109054f8e3a493bb8b964eea9e0d1030b8a534a9ddc5c900594ee67ad87111e114ec60c78f529c1f03ec21c83629b770a5c2ba92109b632b4c11589c08fe341f43f892ea9b5b19f416c86d683fb36b410181fd0412383a6d6cdad03f608146dd4dad9b6236b221bc4372dd14eae0369097006600029d3c2db06054e9610c83e131ad2cb657c8b2d08f62cea9b9c0e326e6477a9c9c0d928894e369b285bb0e9e1b6c91b964f21d14d9633d867d21d14d5e0bb904ca30b1d3c8c25173a2e63f0a842c26b20f1365e09c81ee9b2b01bc7ac4d1d9ec25e7476c4627800236541748d96819b067c68e935700c24d940c280cd06520cc4842938d0e86189a9c6d365033e34740668329314d4dc65198a35290628ba842c67b0a461b72313c7450cfa4e32066c18526ae421407a821300c2090c21c954f01aa14849b886270af61b6436a87450cf6048406683aea6e314843a185cb0b92509c36d80cd84ae3e8c066804529514d9668e80f5042608fa484c909025a24ba9abc0f50426062c11f4d1d833e347403080f50c5a4d5c9b287450e7a4dc29c6c12100ea00b29b8c62d2f02084c9b881912fd53a162ad8e84a6e318b4bc0821300c203d406a832d21120eba9b2c19f00c203d468e862d26ae05ac36b5363971a2e3c3598b86a6b328bc51986b314594d5e29086230c4a45e43a186dc9a3b18b407a80611a3a1484311862522f24d563a186d4a69f1e34ba4878ea5ab4b540f7531183de07dc3169710a5d700cc070806a828f18b40a352d5a6aa40aa754c0ff0b5d09267ad8ea91e9e3cf41248ed4a5831e649b143b5a62610441da8d66a57b1e5cbbb52bb85b65dea95cc61902c6636c2f150c38a9a430c2a452b78aea4cf203dc07b057d4ad628e91dca55717040ac510586f24412950c67d04c14a7684989aea5371d5cae15291877e4a42949c3f11ff14a4612d920ea507086c0e2527f8b6a06847fe85d70caa402a907c5bb0bc260d4907982284b74dc412d522380fe5f6a82dc177077e0eb2400c03b20b62002907c4592e0147de2dd9255306a43a422c85e0a2e31d5453c425b8b7649548d78ef3091245c487480cb04b6403a8f4c50d1c89476e065802d0cfa4c727f2c6c31fc90bfea8582fea3af0fc466b51cd8aea14928e5d06b060d46e628686d8a36b1094191950ca35b0b5436c51a78e8a1d0c8ccc17b024145c6b69931d02b245c40655173ae024e5a8b8c4593069) (ReplayFast.packedGroup 6 0x143198fe3163e2c9457e965f295621748f48b20963f17fc00286331fc6152cb0c9431072e4dfc58840059b6a001457acad32ac22b52002cdb50a962bd458f8b25000a35ae661839386ea106c82d40058a96586458985b50726001452e4b1f8bfe36d457a94310a96586458885b526fe11b47ed931f0c6e35ac58f4db58a962bd4b0c8b1b163251ac58685b50a964dfc2368fdb299e36d257ac54b2c323f8c83f8b2515fa597c589858d0b6a52aca078b210116176409194e115e941fe2ff854b2c3250c457d8b1114a659fc0378a5b08365942809d11524213f8e2a5961916362c64a358af7161a152ca6790131b6b2c5c31b8d6b8dfa52e2502cb19159e26f4ae48af6872717542eb846d024636d4aef8a0c800b0dbc9ca8005141a0ce42eb812327a60e4c11282632abe02ea002c0a5000a0b6c6b5944d222a1e14908454b8a9643d49b38a049f3346fc3114db5917a48b49c34d6780c2029445e93872d6a5e5c0fa4a058a96378c5024acb8dbe536a502ca051596152c6b38b071b6a2c226b3cacb1602359c5928f7b872e17fcb0f4d678a9636d457e965f10ba163428697a11386359c94a4db5a862359e6f48cc296032b2456a92ef14a52b2e2a58de912a52a6e4038a0894a711f48879404940b152c4dcc6452625152e2a587651acd26c6c5c8eb28f2b01841ab86ed2806168c2cd8db48a973c443ca8d670f2e152c5808a9b16062c244d88a05210a294c9ca89b91ef626ee0d09321203a18dc1f88fe30c1926c63ca8d670a962a6c565907f137226c458081a10f2e518c0ba95e90ee926c658495852936589c582454b9ace1e54a208f990a9626c42ff8b12936317fc4e1927f21de542c52e454b8a962c345898acd2da226ea2a5c5b5240e152c56a89b12d9a3aca2a5d3e5138649fc877854b14b94f962da931f0dda4f9431b949b0c1626fc2869828a40f1e5c4de81a11ffa18dc376878a9f333e643ca8d670f2e4e549038b0d16262954ac08a06a40f1e546b38797272a51047cc920728a650bc842946aa40f481c3cb93952a5629748428a0caa5716d49bf846d263e59fc3cb939514b2589c7ed5207963656148238b169f3351046b38795240e5a9483f8f9916262954a9989ba9f333e64a2985ff21de54aaaf4c0611fae1e5c3768cd70f160d4c110872b0b4614ec9429192aa5749fc4e1507f80c21e5c7d2835325ee1cf43768cd72a560b54395907f0f153e662da95e90c663e62af4c5b526fe175c23681231f320294b5a81f50a1a57a2b52d2070f2e0dfcb528b13159a5ab42ff96d18456197431b931f26422c3ab52c54b2a173f5c66185b50f2e4e542ff89c303421834b5286370de65b422a5c5b50f2e4e54a858ad51386068494a937f0afe11b42a5550b8f2e4e54a8589b103423ff4b66c63726424c7c568550b8b6a1e5c9ca937f08da4c7ca85857f252a26fcb13865aaa171e5c9ca96cd0342152e308850d2a16152ab66c797137e1bccbbc901ca40f2c6c2ff880714ae54cc90389bd024618cc052835303ea0c0cb5cc19f05964242a44c6ed27c93e66b5c948913863e643b186810ba95ae62da8a5d132e3acc31b931f26422962a20c7951ace2a7c5528a95153a5bb4a20967f147151063cb9395135208ac32e8637263e51026b3d3671acd36b61358dd89acf36b46b38b0716062c240d28a530d7e42fcc278a049acf36b46b3984300dd3c4603084111e21469654f86bf1545359e6d691a51ace2c940d28a5d217e283494b826b289e1bf45904d6780c236b48d296b908224c4c6b383bd12ad5ae63cc8411252e1b7c38b833308920ef46619430ad5b29549ca89baa34b36b458d92970dfa5ab26d6c795234a2c1c5658b0316121afc6d68a052c7a1b7cb5c8263305609ac52956b99f261a1416586630dad36b60308b090d7e201c5299431278652ec582812302ea19d472286fd2da6146c6d6802d19865ade03a8aacad5f174c1c156ab814a0c12aa2c3f12d914a7e94f9505a21e1d7a94fd4bb0ba650c28d2c795253e469458894bd162546968d2985500dd4bbe56986bf15a946962da8795253e5514a8294ef164219d472286fd0dae1434165860b0c6e1e4c1f883d90e6e4bbc8d25561ac2650c2a82d5450d2a4c0444d846d04c64f0c5928ad52ac24feca82927f1386256431981772e7a17dc2fc83bf0e7e5d043c38fa4aa0b098c091984914ba09ac8778a0d270e5ad4a8480ff2a0946961b38a5d234a0ee44ac56a58f164e5431b8eb31385558636f963d0e2e28341999509060e270c04588070342487c52e554595462a94b769430a53f2c3454f929f162e51ac0308e450a2e143437e86750dae16d457a860b0bae4dfc0cf81a10c6e048c23689bd0f2618cc21192852c1a07c294fcb1b253e1d54a35875c9ee30ca412f8f7130094b768c995612ee53dee9e18b048f2b1e54737c6ed0f2e4af439280610f1a45ec3c543b5b1723ff20d2c0610769068e0d181a520892be604581ee8f2b4d9cab9879495eb1bf433a976923f11e5603792dd00de5a943ca806f094e2bd457c847d2d6d2be6815847d033e2be430c811f1ef60724b9697ff1cde195c7ba4af9a9562c3c7fe86370be91e569b3879515f21bf472287431f6a5512ab9d847232f3ed47224af980de5ae40378af92d493dc6b828617232d2be63ca806f0b665abc23e96b72956))) (q (ReplayFast.packedGroup 6 0x26c41e783b9000a053c4df898d278629644cb907904d62814505499794b2072cadf89ba931b26a44cb907904d63fec4c649979ff6265a4d4c9a90c6228e4ae089fa937f26c41e783b9000a26fc0a74db18246496a4dfc7972f7626fc9e18a590f2e46dc4dd90792126098c0918353155a4e3ca964a59954228169738ff8937f1e5c8db8a05261a098c9e198b3137d26ee52a89bb14b126c61e783b914ae2a7c1b3814f0f2e00148db89bd1ff20e0c1f88123203a5d7492d913f30690f3e0a7800512a61e5c8db89b111fd0ee61dc83cf029e25044a989b19ff24f0c1f8901d12a90f3e1e783b9800a0ee4a4c43cf829e001447f87970c624b2a0d6cf7125b9053e002814f079e053c56989571b62053c0028e4d035a256435f875f0e5e1cc4341846d2b4625444d88f15259e18dcaf1860c9e2b1afc5648a389c9b393447f4db192a62b4c0a74b11a02e529a569c411077a12aa0d6c1a5029f4d9c0d68acf25de2b540028db1029e00147fb8941035b06b40a780050e9e0dd420d85bb21ca608cc1a84631e2a5c020d6d36712ae39340028ad3035a2c44ac08958962316ecaaf8958835b053c1b78e4d000a2b4c47f874f0b761d24588806f2b0208ac9e98a0d035a09fc97d94ce9623198c341868508da098c92d92fb15ef055c88a4ad396325584a70414f962248f45888af715a62b3c0028ad525de053c6d8ca43159316ec80a414f829e4e3c92d8ac908da2eb442e93010dbe14348ee8ad096232bdc4a04afb8b76533a57bd3671c9a001457b8aa5164a270cab48333067228344038a5d06ce41e41c18263024649d458981a12a4e47f257bcaf71c9a4a54002946f2b5e2a8c6d88afb162256fe314913895f700140d098232b2a18dc3178afb0cbe47f4295860eab5f16ec35f90150ebe1cbc341846d24b6568c091814f1472632452a546fa8de16ec3af90150e5e265c342814f31852bde7269295137a08ac58c8005304618dcaca862f2eea2bdaacac74f102f205c907529592ae393400292950b76558447f89592b021d7c397868308da1794ad18123126e63244a85561a9fe2c6a94ace4d252a53864de8fbb29c154aec178cf6a52b50c44ac4fbbaad21c4c94a434386860d4406a4f2f818a3eea6bac6fd0f2508f606380d1047935ce32680d49ae335d46b9852b0a5235c26b9cf2f0a5e35ca6bacd751e8a14b4798526da4da07d2a73c46d27a93936726800523f718c43a785bb24aa17840a0815306ea44a48ed4f199e324e1a726d367000a47eca9591a52ac239341b3863129cd560635f8956aac30014a9ecffb12a554ae0028ffb000a16ec8fd80052d42048ca95800523f654f4aafd015124954f68fd80050c622c6ca858a56aa572a948498a5caa1756fca5d54ed917a5654a8454e18ec62c6a160c2c529c20b02a71c2c50582012ca70c0f7010147ee8fd8004a34b469455254db86b608fa002cf11000943ce1ad90f281e303c4056538da08e2b42030c0612719524e0309492a8230184a08543b80c250eaa40c06129014e5e0309396a193018486454a780c2529a9ddc061277550260309408a7db01849f653c180c24f029b2c06126c947de03091f6a3b701848ed4f1380c23c4a9a7c061269d32660308c98a1d30184874493980c224e2819c061206545960309164a04b01848124e4f80c2393a747c0611d1d12f603084bc895701842554d5f80c2357a780c0611e01390e0308e428d3b018434e50f180c243c2011c061004533e60308cf8902f018440b439980c20e626e1c0611b851fa603087e89a4f01846934d0d80c23432a03c061280d533e030969e9ad301846b4481380c2204aa5cc0612fad37160308dc490530184414400b80c2002a82bc06120ad382e0308e0aa9430184bd2431380c20c4a0b5c06102d533360308ccca9370184c58546b80c25bcaa2fc061315d231e03088c6a8830184a5050f380c243caa17c061302d5016030980e908b0184422540380c2606a9f2c06130bd4e560309826a6430184b07434580c20d12209c06108254c7e030974aa6170184bcb52f580c25e6a957c0612fb94ab603097caa44b0184912529f80c25d22477c06111dd4a160309722a46b0184a71505d80c24172916c0612e1d481e0309718880f018420351f380c25b1a1b8c06106e1032e03080caa3e30184a7651e580c25a328dfc0612c0d3d960308f64a2f70184ad7517980c248d28a6c06125e94486030930a8f9701843e5510f80c24ab2885c061250943e603092ae868f01841a350ef80c247ca83fc06123e13f8e03091e49f8f01848a64f9b80c245e26dac06122f535ae030910a9603018487c434d80c20d3257ac0611f8d035603080d4805b01840164a9b80c23e6a502c6b50a97411c4df400580c2152c00286ed28bd001600293670a962c0c58483d52786106c8904005a6ce2a6c57a8a05000a152c5808b251ad636d27edc41b249936d64e1822b1b6a29748778e8b258a067c5898f7b8c56489a6dac22b06de4f4c5068b1f85b654f2580c0050a962c044e0953314b6106c40c895696032a6c58f854a95372b3c58d8005137a54cc52b822b16324f4c54d4a05800a28145808005140a152c6da8b2515fa597c4e1858d252a4bfc6618a0d1ef654e4a294f7b86de0f244474db59ef62c7e35f9431253e330ca29841b10312816a358a04800b) (q (ReplayFast.packedGroup 6 0x48d4c714aa1a13e1ad43618b2312aa427c35a86c315420dd491585ff160a1d3c231d823306a118cb804aa1a13e1b0c35a8aa10d861ad484f93b915a248ac2ff8b0530464e0e31b93829d1b197c218857f06663a32a37c4052d254ee60b5946f27720d743cf872d07760d743cf94999d1e113aa37d69302d550ae2dd91af1f6617ca0d9c5c303654ee692f816aa73b097c36c539b8b7a18a467753938186031c328538d8e9e16f43a452fb89364bec28553258e9e2a6ca3552fb808e1792977c59d0b4a0352774c3751dd14b9e0268306a5a7105c20c80d4a5a30dd41d583af082e468a964c747074e17ea4d8c1571361128631784a10bc6178424690e8894318bc2df8a9b21d212842f44ae78c622b9a92cc7430bd61aa2921c87b03ed479e8f385e4a42b60542f152038c0224928d2c7710e4d44f63a185ef0d59427e0b59039854a5ef25afcf130bcd1d4e11080d482d71d6c3a9806f02d61afc35a8b5f13060eec7f9c17700fe341c68497db0466035426194bf1fc63fd25afc6b50d7e3fcc5af8983204b16ec1df807f306a3fecc1193bd1de65f6c26184bf005a3cbc887829d058d3fce2ff86bf0d6a260caa6974692af122401647539fe605ac35f86c31556255c1dd82a52c5e52e43a280750ea53fce0b586c31556053cac08813877e204a7edc111038d3eee90a93689ddf4c4c2bd92969d6f15ec19280d49c130dd420294cb2a9d2d5e2618ff4950305ec9cb49b1828600b212dc3bb06b6111a0b7c37902dd05ae4d8875b02d601bc4be89b104b62a042ff8ffb16b12a064d8825b1ff65d1caa68b5882d726c412d816b12f915e671291f282d70a941df8b572d92403c11a913d285615e40b549b195021ae44bd825b15021b143ad8eef155648ac4d84a819502096c11b83bd0eb63824911806e9c1308dc1de8b57854a05dca5c814500ea064a540c6b904b62a044bd875b00de1ae47fd974725a62d5a540d8551501365e87c97da95031b1412d8d97077e2a026cbc6c504b6365c540ceef1501365e1528e092d921b1412d875b1b2e26c4915953d0329365e15284c100fe631c16296e90646410c84f83632736365c64c4e099c121ae41df897b1c120efc75b4eef8eb617fcab089690c622b9cbe74eb78d8a2aac4a94e0984b61ae475b897b0d721d6c704841b170248ac7fd97e89d6f096cab383752b06106c54085ff12d218c498e8ae7a04a4952540d22b13010f1e20283bb2b05096e54089df078e2b9c5be875504b60edc4be8ff324b22d6212dca811d6e0f1c54089df15ce2a0ca99987d0eb601bc4be8fbb06ea493412d81770b76215420d8eee95cf2b9c75bc3bf12f92b9eac183f1080a3fe45734abba7c63ada540c3c715021ae44ee8abb077e241255dc2a52e3e2412540c3c70d720dd454084050776560c926897a95030f1c35c8a8115ca2aec1df897a957725ec1ba8abb1fb62e0255dd3931bb52a063628a81077e254c4a3822b08621c4c32f97cf098a18dca564a81878e560c1f886c515563fe4567499182f647923a9c2a5318e1aac1a4835b0dfe1d4c20780d48ea70b1c1d8835b02e603520a5c28502950f1e3ad83c700de0a9433a86ab0dbe264436291a5136226f43a99475159e0eec91595612a8a1df2514c0cb28112646c2a8b1924c22e121e3ca2924862a044c88abb15561ae43a783bb22ea25ec1e3825b306a608cba386290bbe12fcbe48060957728a49218a8113224b24bd583912f5a09dc0a18a9b135b445481c499195764bbc4d689e3136a4a444c84abb95762b9c5c2947513bd2ae68f297aa9503490c51492e7100e480c35c92d115022ae41a783bb12f601fc87d82c8a5a31d3c33a82a509824b42901c74f12fa0ef412d983530461dc431485770ca2103c90152e7a4861d6c51487a125ce1ae49778aab13b94bbe35c8aab17022b94a3a8ab8a5cf2aec5738b8507ee5934bdd8b6aa5a30d3c1dd97c120a23262921ca2924862aac35c92cb8eb62e04bf4922aa4872e149218b58a5230ce484c4aab854a19d49764a299e222aac948985514524b2655d8a8306ce4a544be5291a17a4a44514c6b915ca2774ae98a28a5232b9c4ef822b085a0fc440c897c95572aac94886b90eb661548ba8ae513ba2d0c115858d0cbe18dcc11897aa5232aac403874f30aa45d44be92910b7a49d4ad18ef326ca1224a35529192fa1d3c94898352e8e3ed42ef8060a52b62041c14aab95564a5c0d286fd1f761ae494a8b569f77277c5ac953315052aae55590bd25921d6c35c8ae513ba5fa47dd52c996b2554c5be50bda17a3e8cc2c4aaba592273c555880714da0d9c1c181232e8e4c92964c807252b4b440919747264d40562e294ce9fef04440ad4f718a36062278ad3b91e9d3936b228af29acf0ccc38d4b2f8a460a5a52cc407264128e63198d66941719d498e4a058b6a068496449fb8c6e4e724dfc0a5318926ee1a797e1291d26c60a78b1d165e2c9a380c6ff0e0203522a5c37504360fa20d6c7970dda06b466b414f829e152c3cb83609353102c66b499788164c4c94b985b119926367f18d5e8a97001468f814e87730f3472140058772053c0028797236e2b541e789c28773152c1dc8941159e4f0cb1f8ad08a9726340a780050f2e46dc9e183cf0a9526360a78797000a46dc4de83cfa3ae3fe21dcc14f07722b3c9e1938c8773) (ReplayFast.packedGroup 6 0x3436b576f86560b8a7bbd1150dad33ce7bb8f7309ea33cabb5c05509595d867418d5705d63b0ababd7ad07223fdcaa757558052007c0ad5743806600c40004cfba74233eaac0d7432b0213d42738cdeab0333a42748f369e7b56046748f5309ba3d021c7c9b1071d3cce79e8f32ae9b16245a4574b9e863b6c34d8f60ae93098ca274f3d99ca135c79e57439ea6338c2778f30ae7b11ec39ac5d50e6a1a0ab94c5ff0c062c1ab92c8c72e47032c98e571f829e297ab8cd3170eb943de87690f721255c3e09e814d118d5bf6131930c9bbb0fc46ee56fb82aa40829b5c5c326d5163e239858eadf31e843ba56f38b3e48baae3c4792b8d5bae878872a9e3317fc494494388da236247ec8fd128525b678c9508921324244b64d738c9e35ca585c14f16155b96977872cadc31e5c8db56df920a08ac4a352f581a64bd28d0c0d923410b5e1b782d690ab19b442a454b8832152a405c0d910155b4626796d0a2f317748bc52678c5a499a707c3231c1d437e31590dea1a303f48684b1d829e2c72aa6c6712a9943362df90cc99ab335436b40c1813603023d7c05d0f5d1e9e02c87a688cf00a42334cbf86da32fa742c3111d0941960679064a34300f48d0552588ee5492727c5c31c9d5b6e01a91c69ab70ccc6ad4d27803a349a685c3bb1a1533be2e18ceeada313d4c434c7181fa31c21b9c3732dbd5b3631b8aca86e7180c1b956c9a2525b1e02a84aea94f1c1ca5354cf8b86533a8f2c36d076e0a941d7875102f6598c8f252ad81364fba1cac9b123ca0e5220ec41f083a03521e4c3c906e24ab274dc4c50a0e140403e85ad0e0e15b474d56bf878a1d1c2e085bf2bfd461e0aa8762882705543af429fa30e19342094261853e0982b56c06905895a963189556a55b4ab401395fe96231e645884b578b322d5a46acb850d6a2e2a17ec2fd11a90b5e1e4961b2e29098616b8260ad3f048c31f4497898a59f4b188487092e00b40b893c0ad1b17fc538567f806a1a5cbb75651833a043c0cd564d891246ba775ca9b1dd60564016848928213bae2f18eeb21d1500e262940294db17fc53655eb89fa57aab22c1bd2c7e188c3a38e90ac7f06f431251a381aa468c32785f4a44b1e5cc1f92252eb9589e2ff8b5cac1f17fc5b156078bfe29ba1c6c151050a09dcaf44151871a0e540a88370abd321ec1b8838e843b088410e85f88def1bdc3575499a34a2084a4c872cab930f3497455bf8afe58ca871d2ef0e5105ae871816a96bf127c5af55af82e22152550caa106014e6eafd80c89c8f03bc1814ac5a73649d243ace4725fe0ccc43a49eb93d62b12ac2c66d2b7525ee17e897a95f71d3c57d5581adca338c2718f3aaacf43a492a5561a7ee47eaaafc3f10955554e0ae8000967b11dc59e5407a80e1aaa37ac6f509961abaaa6c48f0d19551604e854c9def013c02981f69ddb48d40fb4cbb9dee32ec776553d805a231cb2554ff8fd61ae49c154b985920e7416154a38052171cb404b5f8c62498c349814116bd4ee624c925d28fa1a4a0aac45d02a94e0e2ff896c88bb1d343379217232a3f1ca34867323f65284705845d06ea528a965d39923f719cc144802ca337171c0bd85f6a2f30454b944fbb8ec248ac7dd509f818a034c2d65025891e28a27f7d2bf1fde16b25afd7270e9a1a343a18b5e9d1b46bc3148e8d0be9402603f83bf05913f1e3a6866f2da53eee399875507022a32774c6ef26793a3611096569b870ef42078173076135066e184951ada167c477850b05760abc9c04aa1aa8e0c0a4bdd06b0e5121d62bf8874920f1a4c247917890ab19c48b946bd818e034412144638912476a0b5d2f32e72142a0aac16b1cde0554231898102aa118c9dc89070d7a2c74812885488c7215455091fb08c625ec550885502aa16ec91594ff2036257c482822b1a8224ac1db88072e2a245c09193229a832414115816b06fe350474685bb0c6e18ec2fa89730c52466a6a0c905252616ec1ba83ad075605f40bd82a125de4bec0ac92751dd12b461a993f4954325ec231815512760fdc6ed497b88c605549dc894688c721549dc909f12f60dd4231497b92f6215448386bd02aa4ee4812982327062a7a4bdc855120e1af40aa93b9204a2b3a4a4cfbb248d21560aa885512ea252248cc28504ee3f1c33d940890ab246448386bd02aa4ee40b58855163a1d6c0ca922a9233241c35e8155277205ac3ad8949032a24644bac5ff12d12526ac28906927b05ec65f4919877e01fcc368ad0920f05549dc909f120e2464301897b204a2c5a48cc155213e48ac5c044638e9e4094231490782aa427c9654155a13e1ad4a5c8987127a52e455086b52772427c4a4900922ea25844ba892d076e3f244038155050a24640578241120e02341158d4092eb427c2dd874f06ea05ac6ed83f112ea241c31883e7235e485491b952d891247ca4bac37f0b76072c1158e8d0c6e18ec2fa897502f633dc93a50098fd648aa4a4d4b9129124f6a5c86b5213e261c35a909f129248ac49e83f7085a195480449498d6a4ee484f8948a9732a849dc816b297221561ba83bf00fe61b40bb90252e8e5c7c9268855053a4bbc7fa922f097e01542578d0d2d32595aa70c35305b64bdaa5cc16b077e2a8403f986d27722b4603f83bf02ee4094ba397db2d7e2064a3297412e8617dc7f184c3245e)))) (q (q (ReplayFast.packedGroup 6 0x4540ad982b050a09dc3a8836f28120edc8028807028606b414591150cf620640a58ff702f624e415583ed07d21b3c1f88419197e4324394415bb0560a141db836f0836578455d81170759055e16d9576827f5134a4d942305a647c481d4115822a0edc403838d028504560d7836d076e04fc0a598bb02ae60ac1428d3d2eaa04540ad41af828606bc1db836d0842324c7eb87970dda4324b75488fa66e153a0d7c3b70ea206bc1b69796835f06bc0d6982b04c6223a211c0d51ae6108c87f4919a72e0622447c98912fe513c4c243c98666549a1b8d4130585050e0a1875106da62ec48c982a8287050c1b783b71fd23f24142875104ee50241b897150246223c13181ad027e20640a593e30cf60aac0df945f07da0fc416586cf0da644443b891a506c24dc4af483c895ef3e044c443c993d22d2488f8a3286e357640a183b707920dbc7e482772e2a0a143a89409222a05ec1d684190cf60dc4abb86cf10320aac16f813f0c6a4e843ba90e30f410f261db81431f9209dcb8a828506de1d4425c83c906e23fdc1f486350eea1e1c668480f855e0ec20a1c14331760edc7f4814b1a7a60ac142880e82870db4c5d931d02862bdab2fce872cbd5cd66598b86ac370a7415083889fd3201c7f4532380fa04027f4c3b70ea20db425c98bb2c363fa40d698bb024604fc9915499a9322d22953c6db0daa1c1495355d594362cc404689d2a9ff3ea43925323929624744b195d51215447e88f9322a9fb126c31f4cf5838a086410d878e835b201c0d64cd1805a3434a7e4991b156013463c40b3806a02ca0d6ccf5207206b2407c80f02b506b6c1583b7035a2066142827706da1d44a0483af0cf626420d6d82b05560a84142827719ea0db41db8751035a5c54a04911502220fa41f684190d9e1ca497793a0835b1d44c15828506da09dc0d69409076e4454407d0050ea20db4a04867b027e045216bc8290dad052e1b6813f1032203c0bb814b054200a409d85c702420b5ca7a49ada22a3344016414b82960db43a8880f053a0e52011c02d0a46008a0d6ccf50ea233241a586ed0f2e335c2118725219206b20abc14302ae26b267ac3b729fe60ac13b828506da33d40148370a9ff0db41db875129fe57fe152867520a2598caff442188425e526b4d3f12042261a08ac01b022a05ecb408d69075a24e4b9a54ffaf32461c3f5875529fd5e661b683b70ea25e5e802813b097257fabcac2a107555e1e332869eaedf15ec71d4abb9f920db43a88aba8903164424041ad8f2e1bb487a81ad0f1526c615b92bc8517055c14589b0ab4f1bac9a04ac5ab4e2b12babc5c331455afe13185d0a71b44549c654ff8ec253fc3af42f1811a0bc2b36c0d91a21573e476913f0da956b64c49299129555c64bf847b12dd2406480890aa827012c7d6957101014e5e99b802c9f071af4a624f81930a1b844c54b3d837218b42e485230c490e5e1cb8b3c8ba3176c2e885d4871b0e347b8c67b19a333441434bfd818a031c3844195832a180c5fe4f6f85be0a1a7b6cf6d2b5a3dc47ba84d91edd3db67c194131ee6136c7b64f7189ca134c7c04e879d0e3dc45ad4b478d12226c5a353638db65dbc36a4f7188ee11ec59f4e8788f211ec5984cef8b225e1a65fc98930422612280c50126c52ae63598988927b1fac4c249018456252a1c7c38f0d8a1b0c4be48d5899a4d0c47680d327390f16b8d86750dd63a1a145c48d1ee246120d2c0290c52148c6b1413f834a04fc1c883c5200a04ecc15836d00fe0a2a280c8d50d721afc5c0438985c6003213fc32d058d04febd697ab072209fc1e2956b081e48643cf835d30ce08fc2068277027e0e243a8887b25de382c25f850084ff5eac13b828504fe04fc1c48751072b4454a04427f872a5d5c13f4395af560a1413b8391028609fcaa78ab92d7e12242f081e51ad10a2e13b83910ea25e52143c51b0db509febd58389050a0a1c13f827707220f143b6828b197e24f401485c712720ebc1d682e305560abc2078395047e03f42fa96570a1659b42574395881e32fc014893905c6171c1c88751089e1dc49cb85f52cae130c31b966d19de0354057850d020215fc32d8ca11202573c374428baf560a1413b83910b760a2c7e99797081e0e546b486290ca15e5e1e297ab07125e5c13b882107295e5e155989a8517050c13b83c50516113c3b8839485170e441428277057200b4244828a935b16ec4d657959572382c145579383ce153ab26cfa91f6a14028e9c52123a557a64c59483168a552c4f2549988fa2d921cac3c50722050cb268394a75f1dc422281f2851712fc283427b82a209ec14595e890bf44fc42f4b3d967a2d629d1ca2d0d8228ca739c51b22d50e46739836d0ea20e44bd5827728124e8633d87432d0244528f2c79f293139ce8f297aa99eb445498e410d821a451a679c0351a21137673d84dd1ce533c667a8cf309ee13ac2788cf099f74e8c9d093af19f5405633a8fdd9fba40540164cffa67a38ea67accf319ea13b42728cfe99eb33d42798f749a0300a42564cfd842a421a679ccf319fa139c2748d0099fb33f42778f8caf0f2c942c68afcaef3113c7478448aeef14ac2884f33aeee331a1c7c9890d8225fa1b8c371071d3cb6317854e8d373cb47994699aef21a6434d8f42aef33b3c34b8edaaeef3b3c26e8ed2801b) (q (ReplayFast.packedGroup 6 0x24d60aa875b2a0a11e4002875f0eaa2aac51e491b82465d1c47b49138eee54143af846d0cf21d5453795a71d3510260aa90212a0a11e42048aab2e3d23f681095ff2a09226e47e816b02aa4084a82875f08da11e43aa889b1b6252ea44dca4f1486226c48948fd82d6246c0aa950508fa571c522909302465d1c47e491b946e0554a8294bb08f2048c54a97471269244e74d8a4a921b0b2cb62489b8042293c8238a4a8ebb29442ff8f0714c110461f895c282d70184c2a921702d601840aa83bb08224a5c36f956b27e22df20b5c06130aa05aa1c2c6fd2a1a4d5c8ee416b80c242fc0aa806115a605ac0308021252e1b7c1c2875d12c23a24489475d975a246a1c2c92f175a249a0b5c16b00c23f5c588416b86ba01843cc83bb08224c4c2238215199608fa030c155242e01841c2902102d6180c4c08b1d242e2d044ca8b850b1a359c1e6907719f2260a0b5d217168226040b58b850b1a630432d416b8eba1d54be18b8080c305548c38385121a4084030816b0c06259457f95c91d2e58cc2b692be82d701840b5834f2f8105ae0309021230e05ac1e68a1d230e4084030816b070a485c4f1416b8042180c0b5893280c340848c3802100c229ac301896515fe269c50a40619ad20f3444d8060934f4b7cba38cdb291d01864d391870c0635a44869021070a27e41e68a91171628c44f395d119f214340304a91a60211b4ad192df0466447a4fccb4704d6283a4d3d1870c0635a41e6890d20420e143a7802115222a3452f858d00fe16ec9de8ef3134e0f341a795ef057e1b7ca4791150daa02a49fc8d08934f269c4fc91150b1a1c5436f97692ba1278e15283c71b862b1488f4983ab46447a486c9cb230e408448689e306ba180c4b28b0b25d22bfa486d021230e278c1ae8603161605ac974898304d65f0c5a3416b923e256c486826b011a05ac6aa4b0b879a613c48f49e386ba008430189332b92297a4e5c3bb1c8526561ae95c893070d741c289112f8641dc8c6438582aa0e1244dc34f2a5d0e161c2921711364084b13489b91360e1490b930913c633545ae489b870a008490b9309150d0e160aa89cb11360d3c4c183cd0eb60e149749616870b0e144e5889b069e260c2ff8603132a2c161e6834f25d12656b948e4d02ee341c83b95f11a122c1406a8fa1099617da2c5c4792b26198c2c5489b932a226a50ec2a52d35272e44d8983079a28741a792172612272c97493090cf2587c7f28b0a943b59dc984826b2935226e1c28983079a008490b889b1512540435f92e914e2299c1a7847d2b7e287244dc021070a260c1e6889b261200843ad94532b1e4ddc19994c10e361b842bf96332c0d4dde010875b25d2514a596c6650dc21a7a44dca7514a629aa1c2d2170eb6260c1e6835d25d20e140ca8155004251321c2c98302aa53c4b4c83cd06ba4ba40aa92172f8651bc0bb96ed070a5c2c9bb91d519b606621c2c75b06e609ac344889b070a174c596847916095a664c1815529e20f34984967704d6390ca4d54f180421d6c4c183cd06ba4ba4a2980212f864c24a784983ad3205544c156998042517e0aa969893070084810945e9237260c744891aa407480c494481d8e222072b4cd021126528764d18a6725fe27d24cad84f204252ec50e812d132959ee99394bb1255517e64f94ba8cf319fca2f41a58b7a0692130c67904c13dbe33d8f6e850f19ec1434ea18b7e3a829abc57326ad068e04281a29d1b16ec746406180c2496a67cccf930692c461e68b10a28b00848a247b189aa1ec2060c633018109861bd8260a8573a5ca1555af8cda56ba4cbc9972a9d36ce0268db2acd35a64b3d96689243072c490429981c60a62a95c6292a5649d2a26d021289a2d72b40c1f702225c425becb7d175a2ceaac7d58f14cd264616d98ab1032264400d801f0c7e2d643a2950f24952d6614b8dbb0a49277e4ef953316b119069bb86411fa603bc89055ff88fa29d2af4c2db2422545c380800cab1f294c53855278a1a480250ad84f142929be532847d14dd526e50a8a531439517e23e8479161551364f18cd5150d508e1a684070891504e2de946aa23705ec2e396568b17162c88d93ed8dbe5da29f1c5bb27d9386e14e8e1a9dd319bc36d8ee92ef5407e069901ea7430dd482d5223877a08dc22744a5877a08dc9114491894a1244b9253978c62006c0a9926ca6e318c4ac7520f82ee064a8c6d20f0c52447e2dd81772cad43fe2dd9255242a200cb408158a07705dc0cb4fe98cde1a4c25284912e4512ae20884aa9f933fecb054f998f3246da24ec49d09164a127c0c2e123e534f609694ba81ef03dc1834cd5825a5c6265fc60314b529463018a50992714749c4862b052e38ec2bd80d11f312aee16d8cd490c321848c64819b156014463c480784360352379c51d271238ec5fe856f21850b7616e8a5888435dec92482e301a64cf21e5d2ef0a150ede3b193f10fd50e36379962a86df02ec0f783e30f190db647693430db10bf62f88502827f526c243813e8537145c06a41e587d207943c7428b9a265892142c62d036e0a6a13bc7050e0603520d7c04f05f906b628e862b2fbe188c3a187832711056e4f0822b15d1052e07f85a8804300841b68751076e57fa0a1c47b0ba10456360973c80430f2c3a8811506de60ac13b82852812050c01091148287) (ReplayFast.packedGroup 6 0x4ba488f52798ce649e4982d54d0059358e315851d1ac54ba63a78629102d4b0e36786d12ddd3f662da937f0cb6182c2368fd8a4cb499492452ab94d6476a950c4a30d254a5e31d865aa0a34c149cc866d0e960a949ae905108b247ea90dc68d0d1e015ca045209803a009c055815f2621475e24784a3019546b6916854c965f19ec5978156a33320a4392518d8a1a1b6a8b9cb61025a27928a9c19f22a5452650d812d132544be3a3837706f248542f1884502b10b5e1ba8353274e482c92582db0132106480d82d6a20b0dd490598572496105c80d95e906a2544280dc67b036a445464c809f18f13f960d08a7c9ee7330cb2f84a719de169c7b94fd786f24e024b5c09d2645242648494ab12d53ee640190cc99ff103c06880cf00421c247dc834f10425ed41089741115a1b5467f85251006179a7dcc0d1019e1c249ce8525005619ec1c44f018ee22084a6d844a9de718c40a994d330593a7628b87e29d2f054c24d982c9c9b0ddc14e8253246e4a8270dc15329f911ae33a84c90a3612342354d698d6e35a26f4ca8f0d662a2a5c2c07f054a631c6e1835b1709377611b89ce9ad316447494d679306246a6aac375241534f633d91729a1f2d2c23e8b66970b19d45c24cef99de5d345924cf9a43a147451b4cd58eb6514c8819606999709ac4f14b8b80a60a425c2c2a50e021aaa5becd7326252d7628b939c854f05dc88193c1054e509a1ecc2e707b12d1e24d925a968305dcba38139028a00b468684bf0bed2cee1bb8d0e96571b7c8ee4b1186ea386a585c7010dad2bce1b18fb930c121dec31887695d70b644f84ae58b8e466256cc5c500592b260bb84c5220652fc2e19741283a49620b7c2a502de130464c8a1c958b027c9cb4a9580625f62364c3190d912a463a39408908b54b44224a87a0364aac21a4a71803606dc09c962494df1b443944a6dab6a2594535c48d0a361f8a532c67d0dad298e256976b2cd529863cb920894a318cc050948c949f18cc050948a94970b64b554a49852209448a44a45967a3dc251ec743222a06dcbef4a37aede1b52515c51b005926d68519096835b06b44da49c5836a3dda4dac9c50e8626d20d6c633035a486c4e24a1599d221846bd41ad837206b24fcd6b50a3609ea4f8c62d27ee590a4f3c51b090e19ecb2749718bfe25c22d0c5a12019277e052948f0c66277cb9549e3a6321a1228ac5bd0a2919260da813903e11456324851493bf08e411880a5069e523c97b82d501aa145cb5a96cb0b324c7c9fd958693bb4fec36b82e10059273e0a2966a938f19f433d800b250a271c02a93ee938f19f433d87450c660f9c00586d30a9d271628e943e85371b5c36a82df053526d6319851d2712510c0dc96452ce5269e98381c88dd31d6c374499fa1263a74bb245139086144a4b2c9652509266613582ee883b0b6c63c80a3013a0a1c8df93212a2e107413b85170db126561b2826303c91c7e16d82872d76482c1f5871f1e01260e28e862b0b864cbc888921d0436260c2a6809d01aa20a48d649838e3a46b4864497d814612b24b2c2e1264125862d9915a92bf1bb464a494788da541248dc62b0a3a579c39f873d0c3e47bc9c4821b0de220a48649544922f147414b95ab0e8659a2482c46d24b523f68aa97cc88135bf4002c02102d6485c0028a632df605544e3953316561d7c3b187550c062cec4af8f070811226e3cb92c2870b143416586da82d700840b585bb070a001490b88fd02aa52ec8108123123624141158ff908620fc41998cd71136245c183830101160b643b1860323fa496c58e819f0912014401680cb2331245e48b8a2b312a608a44dd3d312fa60d492d889b155a01d4897490582aa1d8c3af86030eaa24144de8f0713b9246e09185bb130205dcc1a982324ea496cb2b8459042a086cb6791050096476a489cddd0e2923f60b58155000a485c3b1892b0c06226c52b416ba42e05ac002838511fa1d6c0aa89471226246ca5d812304563fe41f88cd713be5994ba381949237267c48d91d70859251e002921702aa53bc4e7491b933e29b4b328a82922740845ae8d3d150d23f60aa9217000a59ea1c2c0210709226ec1a85bb2e8e3bcc25f813d23b50e1690b800502d623f444d815514924084a5d8aeb0246495493a8771070a4fc457248fd82d6485c00289469137008490b816b000a26d456c953314911d760aa94ba800b0084002889b02aa2b240aa875f0ec61d54532875d124d226e010800502aa541444d88fd2976048c096895d0ec6180cba38af291fb53bc530489b93322714aed94ba8813053c57f41e5a41655bc9fa4005804210240aa950508da226c002841b06ea46bc92d877103c9226e44d8155309e0014204841b0eee0dd4a8286792416055448d94ba91370014204815502d6541423e8a450836055466b8a711c0e0ccc19c93f513e11026002837502aa10244b090210ebe1d545058a8c8813055447e8155204252eca82812311350016489840902aa541423c800512c30554564400582d6485c3ad800502aa52ec09193c312c255cc0aa87632e8e1faa4b0d49702aa1d8c6f487ea9227244c20449358cea51aa489c1552a0a52ec236812324b6048c0aa95052042226e33c9747193d102690b816b113610240aa8913126a54143af846d2b4655ccad18755134229e492d81233191))) (q (ReplayFast.packedGroup 6 0x28cc3f6871898a7008479a8c53011a26944cc921713c1314e5a5863b2c6e2cda413c7430c3e382214dc29b1c45147e17687ec85373bb4aa783751e224ff446686d10da60eec16f9893080a3fc41ea829b2f5e111c98581df263a147c24e8ca11d46209c3bc8eab1e160bb46bc48279d5e3c3c1768d7c8a3f3d6c78a8f57104e3ca214dd54f036a23341708375036243cc28f802d0ae20b7c1ad905728de1b4462986d305361114b438eed0ee20f1c2028ff1242e39cc028804b266207da739c3bb2c5a4c747394eed98a61dc446682e13126553c71181b529423bb42228ef7232a324a776c8cd05c2553c71181b529425a1c629876f0da60eec1ba83c728de0b7c2028ff12f5e111c985931d2812592c52882891ce759346618d949c470dd41dd8405075a314c3b788cd0da60dd4aa7963729913716155962298a7233436883bb05be553c202844b08924c2c1ad87e91b8a0eec202844b2a9e0f540f0877518ae314c6278c4718aa1c344134dc5880a0eec225954f0892083c87985210ae2233416f835b0fd2544a413c31d0ace431c3bc88269a83371465bc23901a92c9e05c868e910304144404919805a44a448c4b25acd602848bc854e95775a0c4c54aa3a7924e4a4f8c75b13e1296e3a687991f4927c67e49452934f2aec0108a5b134e2a8c87d89f1164e270690b814e934f27c4593814f242e27c459389a71382577412895e1036a0dd40a7828916331d34a9e49f1abb2408459249a7934e2aecaec8b25039627c40028263160f3e5c3af4abbabb2055459249f193e22c6433795bb2bb22c94a998b06955b19bca43874d122e0b6c90882971ce64c848df914f2496545c7ce893493e3576433f814f164a5bec59348198cde009416d8693157609c440c49a78042296a4a3c263242d233e1e095828e4b44ec52e428596522b541fb8aa4846b0b6c8be41798696530c0bc8525232a485c2ba80571dd21ca4a6a92a92f3e233a0bcc34b02f21ca4366868f0d1a015ca61828482f3485c0bc823527fa530cab0921702f21c948e888cf85560ec432593d08e4b485c0bc8615046a4ff4a61952923f5137626e8cb68c971d1484788ac82f319bc0bc868e893b25c44c54179893a530c2ba91fb21e20adc0bc88ce893b530c33791950dae015c7b292a880d75d0c03543cb8e92094c08e94a0869715a48ca933d242e015c22d866f050b1d3490342358f2e1e443768573232a1c94393933d0c965012117c1f703e60444bf640cf82aa033a10ed4e72a09034613180ba819f16ec4a3934a8177055498640b981a202e42cf8a511a82324a05cc21d1926014c02780cf04a2034416f80b90f3e02ec0f788eb0362371497786ef0e4902ee3cf823104724c4205cc21d1926014c02780cf05be012402b80d101721dc405d834b1a2502e606782df043a324c029804f01a20a1406782df01a202e411a9235045e16748cc40b9843a033c24e837505be324c024805701a25b0405c83e90697083c1e540b9843a324c027805301a20d2c05c90f90ee25b9224ec0cf05be08746498053009e0344142c0bb03de06c497796e506be4662067c21d192601249548fa3058e510c10e8c9300a6094417180cf018a1e7c02780bb077e091210ec0d104a246544d384f9050a0b7c24e821d25dd0a164d3983301a209448ca914d00ae5a94a2196ff0ee21e7c7d589f1050a29c4868972a934f03448ca8251134e127495492c30e51269e0688251232a45344758feb134e1bbc556877130f24b4a556d195229a19bc3a696c30515269e39287290ee21e7c0d7828b03e604e41098e2286970944475828a81a3094401080d105c6510c06280cf01a65cfc1a587710b52390464997cd288e006c4d38d1281a303442c1ce6f0191034616f946b00421d94128826319265f345c59447003e01242c187710c622ab40684cfba68646c439240d1a4ce5134737982900423bb406380d12332455c67d4eeda4ce513473798290042133467dccfb19863eecb2f8b1b141a2c848c78a5c8b07094401094471716499c6498049003e1d94be682df28d6098c77b8d13044a083c47583e519ae3ea492f86eb0dde4d0c77685830bd2330c7dd8b1324ee2ca292fc25111d6083c394925f055643947114fa99f52447498f86d50e864bd2a35c63328d643249cd81b11a26324aa35ca5114c23904649544d8da253faa21c25105c64aa4be84c9384a2008414846f38c56324c3794dcda4961d1414b490d8e6e24346e6542782463bb29fcc1b926c21d041f6518f84d6463a9fbd56505dd4f5e18387231d514ef664c9508a71326e4b7d8970a70317ac129484981d6205442482e50a4e5ce2940c3e125014dde82988350ac663749eb535d8a761dd257fc2d5060919e60a78b1d0cf22bfa974c1f725d207d2680c01b1a014cde99b8524a3135b04a6250bb818a462254dca9b0bc942760378e5a8e1315bc384486990d2113a740d0bb1239113e3b8844e9c97483484e83029c93392473d8e810e22392a982d8a51311391e21c8e47154140961418d6d069e40944dd8fd7057e2cec9825025853a1d343379471290e40929abd835097e43a2974c20f1c4541de7f9907725d14cbe2b78e3a95cb0de4572530580ea4c12991c3f107ee491c55f531988da098c3495311a5de4662984d7632e1e4972245d195242e3f1c24591faa5d3) (q (ReplayFast.packedGroup 6 0x34b46fb928d1bf1078614d81e1041236f414ecdbf251a34920f0ce611cbe115c2008e6880c70f341a4825b06b608dc06a857b0aee154c03987bd0ff61ee43e287b7108201a40c980030396109c116806303c60a6c0f08e611cbe398c6a184572eed0a6e73c8d4f00624a2c73e41e180b20c7473691f51a8d018e03987bd0ff6072c213822d079a0d2412d835b046e112c06a857b0aa61f0442687bb00d2064c0a2805900060d3c9d780ab0a4e0a6c0f080631b7e3ad46e0429b9cc639ac734870d0b2d096e0348237079a093610f819a83c3109c03987bd0ff608b43db9053209e38320e0c0e101ca395a001c237079a15cc879821f000601a40cd4003846e15cc879821b079a088422593af069e0d6c001821f046e0f346e18d0b055632f413182372d12072c1dd8427054a0784021824d0382112c3ce869304b633a47f9806e84b74f2c83d81ff02ee37b20e0c24d084e0eec0e5823703c2010c1d483a3032604e40a2825b27962f840e0425b877608dc1d48193028a04e41d18b9d038109361dd8237049a0ea40c98139028a09341d183a9046e0eec5fa81c189720702126c23707760a94131968908961e743498ff3213907867288cdf006a4f2c83d8def03fe0ea479041c1805a032cb58406186b62df424581c100c243cc26181e107763fcc1a7835d0092096c126834f009200741ae94ad0711096e030835b1c9e012488d81c921e60d3c1ae83bb0042057c88a824d0be61cfc3a39409053a0eac82190dd241101861a7835d00c107863a785bb1d2e393442241c187763fcc1a7835d009207042dd917503c243cc26185f3049b22bc2b9939c83c316ec1dd8049311e33fa0e0c3bb1fe63fc41a7835d004207840e08061881e05f403041e1a2825bec64f41c1a1e6130c2a9835b07763fcc11f802102ba01241a78ff106ba133c6c68d9b03820fc478091d3038a362c0f08d9f01d21f546c982e31f460ddc1d541e1838a362c199857f06262c046d385010e3627aa0e0c02107763fcc0ae90f30986366c2a9835b047e133c0248d9903c236d482b949d1b4636740e084572f12362c41b86090a2507861dd802102ba36347f8835d1b3e19648c3896f0bae1ce41c18a93151e520c54540f18cea54fa030c3bb009253ec4568e992c35012614d83c728de233416f82e12a9e10147f8804903620184078845d00de47c44f3800b25b503c602480610c66553c0da81cb05360eec1ba8f11078e51bc46682df05c2101421381e10892111c3b781df0a9a153c3848e0b01e1078602480610c660a6c1dd83750042233417084052c5a31548d989c728122c943a44061a8de624c1ba88cd05c20b7c1e38f1107760a6c024954f036a06c4202806104b6111c225876f084e3fc43b880d503c2072c1d696232fee0aac6748f2b1cb63ab401a91c483c307843848d6b0ad652b436a41e183c246540378b431ae24acc02284c30a09078682a81f700aa0e52030d54f009206d4b4381cb05360eec1ba8f11078e51bc01088cd05be0b841659893080a3fc411b823903ba077c0f0962329020184126845d0a022d0c037925509860c6cbe6851f0afa17cca8e85c5250915f6a8e9115146d147e01087091f623eb4b7b82c9194224c4199899912fd0c6e6b887091f623a7cafb831b0a5a35bc3bc8d7c86373c943bc8f4c849b0c6c2f684490ede147c12682af2b0235c42be84c315f9147e7a98d7b1e1a147c75645ed85663d4c67784c30a110c6e38485a70ad6133c2be831b05663d2c6bd92a51e8259b4674457d85560abc7a58d7b254a3c347a08ce901ba3442030c8cd05be553c024823700420784b438f111fe251bc14d83c73126055403087091f62169ca1592490bda1d8a030c15507763d4c1ba8049046e23347f8840528de0f1c1dd829b2a9e07740ef82df047252041d681550afa1b3c98e80608bdb3c644ba984f194115f692485ed0afa130c2f78d952d4233022f6c5ed2d42018218dc42701e33cac7b08d7b1e1a1f3c756406198a61ba47ac404986ea3c44a37829b07760f1c01088cd05be0b84c49954f080a03c422388210636184c03081550de6492436a82912f9a2e2c413802f009238247f186071e963d4c6d28f371eb233c42e993468de70eec223820f0de5314e7a5852b1af5184e20283bb01e2111caa7820f06ea3c44a3783c70c261bce5fe962d047d184e7f898931e220eec20280f1088e208418d8d2128de008414d83c7119a0b7c36a88ad104e3f0431b8fe31b8a35c485c82c886370a6c1dd8f11078e51bc46682df31260c6c36a88271c123f8c9e480ef21850c6e3848bfd218503c67888ff128de0a6c1dd83c70042233416f82e13126314c18d861301e21bcc70440f19e9203c46bc8dc52bee14ac7a887091f66169c9248f5f1e7e13fcbe68f5d19ce59fc7554dc5968a2d249b78b4a8c270dd41dd954f080a3a44a6590f30c26474a18dcc5306b60a6c1dd83751e220f1ca3788cd05be624caa7840502aa371474888af160243cc2bb94cb0c26430c078806105560ae476c8f3d19d23d847a0831b1af537160aa83bb1eb9314e1dd8dc506ea553c2028c532c5a435a379c29b07763c441e3946f0c56209c3794e23a29227da629c63706b60ccc14d83bb06ea3c441e3946f119a0b7c1659893080a3fc4225876f0ee2209c36a86df0e12430c078806118a6) (ReplayFast.packedGroup 6 0x4694394838706ea4bbc804812303623d9a309c57d145e147c5c6828b16e618ec2f68b7f04d6144436f86d907021434ad945ed9c825c32288c26b1f2e1dea145c2ff157e06e414594af145d0a2e17f8abf035a06e431682e50a222dfc90b8263286a0a2a288c34915da147c5c682ff157e09ac99185108a6b0c5c2be8a2f0a3e03245bf85352d222d822bec2ff05ae2afa29ac51f01922dfc59082ff157e17f423d80210a6a5afc5684535ad661742289c34905fe2afc57685130a09147e17f8cc9157d144e1f893a1130914462168225286a4da2282c42d0856089419988bd28fa54221d4c3a9085914061f8878f0f1a18dc36f865f08521c6227ac7710132495c66743aba0f2098c215915f06665d6a17fc2ff07e20084545907904c65ee4282435ba9e64cac45e42ff86922bb41ad89e50a220b2c7fc83d705fd0d6e1d58b8d09ea1e343c986370ee20d245768cd717120d6c0108a8b06ce0f5483c838304c6048ca768b450b1a4b8432f822503e207dc30c808b2d4214dc2e98b6089eb0eac5c68cd717121404288835b0dbe0d24576802115160d9c83c838304c6048ca768b450b1a2eb427a87190d9e0ccc347830716fe022c34085368a230084545836713ca42440cf81a116e651ec1c18b610246074431485bd0c7e1894bef846d0a1a14d45a24501859614040108a8b21f614161ad83492a822bb2280c2cb07562e3436f8cd717120f5c17f84f586b60084545907904c65aac1808b450666590217fc34915da0d6c0108a8b13ca41e4ab4826306660bfa1adc02106b513764a3907887570c5c83c834915da0fdc8af826307560ccc16582e7060228ba1d5c34921322bb21d4c225133d0e8e1a9989e804706fc01143959b62076a1c4c63b293e4fb43bd435b951641e4b59838886930d244c28237077a48644c2834917120d6c59083951ff62d821cac5fd022a0e2622e8b7e86b70d24252898486930d245178049157e008454583670702098c135921716fd0d261a483bd13090d260108a8b00922afc1b384ab070645cc4c2834f20ed0c6e0d09666862f008454542e390be33c214ec93f131651cc4a5425f954e41e4534425b9f5a065c0288fad09fe1514835906f0272052425388c728d1093630d97c8849315b43a941e19bd22a120e0c0212df62a340d3c755082501d6043918a80c7137403184e309b632d2031ce7109ea32c2001c35d06920d6c1e681c10566000c031857b03c2529c8b3406380c60d7426781a70382000c15c834f1eda01d4b9c9371242e129a03ac3cd03821db41ae8063099e000cadc82b900ea01bc34795af120d01d603181c106ba0f3426781a71ea60f3403180031e821364031835d079a133c0d382b30492000e03184cf057201d41ae834906b60f340d38003069e0c5a0e0c1c1079a0d7403184cf1e7a069e2b68ea880c708dc1e6835b06920d740318d6b0ada3ef42d6807f049a41fa031c1a700c6000c11b83cd069e0d6c1a4835d195a395c72a807f00ea0ae44d38e5b0e1a397412d831b05c6394a0d3c063079a097c0d381c119c1069e12f81a70112000c11b83cd069e0d6c1a4835d00fe01d415982b9134e0a740f0869506360b8c7918f3b1d9e3a940ff855501d240ba18dcfc500310a7603f82b900ea000c1e6834f06b60d2414e83178aee0b8c11091a885c715dc11b844b0ee203547fd821b275e07c40558139120e44b43f1429d9e763d043868f4284bf069c0318003079a0d6c1a4835d08ae096c12f829b89660a6c15982b90d323ab476c90ad1ec10a6e675869719d1097e1ae834906b60f3400181a704b612cc0319801107a40c412f865919ca196415982498572092212fcce31eaa0acc15c8ed326a23a9a12dc1e10d2a600441b88431f3607842bd855d08ae08dc9f9844b0ee21c048bb85110436149c9d78d1525650786457916327e5070611b83cd0aee093487941a780060f340e0406380060f340d3806303833d1432c8f4680c70f3411b81c100e61ef43fd84270396069c11681fb0f721f143db883500c65e241e685f11e7601a40e5928d0cb23604b818e2c834f0f3411b80031caa096c0d381e10af643ca0f0c237079a39720d3c3cd046e096c0e081a71ca615dc87941a780e61edc41a8237079a115c2008e5a80c7096c0348003046e0f341a7835b0326051403180b501c203640728e751a9202ac87985270aee15ec7388e7d08ae069cc728836834f100473d4063846e0f34034819304b6000c0e5835b00e61edc3dc88350f8a018c0f081a703c643cc7cd829b0aee395412f928d1cad097e6a28457080235320d3c1e100c601cc3dc87c50f6e000c11b81cb069e0d2417180190636097c0d3829c84bf384c9468d36834f0a6c3f780590406069c8fa83d5062e097c71f928d1a7d0c6e11b83cd1ca90b8e0f080730f6e414c11b825b000643cc2a9857705c638448278dbc85c70d3c1e68069046e064c0a2835b015601cc3db88411ca6149c0fec4570a21078603987bd0ff60f340e58427045a32ac0fd8daf00e61ef43fd81cb084e32ac03187b90f8a1edc41a8237079a01a40c9825b00060d6c0f190f31f3615dc6f881e11a6a34bc22b84011a65078601880910a5637ca031c0730f7a1fec3dc87c50f6e20d41e68069046e064c12d800303960d6c1a4842701aa15dc2bd806303fa078c0f08cab03fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x337470e45aba09e374225fc5ab007a14bc43b4149899e3b540868ed30b9a02cc357814922ea33646ab8ff5097e43a4427882d0f7a425c663818b1515213e60f86050ca600149c08ed68d5f04348ba86af0bba3b6476a85cd109e2ae428480211fbe17da55cc0b31072355c26784fb198e425c3de8a87905a25460aa8604909f050408686af091201548ed46af9daa3b4c28586590ca638e476b82152be661021d8c3b1303a25fa1d8c6b5157104360598951021a455cb6c9502821b04341d88ed1099e3b3422a85cd235e07b46ab803d0a5a11fc4158833106a1f04bc4909708d33b3c27e8cc687633b544a880b30ad216a42d6810d2b461494b828fb5003e11a42f08771099e15a476c850731a22d843578e390caa3b5cbc5821f07611abe0c58a86821b254405985dd205a1abc26784ff09123b644278fab0ad216b45b0810d2816085c2fa410d83f2331c1268e1d042a087c71c8dd101c204325b0c70b1d9e02cc06a882906123b6c34c85652b21213e35784ff198e133c4a880b3205a3b3c76a85df1da2213c76b856d0b5a307cbc4883f0f8243643918ec4909f19545908e3919b6355a3b3c84f0c091abe4a880b3205a169c2d4856f1db21d9c357869902aa02ba4a8c95123092d168278e1c95db41046e84951a73e3b544a8813d029a18bc2a284930bba14e47688aed2e6e3e9c7d9871d280d2c9626f8ed895db355c0598c1f198e2bb47678b2189c22bae22b855d26ea425a4a8c62f0166307c4a88e391daa4e7c7d68545092614e46638d571da200c45758ecf15db15ac9d94aeb89c2115c2ae937519a525468ba862f15d614e476a8ed115da177430f8ed719ba387430489510c0625dc68192e523112bb6868879f22312baeba78c1f15d64e14a624aeb8ad25e4c7e94a8780421dc40f4912b04823f4c0ae8213150e55ac7f74849835e0b1221eced91c723b3c2ab805f1d8a077c70e808503d61c4c575843d1d960814187884895d7307c3ba4abf809a079c8c883911fc12ab687c82c6951b0c942ba910888cf307c23384591da247ac76749eb80aa307cb1049e7848a4e0c3b6898893cb4e0c4c4498581be425404844e789ce3b62456c55b0ab23b6c94f8ed68f9327ac41546e58a5e1f2230bc02102b90f86010815e816727944568ed301663b345468cc722021edc41a9053108216ac76785f11daa3744372904f1d963874b148d910cb238e41e5ccdd0c0e186ca008ed0816722b476980b30aae3b3c2f883b1115a3b4c76a83cb198e0f8454540b3816626141e5c6170e8e012c1e585f708b2032a4c2c0b30c2e331c4c283a51ba126161f08e39130a1b947e587bd216d1b961f090ab1c710f8630b8985018e030c06290ef1aae425c3db9053079637448278e1d274a0f8494082390c8a53d21e5c3a50c2d02ce30b87450e8e26144568ed3018e031460f8ecb0dca355c55f8e3901ea443c6638ec5061e279c10282091c3a37442f88ecf212e1edc41a80672f121144768824d0796149c05949e7998e00c4041898501ae4312426ced30cb23b5230bc6171aae1b9676a80ef155a38e230bc617018e27940628abf1c72443c7628a8d198e3b544c288ad1da6425c96387c105d2213476191231db61b444f385551da1185e06389e5018a2afc71c910f1d8a2a34663808300b218dc4c288ad1da6035c293852b0a5e3b44766845b049a387430b8edb0ab60c4438890970f6e216442d86e70dca081480146178a4e27944568ed30a563b4430b8c1f26512afe76a8aad915a19647694a8d9daa22b476980f51517196471c4a2f8be23742059cec51d0602cc851803a93d720d42d549e7930a22b476980d71db2425c38990c093cb22b47698ed70cae38e407a80fb058d271e75887c68167331c0598e82930b22b47698ed5120f13c476c44db9da63b3c26d8ed8919b138c76c48c789ee3b62457d2c705d21b4476148ad81fe5cc242fcbd50ee92116359963c907b0554c274827ad7207d2410c1b9295d1f569dd96d700591f3e0db85cb2fbd08f61838301013e2baa090c23d1a56520488481208f3b0a0ca5b97512946241a3c2d485151d1bce0128aac87934a4c9224349845610c41e494b085ff0fc4145c19f248902be1a48aed0516279405782ff157e1ba67fc83f11aa918662e08c988c27048c9c74513833e52ba057c28b13ca28bc0578b6100422a2c8b9955b16fe0e56a2a931928f102be2898b7f2b6228bc2898b7f2ca619cc1ca9727051627945a280af011a00048748984872b0d24576828b13ca048c9318985168a4c240468b210b1208ac1ca451380422a2cb59851187020e1c39b8123120a1a1a1cad2ff08da0e52145c2ff157e144c1a48aed05162e2451783390a222dfc0108a8b2d662664215851f85960fc4abf45138a26147a2bec3f12641147e5a2851f08da15f228fc5130a3e2d142bec28b17120bfc55f8535052e406c6e645358a1a2172289c0210a262a2a28fc51116fe57cca0b451185162e241a482ff157e2bb40128a2f06721444bbd86df0a3e59045a2451f8a225dec36f82ff157e0094517828b17120d2457695ed050e1e843c295cd264215fca3f451185960bfc55f834915da0a2c5c48025145e0ce418bc66f27ed0a2e18b85350a3e2e341a482ff157e0a2c5b9863b0afa28bc30982cb05be02e490b8b7f04d614444cc86df0666) (q (ReplayFast.packedGroup 6 0x3b4c76a8ecf09b214fc76c84b30ae6087c5b0453f8bf215ccc04864716c23b62210c541016620e400793c50166150482a805108b658542574171a56e1082086c00f021a185c76a8cc708d2241c769410d899e23b422d800f1b2202cc76b810d1c3a1ec440585270a7214fc2a0804b1da6355c040803903a2037c92a8091095a1f1c96587e702e216aa086c4cf08b615c405987e51f6a185408685a91da504362bf84cf001e043492a804b09511f9626788ed0ae2116c00785270a7214fc2a08ed31aae037c2ac820b1ba2043408b925500964b2c256420b8106003c6c880b3020a082c81f93dd06121f94a4087c5278e38e2405ccc70c2e133c3d8853902191ec647686751f6a502cc654617899e02cc76a84f31da614e4b6c413f801e36440e881070f6e1ee43f787c50352003c6c881d10166081c1028ed71d9615cc89090f9027d17769f794c88ac3219c6e84467801e36440e681071daa119c8a58cc708d23b320fdc00f1b22041c0fd87f30352181c05990570ac23b6c76a8fab1d9a003c6c881070696452c32a87d71dae20d42f88ecf0aca4d4a2b0c32506623b1416e8eca88d3116c02584ff27b5119e0078d910cb23b4c1a580e10caa345c76b8ecd0be23eac767860709c243821a5c1fb001e36440838dd10696331c070905f1a2e1fcc76681a907c3181c7d5434b844a003c0cb8dd11b22041c7d68ecd22960bf689987d685bb039c8754247af1e591c8a541dd82aa1b2a0e7ced5031313ac76c4163806e334a0a4cb251da904fe761880b1d8904367698cc7007b13cc76a400f983e04340b184cf05ba0524766813f0312072c00785270a7a355c01e818b198e13f40c08ed91d9e374422981cf01221f1c3e190670fce4ddc69d904f1dae3b6c70e93fd0f064d720e7c16305ba133c0c481cb001e149c09f853d1aae0524766803d0316331c27e8ecf1daa04340c08dd1016a036c9a98e39107607747e58b448317425c06c919e801f0b7409f8569016616b40c48163099e3b640078e3903d2062c27e983b0be608545b0418b8ad202cc2d68c1f2709003e0a4810d02c60b7409f81890ad202cc2d6818b039e141c0c0800e839f355c0e584cf09fa3ed476a8cc70c0e425c32a87b71dae1fbc9998e1d03f66044517418b8e16062416e813f02923b340b18c1f03da60c40f381e305ca38e43ba87231c3a07ec76c871d1d8a021476d80e706224dcc3d88468831304fc16e80b3031214f466c418982c604340c48cc700fe185a0c4c163099e355c84b87b720a60624087811108cd062608696ad0042506209fced50312355c086813f0316043409f81810292058c28381891aae079c71c86550be23b5a0c5c10f004205820c4ced9021a04fc0c0814902c6141c6638ecd1da2115416e84cf2342425c06c852d03961edc963937b10820b9433f86811d06014c1238c931c723b0c0e782e90ac238747628edb042e46ea09fced102923b340b184cf1db23b5409f804d008e014c6ab8cc71d061a049bc413f9ba23b440a48ecd05ba058c267813f09fa3b3cbc4883710761f147e5904f1c3a06240e581dd03c638e46ab803d01b64efa0c4c163099e0b7427e8ecf2f1220ec7e5904f1c3a04347fb818b31d638e209fcdd11da2052476682dd02c6133c08680b3198e141c01b856b05fa0d2c3db9053209e38747fb94610336083c66e91c128ba4abc3cf84070b5a04fc0c4434b80e2331a17ec1491d9a00dc0b184cf039646846ab81e703c638e470e912519a5052616e8163099e043402a84ff09f2331c76782fd1ba205247688aeb2f12355c41d906b1f96078c5a24149998e3b3c76a814906950bf616e8055021a0bf429c834b88b60d2c25742fd9da2058c16e84ff198e043417e8e3901c213e42678ecf198e5e2441f87c100e50bf6087805507c10b760868ed31daa0bf476680550cb238e416e810f07c305fc1f042dd9ba23b5416e81631da60bf476686591c7217741e58ed7042a04340598ed90a12062c11f824500423fc40f381dd22f2355c70e910301be410449e83090d321abe2bd80d485bb058c76982fd1d9a3b5432c8e3905ba177626780bd016a156c2ab85550b02161c4568edb1d9e3b4476284fb198e43643df881b115e0cfc8508d5685bb0f2c76b821505fa3b3402a8ed302c602cc22c84fb0aee331c07280d50612410470e811103ba4704a2e82dd00590f2e76986531da90bf676a8ed3096611b47698163021a213471c821505fa37441e5818b3082072c0f381dd1aae38748ae91e3209d0f2e086816308da213471c82fd1ba23b4c66391010f6e414c42083cb16890bf617e8181821e011c0c083e088cf2d146e84163824604343b58ed50042514c661838306ca403a0a4c5450a72355c5908ed0821b119c76786af08b2177c2ee810d1da621dc66380e51daa05244278dd1120e02cc60f86590ca638e476b82152e02058c70e904f1f961ef484b91bd1aae3a0c0f393812ace08fa0b1c05503ba04448bd81628d5f21dc663810d1da63b544278dd11d9a568c88087b720a619643574877821a3b4c76a81491f9e2a2a427ced5021a3b4c2338ecf0be212ce3298ed688cf052476a810d1da6173405984d90b7612cc08786590ca638e476b8fcf042a2afc0bf8cc71aae08fc25f80310396054c7668467019627aa259c5bb096617da357ce39209e) (ReplayFast.packedGroup 6 0x1f84840883510665e347678fb50a4e11fc00a81bb2506077c54541bb86120f5416f82d11d8504fe0908ed70c3615cc05992d12055048604783ca821b331c0728066811f03346ab850d0166307c29e810d1dae048430a808f03964754663806701c603847628e3923665172047c1210c2a003c93a80b3019a355c0868ed70a7a15a476a850d1b22023c8ea906b2a8e331c0338ecd000a038c2e989d31d8a387c95f408f816603346ab810d1dae023c76a4121816603346ab810d1dae3b54bbe808f83be023a086c53d0c36086c1268029003e19ec0e480ab242209dc84340cd9daa003c6c880b30116033471c81d3037600f476b8569021a387430d821b1f56415c76685d30242374408291690a4e4132090c61b0bba40ac16f93fd25ba427a086c0cd1c7206ec76b800f1b22074c01e8ed50696087c06f87db08cd037e3fc81fa819b3b540078d91019a331c06c80df1d9e138484b810d1c3a074468b813f007a0f84766410d819a331c76a80df1d9e138484b87bd105a1ee43fe87b7106a14341628ed7001e364430d810d1f563b342e98453284218149e193ea821b143406682c51dae186c06f8215007a072c7ce97850bed037e28680cd058a3b5c10a80b30fd215cc6638ed5001e118406f8e1d0c36043401e81cb1f3a070c0e297850036047416f819914b20482086c21527fa17c413b8199053e434206fc46101b2003c6c881d11a2e16ac0868ecc819b3b540078d910166307c18f846106c63b342e980df09fa3ebc06681f91ba2082c70e82fd2759082e33a820f26160ffc58582df2e59037e18f83631d9a15c4045800f1b2202cc769803d0a5e072c0e88e1d041e3f04a408dd101be3b5c999861b10461944ad0928281bf037c2ac820a87ff23b4013801b023a40521b1c461001e364460f846909f6012c102803d11da4e3c0e8912d1c3a4b2c3368027023a3f7218fc00f06c63b34234831e86c73b3c76a83ff096637440078d910ba6134c25f836289673b540078d9101660614040804b1d9a496cc6a43ff9d9e3b540078d91099e0c7c2bf84691d9a3b642e983631ba20ffc76b978f150e20ea1ffc18521a23f043b693d507fb05544b743639d9e003c6c882250cbe5e447e6978e863f3b540078d911da600f40e581d11c3a3f04259944b0bed07e60c28ed5001e02cc04085ef00961dac2f28cc28377195476a40cd801e364476a80b3019a14e476685d30ae2170c0dd81f90b5d0b1666380d900cd07e60078ed5271e1d9491f8cc28377181c0078d910be2186c6e88e1d04063ffa0c5c0b30a7a062c27e8cc701c62124762418b8a7a03362b885a880cf3b54768806700eb194c76940679daa003c6c88cc7006602cc2b480670b52133c03687b720a62164bc88dd10ad202cc2d68ed500ea023e32a8e3880eb1c2c059910906121bc476d85670dce1de45568eca80cf15a40078d91006602cc60f85270a7a14ec29c8d571d9a13b4036818b0f6e072c0e981d1103e414c71c8e1d2f225204a2e8dd10612109c8d9978123a23b1476583d5115e08341ff87791db500f604782c7011e331c769803d011e06ec1728cc709ce019c02b800f1b2203340838e1d020a3744004810307fa3b4c06f80390166062c84b85270a561eec768845b245a09341288ed71d86156432b8e39151a383c76d8ecb041a01d2047c06707fa3b4c76c82b91d8a1c4c04789a709e23b52047c07f0ed605544c44067801e364406681051ba2040c27383fd1da6022c0598e83058a012c03382e52ec20bb4762831f06c607e4a01806080cf0b140078d91019a04146e8801309ce3b4c06f8039011e1f1c833806703f3538c76a81851515019e26784fb00cd06ee9ff8cc680cf019c76740cd89ce3b4c0078d9100723b5429f845b0dca0334663818b212e149c3dc9035026617340dd82c500ae142425441bb801e364401c8ed309ce3b5429f86e5019a331c84b87b9206a04c41bf81330b9a1edc3f7886b05ca062c293845b0ae23ed416291070d160b1c303800f1b2202ccb8980d503f247ec99d81bb1c39033676984e71daa14fc37283fd001e012c06684fb11da269c102938f225a4e6476c82b90e263b12102c45b27b23ed2066ced309ce3b5429f800f1b2200e425d85270aae04cc3eb87ef0966116c0078d91049a602470e860720fa4cec71c8205019a3b2a2abced301be0ff429f84e708b63b3c2ab84bb0b9a149c76a80b30cb2194c2c68e391dae1fa410a824d0612279c70e818515d912ee7698ecf0aae139c76a853f0dca037c0078d91007202cc04889850f8e419c32c86531c723b5c25d87e91db21c4c34c83251d891b9626c810d1d9d14fe76a8ed301be003c6c880391da214ac04887c70fb604cc48384e7001e364401c8ed31daa3b44295853f198e012c2e6808b23d63b3c22c84fb09521dac96d946c8a7f13cc0c544e79da63b342738ed31d9a003c6c88ed522ba1f1c3ed80df0ba6452c00986e487fb3b4c06f800f1b2200e476a853f1d9a13942e9915d0dca1f1c00983fc8a7f3b543858ed3001e364401c853f1da214ac2aa8907130914fe76a8ed309663b54769853f1515185e2f881968a7f14fc086845901661fa42d58cc709f65ccc47645ab801e364401c90970316149c7da824d0c0e04fc70e453f9da61c2c76a8ecf0aae003c6c8803909b226142958ed10a4e))) (q (ReplayFast.packedGroup 6 0x50ec058821b1aae196470e82f91da6073468b906f1d9901160048edb015a3b2c76a8ed7044a0054768800f1b2202cc053805b008a0c3c8938ec528760ae410d821f1d0638740cb8107039a21347d68ed91d9a1a0422a914b27d620cc3f0405b9dae017c767805b145d029e76b857b1daa08940078d9101d2036c0738ed31aae3b141898721043e3b6415c819704b63a0c34993491d9a4afc34084350ba625a2022ced700123b6c2bd80ad1d9607fc76a80151da202240078d9101661f343e9885b0f8a206c3fb80b11aae011406f81cb039a029c70e82e50436035419290591d89037e0ff80151da202243e687c510b61fdc0588d5720da20bc16e86591d8a3b4c64d84ff1db2037c76640b183fe003c6c881d3011e478416e822d05ca3b1421380b6801302b476581ff1dae089400a8ed10112003c6c886df063a002476680b11aae00e406d81d3011e04d40668cc71f5a065c2f88ecf00be115c83491f505361fdc16e8ec4819b01640664135801e36440588d5701b602b4765831d03fe3b5476b80151da2022409a8cc700b213848368ecf20be28ba09ac4cf001e00247668ed51dae0894059804b010204860cb85f1164a3b3a058c0091d9a3b5476b8225016602c42678121198e02a4769856d27bd048605984f309c23b4c7678545205902c60568ecb063a07fc00a8ed10112003c6c880b1198e016401980e1019b409c66940b180123b3476a8ed701661964769856d0a8a13fc2d44009815a3b2c18e81ff1daa00547688089001e364423685d30162331c066805b0012017c6e88ecf021a355c0e781210a4e14a48ea8ed327aa13f44624121802a3b4422a800f1b22010423f882b106221043ee850f0266181c0e581cd29923872086c52d22d1033676a8189002a3b440448ed5015a3b2c0ff831d0162331c0078d910ba611b476b80cd01d2036c0738ed31aae3b1476c80df105620d46628ecf09fa0ae42a38e830d2617a4c6940df802a3b4422a800f1b22174c02093eb08fe1a0429381af1d05033600a8ed1011207fc18e80b1198e11540078d910ba6010483687cd23ea1f6c41790730fee11fc293852d1aae01148ea973903960b9416e914b1d8a004495984651d8502c602c84ed01c2409c0b140ad9dae02cc0568f9b1db502b676b8221016621342b6910b002a1b7c36c40a99daa003c26784d92692185c767408f801e36440e9803c80cf02cc389870d1d8a3adc76d4015801e03346ab8067008a02b400a8ecd0a8213ec10240158152072c05684610ae2023c70e80151dae081c0078d91020e03346ab8ed522961f5c3f781a90c0e02c429240a9819a355c0338045002a3b5c76a80b3015202c629e8074815b03346ab8067008a3b540078d9101663b3c05680a90a4e14f42a08ed302423b32056c0151dae3b54767800f1b22023c70e8107019a355c0e5824708423b32033c0151dae03346ab8ed50a1a02cc60f8cc700ce043407180e11da63b1471c85690a7a062c0d78ecf09c202b40f587230b5902b60078d9120d6001476685d30ece5e3a00ac00f1b22023c70e8107019a355c76a80b3015a149c29e85411da63b3400a80a501be331c88080e50f721f643fe81cd2efe38e47678215016208fa06fc0ad019a355c00a80a5001e364476a85411d9a174c020853d1da61394293808f1c3a041c06f8e83026a452c3f088331db21a042424135801e36440e68e39042a003c6c881cd1c723a0c76a8ecd0ba623640598ed90d264724340815516b5037e05680cd1aae0054052800f1b223b542a08ecd0a7a3b4c272808f1c3a02cc83a8ec51db21c4c06f81cd1c721fa410a823f1e5e390c03f89a681bf3b140668d57015a14f47698ed90e260054052800f1b223b542a08ecd0ba6236405980df13a238e47218f2f0fd100560078d911daa03346ab80ad0a823b342e980410a7a3b4c27288d90a4e023c70e8107016604d405381cb2296037c3eb87df0fc21f7471c90810fde206c41987bd0fd2121423f9101061219fc00a8cc703760ae46498ec51d863b6407582cd0e2610b41a041bb801e03346ab80ad0a82236476680b31b22023c70e81070a4e14f47698135014e072c76a914b008213942e987e11066121474186811db104d60078d911daa174c02084e5008a013c6638e8322021ee43fe90352efe121409a8ecf04d62454058c5f1033102b62b9800f1b22023c70e8107019a355c76a80b303763b340e180ad01565ce40e5801f198e452c68b85250fae02c430391608387003c6c881bb1d9a01042b9808f1c3a041c04280cd1aae3b5405982e50386007c022804f0a4a331c741860700b213b48708e390fd20c2416a8ec304960b3c40887bb0f52440403684531da6062c76741c383763b340078d91011e387408380cd1aae3b5405980a90396452c3eb80df1c7207ac0e140df801e364476a808f1c3a041c8a587db0cb23b4c06f821f0695070e0e58e1d001e02cc0f887e905aa3b0c8c18ecb1f361b5c8d38f76837703342108d56827f46fc1f641218f925dfa047c0cd1aae3b54059808f1da6048476b85730c36086c06a933f06123b34272813f03964f9c0e2801b023a02a4053920b0a4e0b947cd83231db63b142ad881c827f023c7698ed5019a355c0908ed70ae6186c99f8ecd09ca003c6c885d30082086c05980d5027e3744082914b0fae) (q (ReplayFast.packedGroup 6 0x81e3a785bb08d624d2102c3bb054a26ea101c41b06ea57f48e795e083f71dc457941f984d657920f1c74d0cde2c9c9b085ec820b041440c41e192da53b4236812324dd077e5d581cf98ee135c63541cd82aa0ec405741c381b24a1c9d540cd82aa61fa058c277202502b601080ab83c202b406681df126202ac495852703860732056c1e1015a02c449540ad83c607840e7892f208e24b405693f11261078e0f180ad815a073e0e781fa83bf4d9c0f041cf839e3c648c341cf839e077a0f0c1e1125602ac0fd41e183c257640f1c155126107860f0892f1266078c49686e103f2248cb1e9615121d07eeaec893083f324cc0f1892d0eae3fc43af893083c724cc0f189231fe2408449841e3aea2243c0f0892f1fa258f20f0c93303c624cc0f092611249078e3b28931015624ac0f194eb1e31078e3b2915083c31d9449840b181564d9c49840ab815602c449740ab83c224cc3ad81f903c6249c055943122ea582a058c1e1016224ca0f0d31b125e408435a81e083f307e44978d1f28bd07e698d8f11126507ae98385bd0c7e02ccbef41e39262622c49886bf03c6294c49441e38b761bf40f187711c8a1434920885c83c7248c3c683f11ff246dc47c41e1a07224b20efd21705060554493858d11f2485c131890f0e2a552c36f82cb2ef5073e0e786312aae24920e7c4cf13e257e20e6c9252bf256c490141c3924e533449687550ebe1b1435c86bf124a24b4a66892a837b27dc50d8e2328a906ee349868d0ce247ea0d7c02114b906b6b8b868e832f19c4348418592c65ff448540238046170cb514023922e06140d6876f00460b840cb805127765f7c0df83e51231065e315851d004659142a6818b85be43220c4c6991a3906160c28022812f1dd43a083e6804718ac28e8dcb1922329436d86d9004606f43a186f11052432430f80971545061628e862b0eea18ac39f963f0c3e06140c493c8830b1cfc315861f2c7e06140c4c59b0b461f2ca1d8726830b1cfca1f89170c56432c861416b97e2304c32c8c1482a312847dc4149a282554a09ad349045d048630e8f9c821b0a0c40c41058cde0a5c13e828f315a148c01640e982aa037cb46876281cb17fc8c340df81be0394002826302aa03a49868a8281d3037c0728005050603a4a7589a681d303944d180df14ce27d4046800521a6055426785890b4e3612072cffb125d0346068800481bf461c8ba8cbe819b02c449740b3809a04440f1815881631d944989047034e24b2055c9292bb251444988155015502b63b2892e81571d8c49840a984c6023a053d6b50a3627e41c58a4b10f5023e31980a5104e5aaa03ac7550d3d019e54481e080b70a7ca6e4045804e2a02004c0092f3a5d2a020cf59007b3d4c32c8e5a802b080c8a3400f818a0c9486a4009808a3b4c76a8ed909e200f402084fb08b2002471c804b008a005400780671dae5c042f5805b24ea12a489691ef0c565d4499c854c80cf3b54022807480b700f402084fb08b2011476980091c7208542bb97010ca2411c03389a680833b540228ed3002a3b440078d911d9a010422a84e50a52174c23f8831105a254476c4045807a13f42b580091c72003c60f80451f66012c7d6818500b644b442a86ab0ce63f74be3821527ca446202dd38f223901160048e39008a016c7e08dd080b701140078d911daa3b342e980151da21154020803d09fa15ac0048e3901663b647df84eb00b6355c296847f105620c482987dd2f224eb476b8e1d042a47b4b6c91190f3e508cc6d854e80b7475446c8155161101160078d911daa3b342e980151da21154020803d09fa002471c80b3039601140c28dd122ae041429381330fc220cc76c84eb08fd011600793d51b223b5476685d3007a13f400a8ed1016602049a492a3129e007c6ab815109d646c429689290ed6572c4ae896f12d25ad4c278dc6807b002471c800f1b22011402d803d011e06147d68ecd1daa4f542e98ed90ed60ff2047cecf198e23340078d910066005476890e71d9d00f626d805b001238e40e5803d1aae07ac7698045183e023c07280eb198e3b148d99088811f00547688ecf2f1220fc3e0805b001238e40e5803d1aae07ac0ef8ed3008a003c6c880b32de2331c3da9089011e149c055834f0879023e0048e39008a00547688ecf2f12016c0e5803d1aae419c42588371086077c70e8ed30422157477385971dae019e0338ed880b7011476780091c720054768800f1b22016c7698fc1198e3ccc01980e51a21016e0048e39008a00547688ecf08ae003c6c880b31f82331c0198ed5164213846ab97891a3641ac41d87fd1d9a20b4bbf85d30a4e1814aa3816a808b374400a8ed11d9e01140a49788808b003c6c8883b1f966192004ced50caa089400a8ed1001e364476b80090aba15547678ed300b60114663803319a61edc82985f10ac101161128ed7002a3b44004855d1d9e1554769800f09fa011476685f1001e364476a85d3044a00547688dd1032e04149a4810d1aad016e76a800f118e331c02281891d99011630b8fac80133b5476b82250012231c66380451da6023c0548d56808b3b5400488c7198e3b5c112800f008a3b340908fac808b073c004c0091db602b476581ff1daa3b5c00a8ed10112003c6c880b3008a331c01980e119a603343dc87bd061e449c3e287fb1d8a) (ReplayFast.packedGroup 6 0x5a8492d813b00ae479c0208c98827701d492d85bb2d421d3c09d804102af126cb10413b9416528c03a85bb0e9e58841dd834f291e025402888690bcd01f66778e7a80eb008498e867d0cf601f409d833302ae00b42dd805500a605340a98d2900ea001448084311295055e010931d0cfa19ec03e834f027716ec3a790e92c42054c09d407d82f64c742dd85f502820054bd88577004201f432583231d1a0d448d1413b90063c4c973815880fb05ec1bc931d07c20de42dd85e1263a34a4ad1817b2f623ed42fa857724b6009c01493e302ae04ec36c816b0442442c03e94b904c614ea0b5c17b06f20ecc1d6908b056a0c1c0f6850a82775074367908b060101d671591ae80c301843b7817b2f6213e42e391030bea00545728075074604ec9b5985719e904ee39e93fd146d01d67e380610e9e443439e875102f65ec427c80270b8e440c020801515ca17d410d83792f9a01d447586d704e21e2484340758ede0ecc1d6974705420ac4b7287510e961d3c120816b039a0edc740406182f6171c00a8ae50bea086c030927524aa4ae488d87710836080c3c6406182f6171c00a8ae51f8e006c01397b109f214ac03080410bea086c1bc846d221a01d48a2974704c600848458343048225ac05592d309e501d600d8027005228a4331817b0b8e440c572852b043618dc01097472bb2090403a81cd027606fca8296de837f363c4849326827709048a089011b1d01d60bd8ae50b8e43c495e87290586595c36f8293037e01d4480829c80eb055403a938b130d018627d97b08083010400a97ad15ca171c0bd85f50436006c01397b10a5613e427d86fb2506186c030840d01aa04ec249868b0e9a5b4a249c027221a5f3404e93c8827743cca5c406182f60de48464041802a2b942e3817b0bea086c3a792752572265c88d4015895205ecbd884fb0036009c29585c70bea133c09d811106f20104010815d0e9e124c2ef84992f9a422c11080612bb200543ba924b0f0e1e8489a897b1c9500560bd83792116088408183bb09561034b69911301aa1b4c06b8e47195a383400a8db880c3010409d802104c6018437d853b88a60d3683c80aa80c304ec1bc817b0b8e0104010815d0bbe1d3c2fa95d9211624040aa9021129a1e1c3ba404180420184254817b2f6213ec27c801b004e14ac2e391030bea04ec0ae84930932001402095d9120101061dd8ff1044a05ec1bc83ad00820884a5c834d03990186254817b2f6213ec27c801b0b8e440c2fa813b024600a4236802102ba124c24c85df0a760eec49c8061059114ee0bd801b004e14ac29d8221000a5764a5c83330686061474082f5123914ee3a782412da6198c0bd800500360de41d9864b2bb20a842ab8d7314c2040404587750f06392429d4557800a25fc002894b131651cc229868731563a02254c13b06f200840ae85df141643fa1c7c38f015904ee013802921d204ec7f38d0109524e64a5144a98036009c2ab413b86f258bc7e3817b004e006c9e0855b2f62400427d84f90b8e62342fa8561005243a409d81232f9a639c156946525be0a841728527044243bc50a85711abe15a44c184a88ae30e1c033455b877e156a2b0c3bf0ac115a63c48c948ac3098c2adc37902f60eb47eb8029003624e401397b119a215dc35282212ca2035407d82c88aaf1d348eb868b2811151e336838c8a7f0554a5d80aa8a772bbca5889e88a5f3bbca17805b0e0a35ca295c4c30a535ec456c85f68a2b455c2fc450f97961dd2284c2150d5d13fea25921529f2178a279d07908a512b62568051060d13c605584e7a126114a02ec05d300505860b097f089cb43e49a744db804203a226bd87113c1134e35f80ae897f015c8a244bb877a2e12259c58d0a0210aa254c1991a1a595a0b0c027094234020a8c16102a233620b3c2010ace059a0f1c79f03c5114eaec8421927e008405584211276055422987632e1218c4a8544538176098c0aa88fb000a02aca5d8123271e2482210c93f004211ac05540ad8536114c4ac80ad0841114e0aa867f095102b622980ac890b615c379445388a6256424282470d7e12a60a7902112b51216229895908d7485c131846982aa2c1a229cff108a6244401080ab08d224dc1ba829b078209aca2789550cea03c47cf85ef294911a64888467a0f209ac14d4453a6ce2504010870b12b6114c49b83f708cb0eac05544539aaa44141f88ff911fd10f631d878088431d944d341a5a4aa1dc43b4413d829a04f40d280cb27190ffe2fe952285bb07fc16e4045803601121e1c3c320750ff62dd846a87c319d469e43cb877e28721cac67d1621058e2768162870b18ac28a4275877e2cea130c27504c103a60748a8e800f1bfc00343638b02163a1a5c74f28250c7e8d78cc285fb1dc440b42d19c564952167d77b059b0b2c7c942c587ee243214fc26306910a6e22e8246851f1d3490d427d95aa0ce4506425ba1ee2b52125c12d0729091e123876504b5091e1258acf048e3fc458d425b848e2c6a125c021163a096c1ba824b04fa08ac4a989bd248e0fa4586819f2c3a3fec581427d934e092c1ba93d32416282212dca9f163a0fdc52b8367070610b46ed8123044a2c6c1e0903b12a5092e1f88b1d134e520c58b969d12a5091eb7d8b1c847f4b4c6aa422fae921072116c3c120a1082eaa583852a91)))) (q (q (ReplayFast.packedGroup 6 0x7c46e86011556232a044c08508261d54c2a83d0810f1d1c1b283830246433441291be8107020c04382f2810b075c0df88710042075c08e808903da021404183d303b2048c0d241d7a3fe02260eb81bf1112022444281ed0eca49a4448408983da4d9c044411d83ae06fc04280831112228490f88b6811304740eb80850112090444a92311119090608e8085011209048ff811d037e0214044923111710476146811d037e0b8c8ff88c285c74d9c0f6428d83ae047444a886d247a07b2101c021115504760f6874b03ae06fc101828d117e0b8c31589170a3a170c888921d1ac6047431b8027003640549b783d085c7080c0df828d117e481445a428d837e075c101888903da1d2c04280830f365eecaf388b7116a49c445d9217051a487c4504203a3fe080a11dc2db2496482c30a83f125b21b62101c1d70112020c1018917111608ec900889084771d940f6420383ae06fc0428087110e49ac44441ed83ae224c0df91ff1181075eaec81d711c607b444f8085011247e400f88da83af57640eb88b3248e0fc4b0c88f503da227c0df88c1004222a44a48123110605144fd923a83af57640eb41edabb2080caec81bf118249a447995d903da238ca1e88b3010a0224664823a83db576401088a903da576401088a9037e23041728083010e06e41ba924707da0fc494c88f324fa02e490b88e685a30e5401642bfa05617d214ec53d24f5090600f824084bf492c16d837d07d6107c058424191ca47e446e423da22a0a5a0ebd43d040506fe0448085037e3fc447181d723f2236a0ebcff1010a020c11e88f51f32224c0eb81bf1fe2238c11e88f51f321e643a780850112021c308860f0b6618dc32a801f259e1e3c67a98051c4108f60df8ff12466238a11dd23111e906fe7f88021115207b40df9687112506fe0df8203804222a20dfc0850106080c44f921f11b607640df969e8407541c46d80890106433c479920111a202140438917212222ca0f6d43d116506fe23680890106021c93e88e72a92127c46840418e8617042de85bf00822d64562802c82b31b0c40240d18c8a06cc8e983430479033e236847d2be6285a05dc0bb019e03440aa950481a311b49cf40cf81a2033c05dc1550176613c010902102b102ee41e81550175066e38a96750cb505ae31987e30aa2028451540bb8ec60084055867f0c06053c2ff80bb278605ac7fd9607004205dc7fd8fa119a905ae4d08f07133502ee0e58155309e02ec13180052a0a11b49cf802102aa1d6c3af87630eaa514c78c92d72c0d0566a778a7482af41e449f41519f460c2a0a6c74f1986314207bc9c904562b5a03ec4592b4901d63cc92cf0c8a193c3269065068a35cc11d92c080c73f945204047a1520c1a020c02b0cfa0b640ab403d802a056200fc5bb004201041bb837900c6007c01e922d005a1184c1a934c807b0084020874506ee0de4031801f008e16ec3a786d50db600b407b84910bbe1164244973708be1dd42f985f702b205f41d383a528760264a2c87450daa1b6c16a82f704c615ec3c1837500fa444c8e084470ed6459c9f480750e4a055401e876280eb0dd403a81550c063d6203ac0af04be01d471940f7803e01041bb83790e8a1b6c01682d50daa0084031804706ea1d3cb90964f0992131c0a68ffb304604f417e941d02a20bdca388177077e03dc0cd911d0a121cb4171814f17f905460a680410e8a007c1bb8379005a593c3a782fd06c2018c1ba8ffb027a608cb9084c90daa00840238fe9000a05ac51b939302a253920b5c6ed029e169c0378cef27620b8a0a6c01f00820de401080630b764d3207bc2bb101d01f638e85a6808f28ac01684a110061234b5a401f80c61d3c02a8053009a007c8ba862f1e5a154428b93d6803f018c0268ac100c601041ba8153004201540298745009a0534ad18fdb060a0c1c57f8047003e16ec03e912f1a321dc436a80f7098a130c71b84e506a2108a07bc5f70a0605f4189407d80c601540a68047015a169c6784063a4ea03dc020837500c601f43a285bb104a3ed436a86df24b6015c24d80512b9e00141838e4530520b4467783330e322ddc5c789e906362b0a07bc0630502018c07b805124b5055e36b91cd0db503de031804115fe0c1c92d98350b76126c02580ad0be617dc0be839b16023cf203ed1b7013e4e5cacb84f515fe393a031c04106f20ddc1ba87450b7601f4016813b02ae48b422c86d50db660d416a80f700c618c48db84f520ba49b417c816b03e206fc284844325920afa0dfcf27087658020b5c37906ea1eac21d81c880c701041bb837900fa00b40ab8459037e60d43a2922d0daa04ec866800502d60904056890100c506fe2dd8b33034905ae020837706f201f4016815708b260d43a2922d0db61b5409d90cd02d5018e0df80f700c506fe64d91ca81ef4d2407b808082d70814a478f11077620e43208bfc82af01041bb8a9a8277122492d407d80820ddc54d804106ee0de4016837504c6008422c98350a7501d69819734808304ec0208075263a19ec33e8a0b0b761d3cb50925b22b649543b8815702f6382c002802d0936014456082410cde169c1b0890100de01f20abc0750b765a8492d931d0e9e0f840308156827701d498e81772e8e0f82020c0750b7601040bb92752c5a42fcb83404180ea4c7433d866f0b76) (q (ReplayFast.packedGroup 6 0x73457b94830cca1d5c749869f26de3a243648716830b020c07889890226258c3bb815712de0084055867f0b66061405781cd15ee513ca5594830cca1d5c971869f04de11d41b587ae830b16cc089896302ae25bcac48aab12b105b695a86d52b1a25da0abc5bb01e21ddc010815715763894078898926de081c05741578c6614740f587cf0b7a05b4246911519f22bec3ea825d04e1044e29380f113121ddc0899305155602bc57b84b6822719fc056838f0b1503c607880d1037d03c6131921704c6021c4a5879f004202ac4bf8e8106ae4fd4b8590b308a6022c16580f112de46dcbdd890b29b225da078c087129603c44b188510afe503a078c08712961e7c01080f104c6044c740835712361e549fa9509230a25dc4c58453121628144b74113928e03c6043894b0f3e461401080ab01a2021c4a5955d015a1e7c4b78cc301e23dc408994671216080c3198775182a561c633411388da4654ab840f1810e252c4b780d108a61e7c010891b0f2a1e744ef89771316281448540d1810e01244a5408781a200840558427010e044c2108157131203c40c2921704c60e041b28d05123a56b446f8f92830b02bc4b18021131225fc0e6944f295638641318e8108da25bc4c8863100821782078c0d1010e044c2108157131206144bf80f10cea3ed490b916b052e098c1658f931239061633a80210156034404381571312044c21084270cfe03c47da8297123a3a04ad6851f1f25055e81c80af0226108401080ab084e055c568826307020d9490582d70309055e068808702ae247401080ab12c625fc740918f070e11b423e812324b625ba0abc91d12c619bc90b868d04c611b4774820b0172242a089c0210156044c83c8e810482055c4c481ed06a64af44c54241804202ac08980d1010e41e474083ab07ee0a944c591970d61055e38580210156021c4b1811312fe41e474080af039a3864120408782ae242c043845301a225dc01080ab084e24048b6900b0c2625ba120c01f12dd055e0438453004202ac213863302ae029412082632126542409192e88483021c0dfc45300420d320abc08708a600840558241010e044c22940878042021c31981571312080c0df82db1d0233241ba80d112ee0084055842715760e1c09196971ecd080e31995fb1c8106fe043815713125c6c05780d1037e092c36b820307e20fac1f381b10f49092e4bb87430e8a1cf471283ed2ce225bc0cf8abb1ff9080e36f86ed2046262a0dfc1bf010e0a1c8df83ed036a0b420dfc021010e055c4c4957b050e03444bb8427037e4c8414883f1004e19f44ee97730dbe10f44c541bf8c66007400d8d131dee03040d8824482af021c31980d112ee00840ab896f037e080c48e80a525ee5aac19995592e55080e94c83f107d60f9c0cf8745231a47e20dfc08700420b2c16d891d06720bbc94c82631d020fc434992a1091e25920abc08702ae2d7c4bf4157810e46dc38580210156109c33f8157123a3a0419c87a11332513c1659859015d055e043863305b65aac1438263004202ac30c9660810f0084055890b02ae25bc0df8989040602bc125897f03f2513c48e8263010e0792125c1572b6225ba101c15712de080cac2897e840719d40df89890042055c4b78fb901a2242c05581f9123a0b6c14b808704c20fb4a8b95770242209499241bf82ae25bc317874f004202ac21381bf123a56c4ae0897e837f1c7c0c2c3f1037d055e48580210156055c4bf955b123a05e6a3d899528f1055e010824b015503460ab842101a225fc337837501a225fc3a6963682af03444bf81138042137405540d182f2262c01080ab0cfe080c4b1811312de11f4a2a91410c5a58640ab826301a23a02089c11302f2262c33f80210156007cb0c8e8109e5044e48586290406008405592752a5613fc0918cf72962044c0c2924b09cd080e01080ab0c56080c2de968f003e2472101c67f004202ac101828d08a6055c27882631d020bce091808e851b05e4b0c898a840700840bc898b084e242c480914103aa578c2784179804202ac146897f02f22624179890b03f224741018421122e258ca9d896f0c5216f4b30826313210bce213877702f21e841018421037218b4146802101562084aa88e81286a3c9a146c1790eee109c3a6828d0f424d82146c74d02f21ddc213828d0c565be2146c203084204140bc8989123a109c48093d282f3080c2108021084e008c4b1828d05e6247409f890b030a24040df959f03b60fc40cf91410c5216f40bc8624827f06e459e866f035a2c9c09f42f3840610840118105051b080c210802312c60084055897f051a2474410890b2a7625bc171c6290b7a36dcb30428d92fe080c21080210156109c1358381070e0d940919659004202ac13591410c523722120ce8120f1080e01080ab040643dc485420387ee080c3148021075202aa101c0210156080c31683a8840725bc01080ab06ce51ec48541ed87ee008423241d78cea09c20dfc94b120210b208eca69134a02344fb4089810617542dc85b72089021632c8f9481070214044921704c6020a042c089010a5bec0aa811d11d2613c101411d81120214209875507a205543b180bb0bfe180c46988791e0e053a044c08508261d541e881550ec602242ff8603113221bc78388968113022404284130eaa0f440aa87632df6) (ReplayFast.packedGroup 6 0x5ec1d08ee30bde1d24b1086750da600bc4768f05099e450a05ec5671c0a157c6ff85631bfa01ac2a982e5017a03c40988de681e302dc39080ff0a5e3eda05ec06b016a154c31b86950d4e02f40198e031ba617d4080806d0f6e412c078410189de50a429c8dfa81e3418c07840bd9bea11841728be71b1260c469880bd1bce0ba4078c6d11bc102f617280b706261104219843f056e4d7411186d10a4a18541728ca9016e4edc5d78bdc80d71564700855f0ac615642b38f4f1f1e3e1c7bf85ef01e101762ac856700ba3e3c02e855f0ac6159c0358c8b1f163d6c7c280bd11da17bc1cd984c817b158c2b38f851eb6157c7c580b5017a0b9426784f91ef200dc03687b7209604cc08781833062361c09b8ebf05da040478f413787161a7412882550dad04ce2b3855f1f163d6c21382e51b5604cc0898d87002639fc07e810a8267159c05a84cf0ac63e1427c8f79006e01b43df88531f223afc34081331e3e0ce40ee41338ace3afc05a84cf0ac63e1427c8f79006e01b43db904b1eb602f4080c2b1276a3b8a035c05d0ace381202ec55f05ca0174080806b1bce37fc098c6d11bc20ba41738d310226373a035c10100ba157c03582e51e8e1b4477896e70227013c14e406b820201742af855300d63c6c0898efd065604c407e8e7708520e7c7b14131a22e4424b028f628227109c1748d8301e6445c7b184291cee042e0c38e6680d701ac61f85630abe040c366810987363272035c5630abe040c08486d1084e02d4085853d1ac2354c035839f1afe10a46a580fd1ccd042e36686d11f6a042c1738113026101ae0c1806b0f6e0ab48ac8d5882632ef40c2411385ca60cc60a81848213158c2af81030da202d41748f030d9a04247da82e9021730bc0c241098116354c17480310a4e14e41388ef923be1ee43e28091039653248ce8e2103a2189a081cf7d1e2e040c6c082e90da23bea081c2e5053a013c3688eb905ce3bea080c55f0ac615647008f7f0bde3e1c7a780f199020e6c994405d85ca109c05b85591f1a0b9421380b70ab23d3c0aa83bf078202b2009c1d300724ffc97587b90f8a40d49e3801300ba157ca92816d05d6040a02ec0830026133c08081570402074c06d92eb0cae1ee43e293c70a4e4ffc01c907b0f6e39b419a842b02d2017408480f11e1e052c2b58f6109c63d0a084c1331baa04241d08ee08213133c0a5856b05623b742718ee482074bac3dc87c50402074c9e393ff007241ec0098657206a1edc40f8059017a18f42af86392a4a1fc409b9091028e100c21540138106055c10081d301b64bac32b87b90f8a4f1c32a87bf10a61ecc81a87b727fe00e483d87bb020604c409b80130022042c084958b2b9a09cc0b3842b066a42bc2b1863d20960a540894167840241ec32b95cd209601648e382ef1c2a158c31e90db0227044c0b387610d961a8a0b3c72f0eaa1b2c35041138d8e19ac3b187590e75040e10081d301b64bac32b81130202055c3dc87c5278e195481a87fd0f6e207c9ff803920f61eec02c8147085605a40b3810305d60c5470a90790c7a100a081c99905de099408141678cae14c41f7831902660ac477141339bd60e8476441038206004c09484828207020c0818132828f020c06d81d300720bb419a816d07020fbc09483690a62040e23887a28203020c10081d301b64bac32b87b90f8a4f1c2938655206a1edc9ff803920f60164034808b0c6e08940b3833305da0ba4a128339066a42bc1f785530c7a18e43f8816d2a4a0f74298847d08e2040409887a706d20e02080c46d0b9a040c09481010376051c65d86d11ec5051e19881471c4208648ca92ef00422a0a0a3c331028e1b44717414784320f8c95884bd25de114c0e48147147d04060808e311cca12f477f41bb88da06ec33c416d826604dc084838082cf195c089803903a6080483d93ff25d610ac32b8655084e1edc1728167016e05b418c82b11dbd05b617280b700b2036c1f78f870da23bfc17582b71d79059e10080db25d61ee43e293c70a4e19543db90530f76059c0b685630abe219c61f8f171bce3c6c3668fb5030b0e6cb1b416d8106414c02c805d1c2a3b04bc883a11bad059e975865501b61edc02c816706320fbc3688f1a82cf4bac32a87b720a65e4476383a11bcd055e041820103a64bac01c907b0f7601642b3816702da39b2089c0f10402074c9ff803920f6055c089416d863a10aa0abc2e50caa0cd42138f09085602dc18e8f5a8227020c078820103a6036c97586550f6e00e483d842727fe0b9402c808b215e0fbc2b38f471eb602dc3688ef081e319547a740d18ada201a056c0ad12fe008405580d109ba114a056c0ad1316021c788894a815b020c089896301e2262433f8021015621fc0ab890b02da06141c381eb0246450409581250ef61df421a820d015a0e3c23787150d0a1c5c2c985850cd20c3c8224185804219fc7408263010e252c07881bf0cea5f3c102416d82ae242c089896301e21ddc33f802101561b7c57b92b50cea25dc36b82cb02da3a0416d94d908a505b633f802101560e1c0919141086a0e3c4a1868882af044c4b180f10cfe021c4a5802102ae25bc0df867513be3a040f581850dbe05b20f5c0211f2e02aa0c2c7770226258c0c2877b0c6e487455d41bf8106262401080ab0eee19fc043887f015e))) (q (ReplayFast.packedGroup 6 0x40402496f504d6485c5ad41018042012413196f4817302e482380af03a25d6453092bd136219bc8ca8101031102e61418a1b04c61d3405c89d303a63bd48ca846d272221d42a18b3083a702e44e981dd16ce0084539826315b641e47fc8387155e0fc48a083752aaa074a05cc28304c6008405c81e315b629cc83c8387155e048c4a485ec83c70a0c0f141dd8506286c0ee8ef52aba15fc59892ff03d711b48ca41dd804223bc01482830512286c13181dd24a62cc20eecadb14e6552c83c8ff9059615f455741d395b608ac144827928e62abc1ba94a316310746aa692530f2e411c5848cfb03a226c482380af257a062615587210311074644d82b9056e3cf20dfc67f0535020e04183628377020c74241a9810643120d3c0832f51066604190488327020c3d640178106005a05fc083017d061604187a882e7020c40a4171810640a202ec05d18a105b62d384a719de597c7984169832602b20b3c2a90ded057eb04935e82b31634ae692170dbe098c1674131b0ba02ba078c23725a903962e184c30c8617ca055d367016d021e05b80870156033c9b38b76819f39bc05b40bd811a52ca055c0ab017a03c40108b35156a05540988b6b01ca033a098c02109ba29ea078c02101e204c452a40f1804203c482381a714f103c607881591562151c0d38ab282b303c483c8263242e00140aa875f0ec61d542ff8b69169a2b9c1c640f181e2411c9e18ab281e30554078930d04c60014b709047212662041db40f180421d7c8239170817b02f40a7895f0042040c0aa801f29de2d42055d85701560084078814f02061e5c20d975d0f221be42a590f1226d040e0aa80ce81e302ac05ec0bd134e53340d38b70817b494c82381a7161d02ae01080ab017a2954235814e817b122c01081550836033c80e80bd083640740aa802101e20554c278102819f29ec511984f16d502ae055848b02aa033c5b58b3501cb294c00f8b50819f5774169837508361e5cbae87910df23a441a396e4815739bc4d34087819e585405b80cf010e02ac00f80e5169902ae0a780ab0d7e0564c2b94bb2a0a11b40af94bd1551057e091843502be0106020982c82bf1afc20441598156053c35f930d04c60564a1885ff2126048c9e18435169e0f2c4b341598d7e4c34131870b000a50c42ff90932a0a048c9e1846d043a3a6c5a74087816e4d9c0a5808682af163432f82250e320ccc960414b95a602b207fcb050159021e05b93671626033c0559857156e0d9c1c18ae12c2a2db407f826330ae2adc0918157060e021c05289d9025a10d45a9408781fe098c570961516da615c55b812302960b2c0ab830705aa09a41378b37075642441fa810702b2475404383bf033a066435e817321dd0566041808b11c2072c0d487f30f521634239853682af0cccab489d9011e2cdc70386b330aa02ba0a5d61516da616405786b306020c141998e072ad22cdc05289d881ff41e407f82db156d03fe83c80fe828f007c5a940ffabba2ada067c0b726ce03fc0a38b1315c2033c0a58a2506725dec165831682972b840a5866f22d6465471e92b682971b3c51282cb2c71033e9b38ae1019e02ac5b695df1449051e05b80ff019e02ac0a3814b06ea106caf08157242e23bc08b908a82af50dc1c9897282970554566814f2c7a1b7c3af87552bea2c3a0a3ca0702aa040a099c6312821040e3af875515562882067d367015604cc0818147019e098c0a5930f143d052ea1b90791561051e0818a2516da09aca278137955602ba067c0ab0266040c067943702aa4fc485e8b68819f287c4fe86bf019e0d9ca8283830ec6174c8ba8a16819f284400280cf2a09040e0819216826702ac098ca9d21f62702081c2790cde040c8ca4109a8f62d4a081d2a7092a05c207fcf11016d02f69f88b6881573c44010936714fa29540aa8a47017a0ce44f98155004202ac078d3f114f102ae0788021079602aa078c0212c2a29dc9e18a7909823264be784c52e8902f69b3802114aa29f405e875514f25f549a08a770dbe530205ec02126ce1d7c53e40b7816e57645bd40b7817a02dc51380f1107a2dba078c0ff13b603c458a894728f24ee45aa40ff82aa03fc5b780f1162a53bcb528b5481ff02dc41e8a26816f055405b961516dd02de3ad80ff15c602dc00f8b5481ff4c34131834f2f824f0c5ba40f1abb22dec8c389790c0640045bd40b7816e2dec0ac93c3162a569c5ba40b7804257645bd8b790d7e173453f80b7309e4c3451382632a0a52ec23e812329da2ce205ec02114fd02de5aa89db14fe04b43ae8b7a816b02d417582ed185102d660282e9180d01ae6ae8d5b05d63a5202ec1751795013e2af855305ca017403580bd01e2013c05a80ff064a3d1c82b8de5042e396471491311b4260c48b78d76816b0b941dd80b6809f157c2b18103016a3d1c78d855305ca013c0848d8305da3aec12881131cee00840098da9021e060c34e411384224e52084c32b0d9e03cc83790332212085c73b8e2f226236a40c1804d24f60084087939f02bd013e172916b1dfa0ba41738d831d76013c0108a48816b02d41728109187e1b44617880d05d230540898bbc82131b3436885630abe040c08486cd0da20b9429e81131f6a0614b73410982123bc2080c4f9319503c605e855f0ac6159c05a86371f12322c7c28f5b0736) (q (ReplayFast.packedGroup 6 0x58bcc41808302561d3439e874b0e9e05346618f73057a2ffc3568677120221945318cf083571d343a581cc826705d4644412b8e960114099874d0ea2091c0378067035602b403f8c5102ea04acbb6838683571d2c0d5424798aa06ee3a581af808a06ae1df80ac82671d2c0998193808a02b20c5cc831756020cc4e913f09d231aa0a7c055225904ce09987412c5d04ce15982ab06420d4c158835f18a21d0439f8c0918aa0554632987701aa61bc0be8221075904ae15898770e9a1d043a58c55039a365c92641258c5a029428c84870a9d041e1fb863b020b182c21e850d165503261fb83aa8107020c1e0876b010502a637087570efa1c543bd820d2f0e1c5c18c81a6813f026404f8d5506ea4b4c9258dbb036a4452047c3e907ce29b40d8818a810701140d78083011e2b5405489c3020a053c0649105154a0a141d540c98106023c4d38105048e283413e826b0191041608284dd1549041605489c3004a28340478083134e09f44a380c98106269c0478ad520f24a64177851f154902a605480c91652023c12d40c9829e1374054caa50152283404786e915a902a60478ad50106269c0fc829a811f023c506839114ba041c14d839114ba020c4d3808f141a02a46d6408f811e270c1c88a5d003e2c24096804921262a92054c3c72829023e04780491549023e1c88a5d011e11740828a0c811f0e4452e836701060d3c1c190790246098c047948f06022bf4677808b013e0b6490b853708da04ccb2f4083832651bc56a819306ea03244e18b1f1cde283456a80c9138602a4589802114ba2324594863b053608ac1358ff90cbe0e1c1c083fb07f204ac09287370e660da421886870ef6020c0dd40c981522c4c0108a5d03260dd40d58a0d19922ca4064863b048e09ac1c087390e6618340dfd4b52b8506ae16b81938326283455289cb15aa06ac4e1822b28e639bc59441ab8b06064c50680a9029e2ca40df89c303561e7c1ab922312b106fe5528b13140a092a0d5c14f050a2b54552802114ba064c1d58a0c8327008452e810788ce2a92082d085048d02a60d780a9141a181c1bf8105039618b40df824704d609441ea802303722cf410d8223020e16f477991f2820f091c4648b092cbe129c34395371c2e19a43338107025e06ac3fa819284a302a450681bf048e09ac89d41bf820a18b49cd4105837e270c0548a0d048e556cade8b08815306bc1288105154a0d9c0549531242d09460828aa520f2098c10cc35306020c1c16a82188153091c0548afd138654ec125c01f1611041605482db020a2b543cf835727f254d2082c0a9020a091c41089c302f20b8c58440a980462a940108a5d06ce007c584909328f641e409180a91385090606e82ed0679088e6898290843b18cc04d960d03e5086e1bd94e881630b6c10d8305274e0d4414080b08437026404f80b184be06d40d880b08433026472742178e062d72105c65b2356161c2404205a53a2692101cabd04d62902035cd5d00d64d146b241edad0207ca0f1d58709590776894888e8007000c91141d3964e17b20e0c0d104362bd20c4cf2f0d7a5204121841907d1059e30185fd16a5057e33798ad05b645ac8b2927281bf17f408a40bf833e3a2a03bc66f00ed02ee02295d915b502161f8899e80f307fc18782dd0ff602fa03bc74d05b636ec14b84852ac64cda022c079008a01dc00f81550ec64084301808502ce3c1c48f80bb1301021603c804502aa078a03cc04500ee007c2dd874f02aa1d8c2098755204228c405d860317022c8c4c3921724ba094c9ab40459e22008403b801f008a05543b180792b62122c04280df0c06057c0c48f9513dd02160aa81ed00f305543b181dd00ee007c01085bb03a245d40028ffb2d42048c29f407782aa1d8c209872f03a601dc660848b098a25d48cd868308da0a94a0180790a0d01de0e980772ea205dc0e981550ec6070404281dc83a7074c0e0802108261d5439981550ec61facb03929503bb180c0a741d3ac2a01da0e0c07708261d54399872f02aa1d8c81081d316c607040ee96151701074e0aa876320421d6cb0b820312e101de0e981550ec61d6c102807706e6080c650420583a601140aa876327065ca4101c177010b3e84881407782aa1d8c03b80bb040602149e942038eb6584c2458cae83a700840aa876308261d540e9960703db251c58341d38042104c3aa81550ec61ccc397875b2fd2581c0e981ddad5e1a0a03bc07715a607740aa876308261d54810875b2c2e583c5ed97d50176589a0eec077077a05543b184130eaa40843ad90bf2c2e2b24b074077808a05543b190210eb612749c18cc10042122c78c8975286e42fc650404582aa1d8c3018e6f008a01dc209875502aa40840ee81551cde01140f1d21704c64084bea802108d2297a0eec98726122c8a022c077003e05543b184130eaa40843018167008a28c405d8b8082cf091c05d8a0e808b16ec3a784c5220658c40b3804502fa16ec97792fb12ae5a1203bc1550ec6104c3aa90210eb6585c4b8960f02ee5f5426291032c6252fc25a873f0b8649648438cfd278201dca8e96cf0a0e167cb6441d38eb65fa405d8a1883a31d3c12984bf171617920c4c0210916290a080c10107e202b49d0802114e65bd4135845d16b504060808adb2cde040456d842b06664af2080c02114e6) (ReplayFast.packedGroup 6 0x100463f856f0b5904ae3a6874f221a073c01781c309f2037415084cf001e1d2c3a883070402638c002824104a2301c5da8bc92baa04740958e2284a300bc002800f060e070c3a5874f0ea20944804814884a3017c01780050386133cc7782478e9a1d2c3a7875105320bb4711935926b62f1a120c00f060e1d2c3a78751182230ec5dd8bd105da388a100c0d9001e072c0668c1118762eec8de90a3101103363b9874d0e9e116c06696c70401073e01780dd05421dcc3a6874f039e2e9422d98250a720334b6382410403534c98581f6839f08040e184f9039e21f410081c309f22e8c0178b99001e2e6c2678b910482072c4e3880884832e640078b9b17220bb4183874d0e9e44343a5875131c600147118b928403070c27c8ba308ae15740178b99001e2e6c2938545172259e401d41c380be1d343a581c300dd07b65cc8681174102d600780b5176a2ec41738bb283bf0cbc017800f0ede1c24164839d0f1d037601780dc839f1cfc2b685f280bf017c017800f2971017e02f81c3805e003c15282c282e3020c3018c6481af1dcc3b7808304a6070c02a80d182ea217a04bc00f01c6036466d81751791017e3b7805f0f1e00bc04b85a7213e133c38481de812f1dbc02f878f005e003c04b83072106073a04bc5270ede017c3c7802f0ee603440b880971c6e035c26781df801e2eac6218c1918c2323464780e3006a0c3c10685670351035e02f802f001e16bc06b80f31756310c60c8c61191a2efc6478059006a0c3c10682ed28b505c6068876f00be1e3c39e8e3b1ee214e40b8808311aa077a0b8c73d0ede017c3c780d11c76420c293802f001e133c5d58c4318322efc08dc9b50075036600780e301b22ed206ec00f05850346293805f005e003c2a9856b0b32020c0f68bab188630646308c8d006203741768059061e0834838405f8ada00bc007805f023631ac5d58c431832038c06880fd22323f8c2d684cf0a4e01b43dc87c50ffa00ec5df908318fa115423f800f0ee61dbc3a88c890ba6217c0f38db31e5e063422440d1801e310c5d5802f1832038c02f8c6b0236300c0b887bf10360344161417180da058c12840d1801e310c6308429061e1d04a0f9059048230c41728bbf064e3e8c07980d107d104ce60a8ba918ba31cc5ff80e3061e07fc03681a90f7e15942ae881b191631eca0f86d1185d046e1238ba100862e6202fcfb3005e003c5d58c431832318463b80e3006a017c88c8fe3099e427c03685270a8a1ee45df87c50075017e5d58035001e310c18787730e9a1dbc3a78c0303fe017c2ae8c7d304a116c29c8bbf2d8e046c42f405f9756003c62180e304dd00be007874d0e7a1dbc3a58751005e04cc02b81c3019a0ab43568045015e09842b78a490db638ec17282d504e631dc63e8bab1886309402f855d01c60c34100878f18c23f8c60181ff085205c2100c02f02660ab439e805703861ab4022874b015e09843a8874d019a292436d82d504e62eac17d8bbf006230940078c43061a038c63b8c7d0aba458c7478c8d18060804137c26f035109ce17d856f08da42d43a8874d0e96019c05787732a7251541d8942709ad09be2708c8884c3308cc7441cf8e7a4cbc36a413382660efc01741338266073c283874d0e9613140e6425b8e9605540564133839e133c017800f0ee61dbc3a782612ea62eac62180370266217cbb887b720a6096c691810f02222fa48278bee84b7003c621818317d20ab4612818d04b5098628381cf8106073c5d5825f84a6094212dc8631805073e0e7808304ab13bc2758ba8839f020c5d0825318cd03363a6874f08b614e4257402f805e003c3a68751173a312402b80cd049e3154be681c31896138c0e7869718ae0954c12825e84ab2e740078c3301c61cf462686db05f62edc110c0311a21073e62480570386312c271800f18661d343a781cf31ce116c6269801107e1f0486c41cf801e30cc0718c490a7208849668c4c83871d343a784f92259033600782c6805f00bc00787730e9a1dbc3a5874f0ea230cc5ce8c57062200dc1638c55049e1c3c27797d905ca2e2c2878c510ba6631c066402f801e0b1c12a874d0e7a1d44127802f288e0bec36d846d0a0e6262017c24f04aa11b400787730e9a1dbc3a7875104b6098414886d1171600bc6198b9d176e30ac28781cf05d2020c0e181cb2cfa23da132c00f0ede5de2130c00f04bf1b44181425b88da1dcc2a7874d0e960a9462a8bb7189a14b45a14255801e1dcc3a6876f0ea20b1c353824f04aa2edc6198b9d18aa477c85a87b90f8a31442e9850f17160b9418191d90da2313212ac24f0e9a1d44a23873d05f6420c36d4221989215145db41cf80d208840e7425389ee61d2128cc67049713bc6444247806e00d460641ed83da41bc0ef822184424f3c5d1422189aa138c5d041ed977e2ee42718b9082f7020c3b9874d0e9e320c5d584d118d6129c6808d27009646b2095c26b2dc5003e0078741025642c40078405087210cc110817b02ee1dcc3a5874f0ea2314402e815d2caa02b49c481ec844304ac0078741075e10cc1d9412b854a04aa007c00f02fa04ac3a0873f054a0ecc11085f4801f04ac39e824701a6003a123c24702560a9437a90f0848f04ac39e824701f60a9406a84cb0d59091e09598830106091c0aa86031911091e3a0812b054a))))) (q (q (q (ReplayFast.packedGroup 6 0x627a008c0130aee013c267802f0e16003c3b78059006a169427c872700f2004462c8c3717ca038c9e6807318421efc197881b131a41845fc401180b200d4027800f00be2f7c0098577005e16943b7872700f230d401b84cf00e21edc829904b00da30748e18011281901b60278035001e01645ef802f0ede1c9c2d28013065e07048278bea80bf00dc0098577005e013c01a85a5001e1dbc3938079099e038c02f806c80f30cc43a9405f8f7e206c3db905301c6016401a805f016600bc3858079067d02ce017800f0ede013c01a8727065e169402c8013061e2f8c0e0904f17d901e6017800f0ede013c393832f0b4a004c2bb82e501aa004c01787411d22054202fc741076501662f88012809f00bc007989f009e1cfc009808300b2138402f85f709ee035a02fc1750e9e1d2c66185f1179e060c6254059809e01645ca807902ea2e4c0c18b9c80b3020c0b28059174209545d54059809e1d343a7873f02ea17dc0a78b92809f2ea4007874d0e9e013c02c8c3f18ce129cc6f84590a4e2ef4ac380b3182901661258082809f31cc04184e31911004e39f85f300be013c041825f019a0164027805f006a00bc385800f0e9a1d3c253854508b2149cbb5958703c663bc0b88bbd17a62004009830918e22ffa066c04f0106017c0078c3f09ee310a02ccc87009e020c02f84f71919013e39f85f30e7e17d4017800f0ede00d439384f90b4a033402f870b222e013c6208c69191a317c071830f23be1efc40d834120c2109c0858c00809f00bc385803500be03342d2800f0ede1c9c06c84f90b3a1e3c0278c59186a2fdc63080e323be061c10897830f7e09146a0881b084e0c241a0404f805e1c2c01a805f019a1694007876f0e4e03640b284cf041a037401b8059187e038c18797d9009e06a202cc02f001e1dbc01a87270b4a033402f870b00b2300c62181870422044c1228c31084e215c8528c2480b3017c00784cf019a01645f9818704b5016601b820d02ca038c18781a901c205d402c40e18e961d3c31e849c81bb13e40078c3717f2061c108811310ae09146168c21084e429206cc4f9099e003c07080d9186e445c0398c592ff21efa06cc00f0caa30fc64491df222e1efcbfc8c5c819b017c01a802f0e16003c3b790a7186603345fa80d90b4a3144a9084f918921c9c0b187bf222e206c8308c4681b3020c066805f0e9a1d2c3a78c5109da13840a68c491896053c0ce40cd805e00d485380cd042203f4122817f00b90336007876f04ca1c9a059c2ed10c1017e39f805f0be9025e022965e80bf017c5d48079801e2e6c3a5874f0ea205d45c9810f2caa4a245c8830717320bb4650405f973a060cc708ba880b301640c6818317b101665e18187178100d6017800f313d00be007802f03760b1a018c04515dd00be01782a50e9a1d2c0188c83012e00bc6278031801e00c415287730e821dbc3a8805f00f200d417280591f4652e41df83a107d206ac6218c1918c22fa41768209177e02cc440885e80b301643a6874b012f0efc0e64059801e310c60c82e7186100d603c805f001e00c4152874d0e96025ca5c83bf07420734007802f187a01646218c1918c22fa401a830f0412066464786d1031631f426785550351025e02f800f005e00c461e82a50602025c6218c1918620334267818b251e323a066c00f054a017c1808097188630c401882991831025e3a6874b02aa4d6203cc05f001e0b2202fc031054a00bc00782ad18660ab462a81552da2093c389809705ca017c03c82fb188e2edc1878a94812f1d2c3a68b830ee61d3c3a897cd288e31242a8949880f31d2c3a68b83216a1d4403382630ee641e456183e305b628cc111955b09ad017e1568c550e261d2c0aa87510e9a019c15082630e7a00343a595dd20f22b0a018c031055a2e72018c2a5175605543a5874d001e2e6c0178ba70e262e0c478875100ce03ac1648b9903da5a9c1358307304a2e94a5c83a10aaa2e7c5ca830f041205ca017c1c30062141c262802e80771acc26940338ba6424a017c05f005e003c3a5874d038640240e640318386133c02f802f001e13e406e82a1006230545d48c3f18e600d4bb887b7106a00ec63d8457207a00cc20086951fc6322c8b181328077003c61f8c150e9a1d3c22d98250a720334b638307177a001412340338386133c0188ba9001e30fc0178c15006a5dc43db883509f231cc06e805f08ae40f4200869503be322a018c1c309f2003c0e7811b007600c409580e1012e2fca018c02f0062070c27c80ed0236073c06e82a101c600cc01a81fd184e072c07981e717f65b6c32a8c5b049231d2019c0e3039603cc02c84f90542303c2ae81fd00662f140f38bf100f2302c1248655182d00c601d811b039e00bc0e184f901b204ac1008c0f176200c40fe420181b2003c183874d0e9e4434267874b0ea200d4bb887b90f8a07f45dc82ed1012072cc7180051c462f3a0fec4cf1a2104ae01781c3099e003c095403b8236073c01781c309f2133c00785270a8a036401d812b987233cc603403b81b200ec6078221176100ee01a97710f6e1ee442087c500762ee42ae81fc8237073c0e184cf005e003c09585270a7215146088c3b02362eea095c1cf005e017c0e184f9099e003c3a6874f025603ccc12805118de304461d84af006a5dc422887b7106a) (q (ReplayFast.packedGroup 6 0x31403682e10cfa0decacd800c80db1e847f68239036a4cd49f7400b80be15fc7d587151c6a1b7c8ee80ae800f001402f863312da289403682e105be01c436f86e127f602bc00391dd001615fc29e8f9515c2008453e807720ae58349f78123199501de11894de801701740028823201a4b4c005407180ba001438a963d0afe2b84411900d0fc6028428d8517080e2592036c05d00be001414380690e2a58f42bf8ae1104640343f180a10a2e2962034c6df0dc204c200dc00500be18cc034801d0036294477b80a11a26015c2bf80c10362153c38a90570dbe1b8416f813080d3001433f805f00d22894649828712ca46fc1f883ed290606d40578f770dbe58f41e38ae080d3001405282db274e0a1c19991bf0e2e492c36f89c480bf01a402f8b7680d301b4038806880e70bcc8494071810e01c45b686c1004236b453e407180da2d7c002406d810e017c5bb859102ce02dc5a98005022a2db4b0a8a5b144a2b8494c95cd2d9a196a02fc001016e59c4002405d80023e94002404f8d82162a025c1430105004e23d8082800b004c3b280048027004c02e8005009601144ec8ab7009e19bc02f8fc700da020c3468e3d07323ba2036cb5307fe49e459b405f809e19bc022804b2b522ada027c04516da012c55b804f00be01a600f8a2480bf01140258ab7009e008453e805984d61442027c02114fa27645a9804f2ab62892027c6e913b1012e010804b133a29f41159473010e180c8c3404b808a276400290f7019d0016010804b009e29ec4eb8ab500b22ddca998b5120f2098c002805f003e040a02fd4f3249d016655a801315be275c11594730155013e02c8013009e01760228ae0809f004c025802100b22a5c4d98a4706ce424ca3d8123009e02ea02cc02100b22674115805d016e021c78e936714f9017602c8021133a012ca3a8a3a80b3012c02c805f13b226ac02e94732126089409183c31205017e025805900ba240ca6889d52456180c2ff80831e0e273202ec04b00b2021c05589d90c0657e202cc22b00b2017405b80871e3a4d9c2c8822b2ba61984512801f02cd0176ae9822b28e627f4b0a8ab080b35764115805928e6011455b4059816e021c2c886c104561c6c489842c809f25141e981a48097012c02289d92002240a025c001009e012c05b8013008a0dd402c805f15c2280402e83f10832492c11a8f9d003600a449a948315b9017e022804b009e016405b837500be01dc512805d07e2520c1168a2080bb0dd402e405f845602dc3748a25143e10b41f883c1119e50cc51082930eae1acc596405d87d253241e083ac80b3004caec95d315c1013e02295d916ed012e0228777009602ac5bb404b808a012c3bb80870b22106cc2b804f045627644c794490672575a027c777010e16449e9865f29ee2892025c01326ce2b82017cfc70cde16ec317932d23b5004e7f880450026008453e89d9005e2adc1b3801f021100bec49801380262ddca378ab7005e00de51280358042421453e4013944a008453e8013005f11745b6401384d6513c83c80af078e2ada008c02114fa36b4512400f8cfa009c170837b043609c4a8740018e7e1d3c3a5876f0ee60044000804b002601fc00784fd2aea00ba007c01300021cf4b15801300220004007876f0e5601fc01a804b0e9a1d2c01b8c4518da32146478c570e26524415d8b830d02306a01bc74f00260044000800f0ede1cac03f804b0e9a1d2c4f281cd18861c4464140358022004c00084fb2aea012c3b9876f0e961d3c39f807f005f17dc0ba818117ae2f3c42f9491006d004e01a8013000200443a6873d0e9600bc02c806e805f004c008802f19da012c3b9876f01a100be009800100221cf4027802f00b30ad4355404f8002003c3b7872b0106012c3a6874b2aea01bc63b84d91905012e000800f0ede1c9c00080110e9a1cf43a5804b191201fc62882b50d560732025c00100221d3439e874b191201bc35582b518a100d60008034806f1a5c057402f806e020c000800f0ede1cac3b9874d0e961d3c03788ed191e310c6418c6b0a921c441cb40018e960114056802f009e0efc0258083008a013c008800f0ee61d343b7874b0e9e1d4415d9349026a0c1c8a0805902922f145e482ed056a000442f83712745012e0418045009e0044034800f0ee61d3439e874b0e9e1d4407a819105763f3c040934900960c1c000891d228202d43da832b0da2083c819854f10521c0498f8e8700de05ec6314001801e0c1c3b9874d0ede1d2c42f8bc517922f34000868105da28b202cc0110e9e1d440c7815c809f004c008807f18aa0044007874d0e961d3c3a8873f00ba5fb408785f7220613f4c4f81cc805f01fc008401398aa020c0178083006e004c624403780221d343a79872805f312c26f8c50802713ac62840118022013c009802f001e1dbcc4f987b0ada01e43934011805e013c009800f0ede1cb439385a50022191c4144011805e003c3b787270e82004400987d1005e013c007876f0e5a16949124035801e5112008c02f009e00d42d280130ada0a8406a8013043e004439f85f68023003c0098577009e00bc3a0876f0e5a1c9c2d2805900f20ecc0088bab002615dc017804f001e1dbc39685a50e4e01e402c80370e9a1d043a5832f131a2e5c2268ca7211605540f68ae8806f013c017800f09f2) (ReplayFast.packedGroup 6 0x41e2020c041013625fa020c0f1008225fa078cf11170d026e51681cb15d24c540208a85170e0d9c83c83bf01360f64215409b87e2026c5ad812b19ae2e0a020c777145a0f5498a8a8506ce41e40788ae92e6a010421540f1a62a2a141df909302460f5411b80f12e7205dc0b440f1ad1208dc9b880f102da01fc0b44119813e2af409a897f262a0eac542409f813e046409a8a2d0efe4a64a8a90391705027e09a809f200e4e9a09ac3f1084e1ddcb9a837507d206d409a86310b7603d40a99254826b0fc421387772e6a0dd41f4819f248e001408c8ffd16b504ae5168ae927a6056c7fd897e81372ba41f889e1145a00845429093024604ac3cb8b8327a608943b8809a825728b459f8ae907e2335c5c183390965035e5168021150a2e0c4bf8b5b02562784319806f157a424c091813515d24a649e983f1044a0efc04dcb83145a2ba40378abd01ae07c4002819f20563ff4ba08637013504d611b83cd2abe267a095c021150a2d6c0e5812d0256056c0248abd24fe04ce6f1800482572d6c0108a85025a28b45c181d5033e04ac0248abd24fe04c67bd80048257574c574411b950a424c55e41198c6e48a4a1640dda23e152cc1140d78c5a489c172802107aa2a140cf81b721220b2c0558b3f139e32444d640b180422a12037c06f0f324b3c20589a90f1a028431b8b830dbe055c59f406f80de33245c1406fabc22ba40108a85033e01bc59f858d01562af4aee82cb05b60f8c1f28a2d01ba4f4cae6922112ca089436f808b12fe05141b740ab8b1a41e484890932eca00fc18a87ff05960bacae685330dbe46e2037c115033e2ba4010870b150a02ac55e83672122042c1658a2d30b225fc94a808300de580a055c1b530ae28b49e99299044a0fc44bf89cf12ca44547b785c501ae0a1a04dc7930dbe1e3c6ba8ae9022a02c459f811930ae1e4c0d88277013606d43c787710dbe2ba451680ab27a657343a2837b07ca08942bf86db02d64cd40fb411995d2008408a86df150a02c459f819f0e0a1c2c55e902b20f24244849810b0bf6098c16581231ee228b40fd836d20120734b1e40b18b1a573451680b1057d04565748021150a27840ad95d3145a007c5ad81150232484c32285c30ee202fc310411993c20084542801f16b604b4002985700e104564f0929315d1044e17f9666821f01145b2407980f25692085d0792126098c179400180020772084c00105f9040e000893481ff00049c840f580025882079c00126c103b6000901481d700049f040e38002598a070c001299d037600084b881b300047ea40d7800252a2068c0012811033e0009562819b00048c040c180025b4a05bc0012c9502d6000920681670004b6140ab800257f2053c00122f502860008fa4811f000412c4087800248da040c001213501e6000912880ef00043ba407380021d22038c9e102b6402c55e406d95260d9c563406ba5a63faa02fc0010e862a4202ec62b0009015e84c804185ce5b12002d5d9000900de04f93a6806b07ccb8e830280371aec041400787e24e82002c04500362db401b805d0d02098c01a800516ee0d4c183808b00ae021c0038b370a6e15fc428872915c21b7c81c8ad119720fdc55b4005806e015c043801b16da008453e8263000a00d4385805f15c201ac03683830246010498080af0546441416596c5156d010601a801b16da001c59b800508da11f40208b5280db00dc010805f15c2098c01a8a7d06ca0d9c0f28ab680d700dc02b801b16da020c131803b079602b202fc03700ae020c13180ff0069017601b8035000e2cdc00d8b6d00ba11f40a3405d80ae020c00d8b6d260204da02bc05700362db45bb86c1000e162c59b4057800e2cdc00d8b6d08f2098c01a8353060e022c2c48536806f008453e9079156e00d40029105004229f483c8ab7006a0b5c0024035804229f40038b3700362db4512826b07020e1c39b81230d0e11b423e925b16a5006eb0a802114fa006c26e8ab6803728940038b3700362ddc024815915c1006e06780050eee004633781d2800f001402f8777000e2ddc0088e4116d90046000800716ee0014319939100222adc02f8ae107ee001400d8a2506b601b200dc011006a2ada008c00716ee017c3bb80051c822db4a708a25004229f4135801b16a60e0439b87390d0e5624236808300161684008401b800a001c5bb8375011e106420b90c914d656d48f98027255500461ba92d307ce0fa416f81b101a9001e0038b6d232a001c5b6921700222adc131805c802300040038b6d091e128c337801104f25102008c007242e2db2005c5991d39001e003803b0d822aac041400780be0014003801112da4e1c131857f0e2a01a416a8a390246029c4f18a7c800f001c55b80370036002c0038ab700be0014b6586d305b201ac37080af00ae00840398a7c80af0014b65851b014a18cc02b94a1000224d4b61811f03e901ae000801b000a0b6400596cb0da6146c38b83332a12015c514401b8036098c0038ab700bb008483c8a7c803711b402f80052d562894034801b2c7a1c5c2a08ae106660eec035401bad7a1b6a003c0050036001c02e80a5144a11b49be806d804229f202ec00700160174002870b00be1ddc31992db00da4bf403882df01aa01dc3d0407180be31e451280690e2e0ccc08c406d80ba1c2c02f8777000a))) (q (ReplayFast.packedGroup 6 0x1842100c2972b5619d41f89483015d063609f863b1d6606040c680490305063616d8069087a03de1f883f71aaa060205ac195031a064407b80b483fb5a3c01941fb84d658f436f82cd30b907d6064814883e7061c115817282bf11e404140ef832a09ac0cb4009803e0022066d5471321002616d95430836002205fc5890105002600482db07e2057cb8d80af0066199413180bf03ba1a1a05fd71b015e1d5c3bf877d0c6e1b7c94d9211000a1d1433d823b2a52326203fc38102990026a70800880470fc41ba83ed0856067c0a581ab03b1002601180090b3e0d4c4b580be80470b6c011951b0065008e0418023000a07b41f8965b01763fe409e403781ee10b40c84025885a060a004c353006e0094004821303da01fc06680fd0489033644d91b480ff084c3cb8437048900de1df8009842607b400480250e5a44d43944025842607b401b824301de4e9a004c21303da03f412282430012422401292ef2192092428a402586524bdc03f90ba801309fc10980fd03da090c004802525de432400f80fd22ae020c253869a8013084c0f680fd048600243cb80cd06060ca4666400983da0024109986d0849002610981ed01fa090c74781f3084a483480f832d25ee0c0488e95eb09fa002405741f38f2e1c9a0f6c3b9032506de0db8004808b4e840c94033808a00ca036c04500d901a602280688173011405c41e7808a080a0f2c045040904060228100823b011408e416d808a05b20b4c04502d103de02280f680c7011403141e3808a24720dec0450379077e0228784815f011405741dd808a343a0eac0452d4d074e0229148839f0114a4241cd808a625a0e1c04519dd0706022949883770114a1c41b3808a45020d8c0450fd906ae0228ca28353011445341a5808a22720cec045153106660228b30832f01145094195808a29a20c8c04515ad063e0228b48831b01144e4418b808a27a20c3c0451325060e0228a4c83030114520417f808a29ca0bdc045143505d60228a3282e701145014171808a28d20b5c04515e1059e0228b8e82cb01145a54163808a2b1a0aec04516cd056e0228aa682af01144ff4155808a2b0a0a8c045155d053e02288b0829b0114549414b808a26da0a4c045135d051e02289ec828701144fb413f808a269209ec04513a504de02288d6826b1adc0414119833e07d40f8808b044a48043049774822b123c0cb41098c8a0012079c5bd000903c61ba807281cb0b5c88240cf80e636ec14b9705052e0b6c06740dd9bbe0012040c0810205035e2a6897d0a9102fe1ba82db047e545cacc86ef21c502c61a99008815b1434055c61f0009029e19b83f2813f09d40684011827e004204dc59f16ae5cfc91a407184ea2d02037d74706e5010623b8082806b1cbc3434033815a01bc55e80b106ce00cc01a89e101ae00d4037813d24e900ce0208ae9077a01c4019809b223e0424119840f0895026e0198b87285a0014041806f157a01045748b5b032a281480c89e12d122e0a038c17700de2af40208ae9094a341c96f97471a12278411282330246035480580e5000901be020804915d10106058807113c201045ad812d013628b4213815b01690106019804100de03744bf409b80de01c44f0817901e101c60378033013e2e1a037cabd0066109c5c3806f02b651ca037c033157a109c5c38119013500ce05680331ff6052c4f08ae900de0f3c5c1406f82960452019c14b00422a145ad803313c2056c0968e8b2126067caf08abc806700cc0378abc8067052c0388b3f017e2d6c0108a8515d22e0c053858d2126048c07580ab033e07c40fa822501165994019853681d71dc428083aa814f01c405389e100de03ca05fc0bf13c200d40388021150a01bc66b9489157a0fc4bdc92dc817f072c03880eb21ea18d2053c021150a01c459f814b15d202f4516407180e200d431580bf22ea16f41c295a31d4248540b091392836029c26640bf96b6052c01a815b13c218ac0108a85017e489a038c39300e102d61aa94b080e300140a58021150a2af405a89e102b601c48b68123271e2d6a05acabd00422a1408580b51ff600145ad85b5291218dc09a968b232504d666b82751fd504964dc800480830104092837507e2416c4bf412b84ea47da092c0351ff2278206bd47b16b5010655e8b87006a51d44f040358c5a00d45748021150a01045c3812b157a5cd41d4404181ae06cc01a8ae900422a1431696190c8a489cbd08abd033e01041d4907921220fc413182cb0f260c042ba834281af00d45748021150a18b409296190c8a2af41d483f10f2204d408580d6826b3fec0564125970e04ac0928abc825700d404f8ae8824b00d45748021150a18b408dc3f7075102d67fd80d6806b00d4056811b1bba28f452280b4823700d43168041157a06e459e821b015a08dc5388d15005903ce0208abc806b03cc010803481e718b405280a101e60e4409a812502561104023924281e703cc4bf8237117a048c08d412b81e62af40508443088a4bdc165812b033e04d48488a84826b0e44092827a8257028422280a5008e54243168d1327765f7a079c1b9137e08dc4bf4035950a2cfc05685c3006a208455e4035846e03cc5c1862d069e0f3422383f12eca00d40cf808b2a4e1892079c79f01e503c600f8b5a81372ba451683d5196610ac0108a851e72) (q (ReplayFast.packedGroup 6 0x12c41b2846d00260fa41f6821d001601aa06fc005032640dc10d81310cf65cea06ac0e5000a08240bd815d2cba0d94399841107d102ce050809b01ca0014104819f00921e840088033016605ec0ae965d0c764042059c0e5041202843d0801100660014059961d02e102ce1358193275212c409197470025026e0028209013602cc05080d380921e82002c0df000902ce0108195013603a40bf80e5028616d402481830166030e0ac8032813700840bf8209029a026c0cf961d01bd026e0728209002200cc010817f000a16d404d8195016700840bf958b038e01c4a28409b804208240a6863b02fe18cc7ec8131038e51443a187450b3e293c04d864901e9001605c8077041202cc002810d02fa04cc2bd935481670b7c1f683eb0e8a629a002c0b9020e086c00281f11a2a46fc01683ed01a604cc36980b2800b02e410887a1000a05f410a9112800b084405c800501f603f406180d514de45fa06aca6f07d5001606a87e90426547c0024211846232da083c0d7020e04ca080c1c702020dca107c17300625d9c0c1420d8b6a081a079c63101be03cc099821b1de6041c8f9420988360112103c10102f508060e3937e83bb05740ee945481ef015400280e181c203dc06a417d81be02e40be41efa126056a0ebc1d702ad07b6009803283af02340ad41c9829a58ec074418d829a04b40a34135815e04d401941318712527c3ab850d305202ba092c13f024a04c4a318123031a136c737814d01ba18ecb0e860d12c205fa0dcc0550155063609f80392ba6050a098c13f0072050cacf8194824b067c0928181079204fa092c13f045600e40a1812528e60532092c3d5045639bc00b80e9032a10bc19c82f107ae567a01cc125026200e4028c055247e064a01cc051007247440c68fc3018104c60278e6f01d200940ca813f024a060c031c63700c504960988125009d069eb0a80328263013c3cc8025003e06e403b402580a20604027813f004a1e6406c918500ba05fc0d083b4804b013c01280390261029e02a8109000900e60c1804f1cde03a40288181027e63240d0812323fa007c04581b32e8e0efc64b8f830106389a012c527009e0144012879901b20174c6d81a7082a1e3a012c0510302013c73780e9027e47440cf82e50352060ca31822b23fa00e40129569014e0fd419d90710b0e197c31b863900aa17d2041c5910105071e2fe8082838b1b0404141b98c0e18d20d3c6070389068e30381c8831b181c0e340058c4200120bec623000904ce3128004824f1474002410d8a420012083c523000903de321800481c3191c00240df8372001206bc5c90009034e2e58004817318b400240998c52001202ac5c3000900f602a803c811f1d9405c406781a6085a031c22b2ee90146027806300a21b7cb08810d032a39bc07480671759018e0278e6f01d258440578485083a5d240194051809e39bc0749611015e0b6c95d92110db200cc3a187450cf60fb41178e6f01d20934a55878b08da07343b885e0809f013c07480990dbe014400496ba80a30534b0a804f01d207b40c18181011e001402883f700661dfc03182c5003e0734343826304323fe409f408f87ee570c398808e81330264002804f01d207b40c1814d087a0fc41fb96670516060204cc051009e03a40f6818301ee0532028c04f01d205343988757015e569c6b3801f0106065487e817e809f585404c8033009e037c33a80e101061b042c581950c56041c48b851d21be1c542bf85b12792035c028834a81c32aac06f404fac2a0264019804f020e029428e87cf260e5b2c236857f29561c5438c80af0d820ccc04184c12779013eb0a8033032a0384027808281c3065404c9615029a00cc07086df0dc202bc33a91dd0a1a148c09381cd10b9049e70d834a81c30264b0a803301c200ec5d640f781ee1df204cc005029a18ec9b780af0cea049c36f843d0ef60fc407b8731030608040c680c1013205f474c4127829a4774286949f003e05fa04cc70104720264a4a86ff068a0724a3b87710c62113c0f792231a45041e0a686df0dc24ad405740e18a4e585401998a90106007c0bf81cd0b86038497086370a6a5b72070c4c52e6e514206fc14d2c2a00cc17281a9015e00ec3ab86650dc23a4c34f948326de1c5c18c820d01ee069a047c107010f1d5c0574069a8ea0602017c02f00c718dc31d80dc805f56c4074917501061644019936f015e1b04317871500d20ff42dd80872ace064a00bc0df026603a400b80831ed2580c0c1802f0f32023a00bc0af002e494c0334017802e494c0194017a2ea05fc0c080e9289e4c04136826708da11d400b94510ba649fc038813e802f45d40bf85b50302181c29381a9258a038409f80631d66049c8fc8639108e005a070d17502fe06a47ec85a10c7214bc0c18f950dc615fc2ca87e30346592206fc2e52179023ea29835880f7060406f808300f6001431d8a0526de04fc0578fd928a237741de82a680f70b9403d80af2eae4dba03dc51d0cea075c9b1801d004e0974070402f80f605340749175010618bc01780331ad202bc10385bb242900be1728f71005d01ee8ba80830c5e0b947b880e92b62164401986c10e360ccc0c992552ace46bc29785bb079a4d94a49808f00f508162c6819484070d9c737817121da0f6c0b983f12d250806100850d0a26) (ReplayFast.packedGroup 6 0x9c01591da802b007c2dd81d1000e18c404c8015006e0dd40c9982300523a44c034029800e18c401493e300c2058201bc6310b76636ca2b4015800e18bc00f8631002a4bccc22925a802b001c00f8631006600dc00a813f00b2061a00ac01f000e02643178033002a03bc03c8143007a007c09196b703c501e6135808d00f2048c4828537168e02fa01bc0070c6200cc04c803700fa016409f407d800e0264317801f006e00cc00a80ef04d6023403c8123120a2b940168537027602fa03cc1d9296206840c1954f030100de00f8143006e00f6849838302ae0d9439995e107d210440b84037803e048c0f18ae524b660d422c802c802b001c317801f0c6200cc04c80150a22050a00ac015007a0dd41f4954f07da0fc4165954b006d00f60eb81af1aa100560d08d3920f20472003d5d924aa001c01e814102a6005400f8f7123b5005601e925502a6050400a84632be5005622f801f007a3fec92a8153000e048c2dd80d5002a455403e88fd0a5201e41d382c0802b00cc0af831f01be034400a40df8b4e070c79840d583de065201ed255025600f48d740158286424c0ab4007800e49542dd80d5235e485400a803d04ea3baa06ad5950325034e0db8ae481a339bc0fe814d032a02fc32d86370c7602b429840c1a10a00ca05bc7990f161c1ca17407b805e06540748143014200bc07481430672041c38c86df2f7d00be00b80e9028605340179291030500be0a183d5029a03a4017807b02fd005e0a183d5002d026e3bf8757078a02ba043c17f00de01440a680870c6e064c02a8177220602bc3ab877f07e20fdc9d08180810f021ca28958b0baa07ac019405182120142043c055247d01be0bf94530082175201ac04f1cde03a40bf8427008a16d40378123023247e42868e45015e5aa4019848b28a600d2037c17f2af2175c019848b28a5018e0c1813f00c60492032c149025a0542022c06f0c6200843b880651cde02dc022817f0176043c043850101d60352022c0b9008a026c03740b7817218c4002804500de064c0a8806b1149019603780b9008a019404dc0df114901963188045000a02e40a880bb02ba0fdc03240878b1a043a037c021000a18cc0ca815b0322424c0c9812300de0594737818f010e03acba381c2810f18cc05c863100420654002815b032201bc0b28e6f031e0664849812f06ce01143b8819701ea4a649e985010cb2082c9bf406fa0f20d9cb62909901920b9c0cb40658efe021c3bf87310209011605c80650c760112032c637000a18cc3b880211cde1e3c1f88065032a056c0c8818f25320eac0cb40658ee218dc3c783f100de01940c9406f804218c405c806f013602ce020820081370014318815102fe0eac05d406f820200d41034065ae8e07a496f40458c6e02e4318863302ca00840a6819300ca00cc0ee98810089019631880b9000a01b40c9863302ca01fc131804511de4944347404582ba585c01ac04126fd00460e39296800b0014005c0e504120044003400584120dd400283e907e2001caa7800b085a08943378375000a001c06080b723f61a4445180d0801705ac0189483015e19b407180c1259500160058375016e0012005c66f000d00161048007000a57b472080d2800b06d40028007035a0192003c035000e054c9e24007804200141048007006602cc00580450d0e09ac04d40458e6e03f4037400b8166008400580490066073423e8045032101be0a6826b00fd00d607280490042043433a800b000e00cc104800501da0d948df80f502261e848db80b3013601bc23e826b006a0e22089c67530521bac23086a881db002c002813101da0436057800b006600840868e6f000a04c408980b30b6a01bc3ab92e32c3a0d940df406f809200cc0a6806f02d504c6013802b0cfa0192089d1f30cf656a2086c02100160124019800701ca08243d091b7015e083c0868339289e00ec13581c8821b03a40e0918e81430ce401d8e068017002c02480a104121e842dd8e25021a1c7453592ab004e15e2086ce2527f615e47c08a64820f0814074402fa2ea0e44017814c81eb0654077838080cb00b41708f770db615d403240d184360342079c021030503c690b8032800f0124003406f8166002c022400781ca082403787a102e200141ba8193000e60a433a850d2b6e01ca003c0af000e4a6a037c0e50412028400291b7016616d40cb817102e60dd407881b100de4be4337850d0db60b8414740f181ca082405091b7016605cc0088033008a026a037c0e502e205d41ba806f01e6571450580ae80df03940b8803302ea109c0bd847d1c6a02bc33a80f10b6617544098ca0808b03942e680050b6a01140cb95792b16048c03781e2808b03d41f8804481fb198c397838881eb00141358375008a10b41c382250246064c07a83ed033e3ff48fc86370a1a1b6c3a1923e81eb0b2c1f18af924f902ce05980f5015d035694c817a81670354087820902ba1d5c05940d581ca05ec010817f041205740028011006618ec06a96952cb903d633a820902ba001431d80f50a1a1b5436f81130f0103d6104800502ba18ec30585b301e102ce002820902ba18ec9b6400b8166553c072820901421e8400880330166026c010800501aa002c0b8863b1fb2037e0c9806b80e2071a005c0e5041202843d080110066086c13580df00fe)))) (q (q (ReplayFast.packedGroup 6 0x44f40394001800a00ac0e58021000206040ce8193005a14141f883bf317a585401980af0076513c13181e0805b00840a8877702ae0ce40c0852725324f4c00f826303ce4e646b680af0036020c7ca401f83fe0e1c17782f5025e0c5406d80910806207c3e14001804200ac022800b003e060c00b8193014a00fc13195092d5653b419982cb02720514215843107e208944df819f07be0d9400090e504ae00b201fd6150066513c057803f077e05ba01fc17f28a6012a00bc021002d007e83c800b0216064c0158045007e0134038801f06e6196c02087190c6e2b2c215404da126048c131826b27a600cc11281f103ee067c84882cb00f645aa01fc10b04c600ac022817304d600cc6b693992c26020c057866100360894042819a8057002c01581670042008c074800502aa042c005802101d241e4005802b004203a41ea81670326043c011826303aa00cc1df8d6d00de424c091803f0afe1984112920f01f2019c2d7403f822a51fc065869308da4dfc0698275163100ae00584db001600c4022800502360552005ce6f0042013402c802b00ae002c737804f028605340c083f700ae05fc0d49473213208940738227066a064c96f858328a600cc04d85db0ba218f401f82670111015e027814d027e009c034402b80b201340108e6f00fe01ac1ea8057212606f401594750165015e02c806b00fe01341b38e6f20f2023c0ae805702f5023e0c9909302465d1c83c8583006609a48498129007e0d9c73781c726fe1754b2e85b702e20694101818528e61fcc83e406b80fe0134047800b02a2055c0c9806b28aa048c9bf85d501a61ce4b2e803311de160a047c07f004e0134050815080ff01340108e6f0012023c03f8099014354e40a44099808a39bc0048193014201b203fc02100b2013404781931cde0d9c04c80c900fe028613180b13166160c0e381350e6a00ca04cc09900b1023e737800900b2029c0a8405980b206740108183017601340c9808f006641e4131826b02e602c4b0998b3026a1cd2047c0210306013405d8193011e0284a33814b00e2160a050c0bb0b9e5152047c04d0176064c2ea85d93102584a02cce6f0012009a026c021011e060c737805902e600240ce804d011e01640b980bb015a02d40c84059811e00840c1846d0142002c0ce805920f10286010808f03060b9404ac0bb0296535c013819c811f11b40108095001602840a8817f014e023c0bd40a79cde03240ae408f82a2030404786928143025423680a1014e00d401081952de6064a053c0130b0600ca050ce6f012a002c05080ad014e02d6236847d28e200ca056c46d2c2a55f40f640a782ca03240ad40a1804202542368005032602840ab907904c61a4c019807100250286002804508da028402cc26304d60162050ce6f00db064c1c083650e6601b41df924d201e0fc4b7482a12b8653d407b4095814202b42368021014e025405a8013038e00cc3498263298e009c09680b2812b39bc0138094816b00840538193004e5bcc059812d017a02d2059ce6f028e0524043836700ad029e09f8125045618dc32e865f28a2029c0e340ad81420084737815d027a05fc87b802702a1029e2bf922e814339bc0048021007202640328149053e0e1a04cc0210072424c73780210072032401540978092003204ac15702e605c40f99472810f41e4032838681033f1c965407b8a821a4a037c1c7021d018e011805d02120154a2b80a680a7042405391530f1d0146a6b818a80473c440038022808319841128429133d00d6236847d00a5008e011803506ce0e0c091807b008101360d59092806b008401a81cd0066122c0204035804600840318183032a014442e850d00de00d40a1804d018501be0108063008a060c0ca8109010e16cc055404180420144040819500c605fc0378045016601042d98109015a2172046c1c50e69020601184dd1cde070c2d380510066129c04b81c51ee9014602880211cde03a401183670706048c0c78007021e02cc03dd74703250136737802100f6060a011c023004e013203ed7670065018e737802101d2018c0ca4053a32a00ca026cf1100420604011815b1cde05540ab819d0326030c0ce929907e2056cb2e80a106ca5552011d857000e0544737815b02aa069c23e96a910ba47a4057400f818e031410892ac80130024006c0e506ea492c0068c79001e0444029804c801f00349d38c79056e00349d382db2b3231e415c8375001e05a407d95e905565d7a007c00d18f20dd492580e5022e0a04026400d85b63554072808b035e003c802800d014602540668aa10666008a006c0e5001e06bc1ba924b05b65664026811f022e0204006975f00fa0274046818902d1023615982af27e901f68ea8f6b02d101361ba924b05b65664a8c9115047a00340908080801f0dd49258111165e01340169115001e033a03cc021009d00260048d54804f001400ec37500520dfc003801d0246074c0d9974702ee09d41df8f9f00f200cc09a8dac803b01241ba801d030e009c0b9401d86ea00a40c98275003a01e6337828e80c3098c13580f080b31a4c019403d81ba049c31b9264806f010497f402b831a0572014c0210092060c1ba813f004f064c115842d07e2416a00fc08302e900769d48032802b199434394ab03a9001e22e8021000e1dc41b08015003a) (q (ReplayFast.packedGroup 5 0x5e2c6815a801f000425281928017002c0068193001200cca2780af09760002006c009006607146ec400b806609ac004817b0002064c2528012801300041dd800900020d748f280fe8013000400480050016059c0c98075004d002e3bb8009012e009a004c4db02aa043c02881550012002c08584da8017002c0198155004203a40ea90788017043c000800914b6059c0aa802101d2064c11b8633001641e41318d6d00de21cc06e400b82aa136c08780010012296c0b3863306ce0e0c83c812304c6064c0078d6d046e341c070806f10e5002622e80010042043c0c780e9006a064c1e6945502da12940ef40018016002426d80170002002c004818b0062073c8498155001a578ca3140178016000400484db039e424c01381548013002400e80170002025200ec01706fe000400481ab0016424c0ce9857001900260008017003e00b400e8009010d0076000802d002e41e40149479003a0522016c01f0052000400b8263005a009c131837f0072535ca9c815708da1a4c0f34039828e05249488186805b007c00b8001001200b40fa8146805b005c014812d0691007e000802d002e008c2938777005200e40c3833925324f4c0309079003d00e6c2b802d0002005c0c9802906fe05240f283ab02460fc4ba381c70106196c0cd8637003635d4057402d8046149c00b8029025a54e4849846d070e51ec131804306d60da401f8693006607e423a802d02f2053c0c287c7012652c2016c02702ad00a6014802d04c600e4011841d004d00e601682630052005c000813d001600340bd81f901e100b60168029002e000409e800b00720034ae9817a8073615cab6817a805b00a419c817b30ae0022014c01706fe000409e8151005a41e40ae82632ad20ccc19c817b0002018cbad94d8802f03cc0108001024a18dc01c8143002e05349b780af25324a441f881812b3a064a00bc0010072002c011801700520602020c0330027071c009808c807f0cec1148430805b02ec000813d21ee05fa000c00b0002008c02287a100ed00ae0309078800300ac000802d004200fc0208183029a4a440a14041805a064c020907904c61a4c8eb84a30cde027a020c02d007e00040158033008209ac0bd817102e6064c03882c5038a004c3414041a0f200b201fc001004200b4085804e805b0084000800b005600b40028f7102ae00140ce8181007e19d404082a5006607ec97681ba807f058c05786e1108a00ccb1e848b003500b6002800102c600acb0a8033005a02bc01d86e1289e098c9789508805b00140c08001008a01b40528005030200040ce804504c65aacb97867529da048c91c82a50766) (ReplayFast.packedGroup 4 0xf2005c37f000a079c131800905ca00040118d6d0202020c9cc865b015e18dc00d984b29b90016001837f000a06cc849400580160014015817a8017001400194d70056061a002c001000a00241e6834f0016003c019800d092e02bca27826316090036019800105ca0024213800d0106004c0e282630e2a04dc0ae8301060e1b7c05493fb05b2028c057805f0205003e8128000801700041a783cd0006002c141952e80170d9c00083cd00121c2c1c1988102d9001600183d50002008c002800b0c9e19341a2808704c60c1c180809d2876016a005c0010f32008c005805d00a5002e00286370002000c004820d0c163acc2868187079a557c8af82cb0dba45ac03e80ae800b4c4c00040038012000400280230f32064c52d80330006405c91194dd016e0ccc36f803b0e2d00160029615000a0394005815102c600041a780090066003c0ad80171c6a02bc0c983cd046e113c00c84bb038d006632d86372daa18ec28681b8801f0014072800103260d3ca848281014a011c31983cd046e22f422389bf2f6a044464c81a31456035c9fd80190155002e87d800500020d3c18082cb22be42441f8819f001608dc0c9400b889a1dc4b1a9092800b002c4a39079001e0024002800b02a2058c0e380830cb6004431b80b900aa02ac337812724e5))) (q (ReplayFast.packedGroup 2 0x240a88003029201940b1800d04c6523c04581db044a064c1e6844707e2520c0579751160a0102007c0490001002e1728027001600360028151000651e40a4400b800a00240a880030292002c0ad8017317e00dc11292df0325002e002815100060194004800b02c60dfc0f382631ada020c0e38011262e) (q (ReplayFast.packedGroup 1 0x60422e8033005e073400a80af07762aac0b64005800601e400180010042008c06c86330049000e000800315a6064a001c00b000a003c0ab8001069e) (ReplayFast.packedGroup 0 0x30ed60002001c3c10003001c010800300121c2c0028001004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39377 : (runProg 6 (evenMask 217) (s39377,get4 s39377 0) p39377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h48 h54 h58 h61 h64 h69 h84 h91 h94 h107 h108 h112 h116 h117 h118
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39377 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z714 7),Z5239,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1578 u27 27),Z6338,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2256,(R Z7283 u108 108),Z2256,Z2256⟩⟩,⟨⟨Z189,(R Z4042 u12 12),Z189,Z189⟩,⟨(R u84 Z902 84),Z5403,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1735,(R Z6674 u108 108),Z1735,Z1735⟩,⟨Z2576,(R Z7488 u116 116),Z2576,Z2576⟩⟩,⟨⟨Z386,(R Z4741 u12 12),Z386,Z386⟩,⟨(R (R Z1124 u94 94) u118 118),Z5664,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6879 u108 108) u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u117 Z2864 117),Z7679,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z574,(R Z4893 u12 12),Z574,Z574⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5856,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2032 48),(R Z7018 u108 108),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7825 u116 116),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z751 71),Z5287,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u91 Z1597 91),Z6418,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2344 u125 125),(R Z7339 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z291,Z4263,Z291,Z291⟩,⟨(R u91 (R u84 Z948 84) 91),Z5527,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1756,Z6764,Z1756,Z1756⟩,⟨(R Z2636 u179 179),(R Z7520 u116 116),(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨Z436,(R Z4785 u12 12),Z436,Z436⟩,⟨(R u71 Z1161 71),Z5700,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u117 Z1911 117),(R Z6899 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2914,(R Z7733 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z609,Z4947,Z609,Z609⟩,⟨(R u91 Z1375 91),Z5998,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2069,(R (R Z7133 u28 28) u108 108),Z2069,Z2069⟩,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z807 u112 112),Z5338,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1650,Z6522,Z1650,Z1650⟩,⟨(R Z2427 u43 43),(R Z7430 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R u71 Z319 71),Z4463,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5580,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1794,Z6798,Z1794,Z1794⟩,⟨Z2678,Z7567,Z2678,Z2678⟩⟩,⟨⟨Z473,(R Z4826 u12 12),Z473,Z473⟩,⟨(R Z1207 u20 20),Z5742,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1957,(R Z6936 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2953 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z646 u69 69),Z4999,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6102,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u121 Z2119 121),Z7201,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,Z5363,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z6594 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z7455,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z339 7),Z4641,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1067 117),Z5630,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1827,(R Z6841 u28 28),Z1827,Z1827⟩,⟨Z2830,Z7626,Z2830,Z2830⟩⟩,⟨⟨Z491,(R Z4854 u12 12),Z491,Z491⟩,⟨Z1228,Z5781,Z1228,Z1228⟩,⟨(R u7 Z1993 7),(R Z6978 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7768 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z682,Z5045,Z682,Z682⟩,⟨Z1485,(R Z6194 u28 28),Z1485,Z1485⟩,⟨(R Z2183 u108 108),(R Z7234 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z722 7),Z5252,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1582,(R Z6362 u28 28),Z1582,Z1582⟩,⟨Z2310,Z7295,Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4071,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z906 84),Z5409,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1740,(R (R Z6694 u108 108) u116 116),Z1740,Z1740⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7503,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4748 u12 12),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1129,Z5670,Z1129,Z1129⟩,⟨(R (R Z1869 u108 108) u116 116),Z6887,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2876,(R (R Z7693 u28 28) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z580,(R Z4901 u12 12),Z580,Z580⟩,⟨Z1322,Z5866,Z1322,Z1322⟩,⟨(R u48 Z2041 48),(R Z7049 u108 108),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3257,(R Z7837 u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z772,Z5298,Z772,Z772⟩,⟨Z1614,Z6450,Z1614,Z1614⟩,⟨(R u126 Z2380 126),(R (R Z7358 u28 28) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z295 u69 69),Z4307,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z961 91),Z5543,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1760,Z6779,Z1760,Z1760⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z7527 u28 28) u108 108),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z450,(R Z4789 u12 12),Z450,Z450⟩,⟨(R u71 Z1169 71),Z5707,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1925,Z6905,Z1925,Z1925⟩,⟨(R (R Z2927 u116 116) u118 118),(R (R Z7737 u28 28) u108 108),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z621,Z4967,Z621,Z621⟩,⟨(R u91 Z1384 91),(R Z6014 u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2078 u112 112),(R Z7159 u108 108),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z814 1),Z5346,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1654 u94 94),(R Z6538 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2441,Z7439,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z327 71),Z4505,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5587,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u107 Z1805 107),Z6818,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2691 u20 20),Z7587,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z479,(R Z4833 u12 12),Z479,Z479⟩,⟨(R u84 Z1213 84),Z5750,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1971 u118 118),Z6941,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7756 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z651 u69 69),Z5010,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1434 84),Z6126,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2126 121),Z7207,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z873,Z5371,Z873,Z873⟩,⟨(R u65 Z1704 65),Z6618,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),(R Z7459 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4691,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,Z5641,Z1079,Z1079⟩,⟨Z1831,(R (R Z6846 u28 28) u116 116),Z1831,Z1831⟩,⟨Z2850,Z7635,Z2850,Z2850⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4862 u12 12),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u57 Z1244 57),Z5823,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2007 71),Z6987,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7791 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z691,Z5054,Z691,Z691⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6226 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2188 u108 108),(R Z7246 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z5260,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u91 Z1586 91),Z6378,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7301,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z269,Z4111,Z269,Z269⟩,⟨Z915,Z5416,Z915,Z915⟩,⟨Z1746,Z6713,Z1746,Z1746⟩,⟨(R Z2611 u118 118),(R Z7508 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4772 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z5684,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1894 u53 53),(R Z6891 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2888,Z7697,Z2888,Z2888⟩⟩,⟨⟨Z589,Z4931,Z589,Z589⟩,⟨Z1338,Z5954,Z1338,Z1338⟩,⟨(R u48 Z2047 48),(R Z7097 u28 28),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3261 u125 125),(R (R Z7851 u108 108) u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z787,Z5306,Z787,Z787⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6486 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2393 126),(R Z7388 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4413,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1001 84),Z5560,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1764,Z6786,Z1764,Z1764⟩,⟨(R Z2665 u123 123),Z7531,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4797 u12 12),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1175 71),Z5715,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6913 u108 108),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),(R Z7743 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z628,Z4979,Z628,Z628⟩,⟨(R (R u91 Z1392 91) u123 123),Z6046,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2082 u112 112),Z7179,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),Z5352,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R Z6554 u28 28) u108 108),Z1659,Z1659⟩,⟨(R Z2451 u112 112),(R Z7445 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u71 Z331 71),Z4547,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1049 u53 53),Z5593,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1819,Z6824,Z1819,Z1819⟩,⟨(R u117 Z2761 117),(R Z7591 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z483,(R Z4841 u12 12),Z483,Z483⟩,⟨(R u84 Z1220 84),Z5765,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1976 u118 118),(R Z6949 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7760 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z657,Z5018,Z657,Z657⟩,⟨Z1439,Z6146,Z1439,Z1439⟩,⟨Z2145,(R Z7217 u28 28),Z2145,Z2145⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z3999 u12 12),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z887 u20 20),Z5379,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1717,Z6634,Z1717,Z1717⟩,⟨(R u121 Z2541 121),Z7469,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4721,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5652,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1835,Z6858,Z1835,Z1835⟩,⟨(R u117 Z2855 117),(R (R Z7648 u28 28) u108 108),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4867 u12 12),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1270 121),Z5829,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2016 71),(R Z6993 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3202 126),(R Z7806 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z701 u94 94),Z5198,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1553,Z6294,Z1553,Z1553⟩,⟨(R u107 Z2233 107),(R Z7251 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),Z5272,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u91 Z1591 91),(R Z6394 u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2334,Z7314,Z2334,Z2334⟩⟩,⟨⟨Z287,Z4215,Z287,Z287⟩,⟨(R (R Z941 u20 20) u27 27),Z5519,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1752,Z6752,Z1752,Z1752⟩,⟨Z2620,Z7514,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z427 65),(R Z4779 u12 12),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z5695,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1902,Z6895,Z1902,Z1902⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7718,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z596 u108 108),Z4941,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u91 Z1369 91),Z5974,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2057,(R Z7128 u28 28),Z2057,Z2057⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z798,Z5328,Z798,Z798⟩,⟨Z1640,Z6506,Z1640,Z1640⟩,⟨(R u48 Z2403 48),(R Z7413 u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u7 Z314 7),Z4439,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1008 84),Z5572,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1789 u43 43),Z6794,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2671,(R Z7548 u108 108),Z2671,Z2671⟩⟩,⟨⟨Z467,(R Z4816 u12 12),Z467,Z467⟩,⟨Z1197,Z5731,Z1197,Z1197⟩,⟨Z1951,Z6918,Z1951,Z1951⟩,⟨(R u57 Z2947 57),(R Z7747 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,Z4992,Z635,Z635⟩,⟨(R u91 Z1423 91),Z6074,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2093 57),(R Z7192 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3799,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),Z5358,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z6570,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2472 48),(R (R Z7449 u28 28) u108 108),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u7 Z335 7),Z4582,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1056 117),Z5611,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1823,Z6831,Z1823,Z1823⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7595 u28 28) u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z487,(R Z4847 u12 12),Z487,Z487⟩,⟨Z1224,Z5776,Z1224,Z1224⟩,⟨(R u7 Z1986 7),(R Z6967 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3043 u27 27) u43 43),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5034,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6174,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7229,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3413⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4027 u12 12),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z894 84),Z5392,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1724,Z6650,Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z7478,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4735 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,Z5658,Z1105,Z1105⟩,⟨Z1845,(R Z6865 u108 108),Z1845,Z1845⟩,⟨Z2859,(R Z7663 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z532 107),(R Z4882 u12 12),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5836,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u71 Z2022 71),(R Z6998 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,(R Z7814 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z705,Z5207,Z705,Z705⟩,⟨Z1562,Z6318,Z1562,Z1562⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z7260,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z716 7),Z5245,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u27 27),(R Z6342 u116 116),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u48 Z2259 48),(R (R Z7288 u108 108) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4043 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z903 84),Z5405,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1736,(R Z6682 u116 116),Z1736,Z1736⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7491 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z387,(R Z4743 u12 12),Z387,Z387⟩,⟨(R (R Z1126 u94 94) u118 118),Z5666,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1866 u108 108),Z6884,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2865 117),(R (R Z7683 u108 108) u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z575,(R Z4895 u12 12),Z575,Z575⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5860,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2035 48),(R Z7023 u108 108),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3245,(R (R Z7828 u108 108) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z754,Z5289,Z754,Z754⟩,⟨(R u91 Z1598 91),Z6422,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2345 u125 125),Z7348,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z292,Z4266,Z292,Z292⟩,⟨(R u84 Z950 84),Z5529,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1757,Z6765,Z1757,Z1757⟩,⟨(R Z2638 u179 179),(R Z7522 u28 28),(R Z2638 u179 179),(R Z2638 u179 179)⟩⟩,⟨⟨Z440,(R Z4786 u12 12),Z440,Z440⟩,⟨(R u71 Z1163 71),Z5701,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u117 Z1914 117),Z6900,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2924,(R Z7734 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z615,Z4949,Z615,Z615⟩,⟨(R u91 Z1378 91),Z6002,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2072,(R Z7134 u28 28),Z2072,Z2072⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z808 u112 112),Z5340,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1651,(R Z6526 u116 116),Z1651,Z1651⟩,⟨(R u107 Z2438 107),(R Z7432 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 Z320 71),Z4467,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5584,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u107 Z1796 107),Z6800,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2680,(R Z7568 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z476,(R Z4828 u12 12),Z476,Z476⟩,⟨(R u84 Z1209 84),Z5744,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1961,Z6937,Z1961,Z1961⟩,⟨(R u121 Z2961 121),(R Z7753 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z647 u69 69),Z5000,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u91 Z1430 91),Z6110,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7203,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,Z5367,Z864,Z864⟩,⟨(R u65 Z1700 65),Z6602,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z7456,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z340 7),Z4643,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1070 u69 69),Z5631,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1828,(R Z6843 u28 28),Z1828,Z1828⟩,⟨Z2832,(R Z7629 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z492,(R Z4857 u12 12),Z492,Z492⟩,⟨Z1232,Z5782,Z1232,Z1232⟩,⟨(R u7 Z1995 7),(R Z6980 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7783 u108 108),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z683,Z5046,Z683,Z683⟩,⟨Z1487,Z6198,Z1487,Z1487⟩,⟨(R Z2185 u108 108),Z7240,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z5253,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1583,Z6366,Z1583,Z1583⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7296,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z247,Z4079,Z247,Z247⟩,⟨Z907,Z5410,Z907,Z907⟩,⟨Z1741,(R Z6698 u108 108),Z1741,Z1741⟩,⟨Z2596,Z7504,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z396 1),(R Z4749 u12 12),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),Z5671,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6888,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2878,(R Z7694 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z583,(R Z4903 u12 12),Z583,Z583⟩,⟨Z1328,Z5867,Z1328,Z1328⟩,⟨Z2042,(R Z7058 u28 28),Z2042,Z2042⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7839 u108 108),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u48 Z774 48),Z5300,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6454 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2382 126),(R Z7375 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4311,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z997 84),Z5545,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1761,Z6781,Z1761,Z1761⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7528 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z457,(R Z4793 u12 12),Z457,Z457⟩,⟨(R u71 Z1171 71),Z5711,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1928,Z6906,Z1928,Z1928⟩,⟨(R Z2928 u118 118),(R (R Z7739 u28 28) u116 116),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z624,Z4971,Z624,Z624⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6022 u116 116),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2079,(R Z7169 u108 108),Z2079,Z2079⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z817 1),Z5347,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1655 u94 94),(R Z6542 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2443,(R Z7442 u116 116),Z2443,Z2443⟩⟩,⟨⟨(R u71 Z328 71),Z4511,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,Z5588,Z1023,Z1023⟩,⟨(R u107 Z1808 107),Z6820,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2692 u20 20),(R Z7588 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z480,(R Z4836 u12 12),Z480,Z480⟩,⟨(R u84 Z1215 84),Z5752,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1973 u118 118),(R Z6942 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z652,Z5011,Z652,Z652⟩,⟨(R u84 Z1435 84),(R Z6130 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2128 121),Z7209,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3868,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z882,Z5372,Z882,Z882⟩,⟨Z1706,(R Z6622 u116 116),Z1706,Z1706⟩,⟨(R Z2530 u53 53),Z7460,(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨(R u7 Z344 7),Z4699,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,Z5642,Z1082,Z1082⟩,⟨Z1832,(R Z6847 u28 28),Z1832,Z1832⟩,⟨(R u117 Z2852 117),Z7638,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R (R Z517 u12 12) u27 27) u43 43),(R Z4863 u12 12),(R (R (R Z517 u12 12) u27 27) u43 43),(R (R (R Z517 u12 12) u27 27) u43 43)⟩,⟨(R u57 Z1245 57),Z5825,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2010 71),(R Z6988 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z7798,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z693,Z5055,Z693,Z693⟩,⟨(R (R Z1497 u94 94) u125 125),Z6250,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u107 Z2226 107),Z7247,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z5266,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1588,Z6382,Z1588,Z1588⟩,⟨Z2325,Z7302,Z2325,Z2325⟩⟩,⟨⟨Z270,Z4115,Z270,Z270⟩,⟨Z917,Z5417,Z917,Z917⟩,⟨Z1749,Z6717,Z1749,Z1749⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7510 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4773 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z5685,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1897 u53 53),Z6892,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2897,Z7700,Z2897,Z2897⟩⟩,⟨⟨Z593,Z4935,Z593,Z593⟩,⟨(R Z1339 u94 94),Z5958,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2049,(R Z7108 u28 28),Z2049,Z2049⟩,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z790,Z5310,Z790,Z790⟩,⟨Z1637,(R Z6494 u28 28),Z1637,Z1637⟩,⟨(R u126 Z2394 126),Z7399,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4415,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1002 84),Z5561,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1765,Z6787,Z1765,Z1765⟩,⟨Z2667,Z7533,Z2667,Z2667⟩⟩,⟨⟨(R Z462 u12 12),(R Z4798 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1182,Z5716,Z1182,Z1182⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6915 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),(R (R Z7744 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z629,Z4983,Z629,Z629⟩,⟨(R (R u91 Z1393 91) u123 123),Z6054,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2083,Z7182,Z2083,Z2083⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),Z5353,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z6558 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2459 48),(R Z7446 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u71 Z332 71),Z4567,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,Z5595,Z1051,Z1051⟩,⟨Z1820,(R Z6825 u108 108),Z1820,Z1820⟩,⟨(R u117 Z2764 117),(R Z7592 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z484,(R Z4843 u12 12),Z484,Z484⟩,⟨(R u84 Z1221 84),Z5766,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1977,(R Z6955 u108 108),Z1977,Z1977⟩,⟨(R u57 Z3019 57),(R (R Z7761 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z663,Z5019,Z663,Z663⟩,⟨(R u84 Z1440 84),(R Z6154 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2151,(R Z7223 u108 108),Z2151,Z2151⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4002 u12 12),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z888 u20 20),Z5380,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1718,(R Z6638 u108 108),Z1718,Z1718⟩,⟨(R u121 Z2542 121),(R Z7472 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4723,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5653,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1836,(R Z6859 u108 108),Z1836,Z1836⟩,⟨Z2856,Z7652,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z525 91),(R Z4877 u12 12),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 Z1271 121),Z5830,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2018 71),(R Z6995 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),(R Z7808 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z702 u94 94),Z5200,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1555,Z6306,Z1555,Z1555⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7252 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),Z5275,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u91 Z1592 91),Z6398,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2336,Z7315,Z2336,Z2336⟩⟩,⟨⟨Z288,Z4235,Z288,Z288⟩,⟨(R (R Z942 u20 20) u27 27),Z5522,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1753,Z6753,Z1753,Z1753⟩,⟨Z2623,Z7516,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),(R Z4781 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z5696,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u117 Z1903 117),Z6896,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7719 u108 108),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z597 u108 108),Z4942,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u91 Z1370 91),Z5986,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2059,(R Z7130 u28 28),Z2059,Z2059⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z801,Z5332,Z801,Z801⟩,⟨Z1641,Z6510,Z1641,Z1641⟩,⟨(R u48 Z2404 48),Z7426,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u7 Z315 7),Z4447,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1010 84),Z5574,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1790 u43 43),Z6795,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2672,(R Z7553 u108 108),Z2672,Z2672⟩⟩,⟨⟨Z469,(R Z4820 u12 12),Z469,Z469⟩,⟨Z1202,Z5738,Z1202,Z1202⟩,⟨Z1952,Z6920,Z1952,Z1952⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7749 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z638,Z4994,Z638,Z638⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6078,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7193,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3800,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z5360,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z6574,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R Z7451 u28 28) u116 116),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z336 7),Z4583,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u117 Z1058 117),Z5615,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1824,Z6833,Z1824,Z1824⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7596 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z488,(R Z4848 u12 12),Z488,Z488⟩,⟨(R u84 Z1225 84),Z5777,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1987 7),Z6971,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R (R Z7765 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5035,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6178,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7230,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3415⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4030 u12 12),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z895,Z5394,Z895,Z895⟩,⟨Z1726,(R Z6658 u108 108),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7481 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4737 u12 12),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z5660,Z1108,Z1108⟩,⟨Z1848,(R Z6867 u116 116),Z1848,Z1848⟩,⟨Z2860,(R Z7669 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4889 u12 12),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u121 Z1279 121),Z5837,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2023 71),(R (R Z6999 u28 28) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7815 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z707 7),Z5223,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1563,Z6322,Z1563,Z1563⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7268 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z5248,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1580 91),Z6354,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z7289 u108 108),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z904 84),Z5406,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1738,Z6686,Z1738,Z1738⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7501,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4745 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5667,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z1867 u116 116),Z6885,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u117 Z2866 117),(R Z7684 u108 108),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z577,(R Z4896 u12 12),Z577,Z577⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5861,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2036,(R Z7029 u116 116),Z2036,Z2036⟩,⟨Z3246,(R Z7829 u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3611,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,Z5290,Z758,Z758⟩,⟨Z1603,(R Z6442 u116 116),Z1603,Z1603⟩,⟨(R Z2346 u125 125),(R Z7356 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z293,Z4295,Z293,Z293⟩,⟨(R u91 (R u84 Z952 84) 91),Z5530,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1758,Z6768,Z1758,Z1758⟩,⟨Z2655,(R Z7524 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z446,(R Z4787 u12 12),Z446,Z446⟩,⟨(R u71 Z1165 71),Z5705,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1919 u69 69),Z6902,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z7735 u28 28),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z618,Z4950,Z618,Z618⟩,⟨(R u91 Z1379 91),Z6006,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2075,(R (R Z7135 u28 28) u116 116),Z2075,Z2075⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z809 u112 112),Z5342,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1652,Z6530,Z1652,Z1652⟩,⟨(R u107 Z2439 107),Z7436,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u71 Z321 71),Z4473,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5585,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u107 Z1799 107),Z6801,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2683,(R Z7578 u28 28),Z2683,Z2683⟩⟩,⟨⟨Z477,(R Z4830 u12 12),Z477,Z477⟩,⟨Z1210,Z5745,Z1210,Z1210⟩,⟨Z1963,Z6939,Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R Z7754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z649 u69 69),Z5002,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1431 84),Z6114,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7204,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3850,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z869,Z5368,Z869,Z869⟩,⟨(R u65 Z1701 65),Z6610,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R Z7457 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4647,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,Z5638,Z1076,Z1076⟩,⟨Z1829,(R (R Z6844 u28 28) u108 108),Z1829,Z1829⟩,⟨(R Z2848 u53 53),(R Z7632 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z493,(R Z4858 u12 12),Z493,Z493⟩,⟨Z1235,Z5786,Z1235,Z1235⟩,⟨(R u7 Z1996 7),(R Z6982 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),(R Z7787 u108 108),(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z685,Z5049,Z685,Z685⟩,⟨Z1490,Z6202,Z1490,Z1490⟩,⟨(R Z2186 u108 108),Z7242,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z5256,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1584 91),Z6370,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7297 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z267,Z4091,Z267,Z267⟩,⟨Z908,Z5411,Z908,Z908⟩,⟨Z1743,(R Z6702 u116 116),Z1743,Z1743⟩,⟨(R (R Z2607 u116 116) u118 118),Z7506,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4750 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z5681,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1871,Z6889,Z1871,Z1871⟩,⟨Z2884,(R (R Z7695 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z584,Z4925,Z584,Z584⟩,⟨(R Z1336 u94 94),Z5868,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u48 Z2044 48),(R Z7072 u28 28),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3259 u123 123) u125 125),(R (R Z7844 u108 108) u116 116),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3633,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z779 u12 12),Z5301,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6462,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2384 126),(R Z7379 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R Z297 u69 69),Z4374,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z998 84),Z5546,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1762,(R Z6783 u28 28),Z1762,Z1762⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z7529 u28 28) u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z459,(R Z4794 u12 12),Z459,Z459⟩,⟨(R u71 Z1172 71),Z5712,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1931,Z6908,Z1931,Z1931⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z7741 u28 28),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z625,Z4973,Z625,Z625⟩,⟨(R (R u91 Z1390 91) u123 123),Z6030,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2080 u112 112),Z7173,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),Z5350,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1656 u94 94),(R Z6546 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u107 Z2444 107),Z7443,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u71 Z329 71),Z4535,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,Z5590,Z1044,Z1044⟩,⟨Z1814,Z6821,Z1814,Z1814⟩,⟨(R u117 Z2757 117),(R Z7589 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z481,(R Z4837 u12 12),Z481,Z481⟩,⟨Z1217,Z5762,Z1217,Z1217⟩,⟨(R Z1974 u118 118),(R Z6944 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7758 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z653,Z5013,Z653,Z653⟩,⟨(R u84 Z1437 84),Z6138,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2136,Z7210,Z2136,Z2136⟩,Z3384⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3975 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z883,Z5376,Z883,Z883⟩,⟨Z1712,Z6626,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z7462,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4703,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5645,Z1088,Z1088⟩,⟨Z1833,Z6856,Z1833,Z1833⟩,⟨(R u117 Z2853 117),(R Z7639 u108 108),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),(R Z4865 u12 12),(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5826,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u71 Z2012 71),(R Z6990 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7799 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z696,Z5056,Z696,Z696⟩,⟨(R (R Z1498 u94 94) u125 125),Z6258,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2228 107),(R Z7248 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z5267,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1589,(R Z6386 u108 108),Z1589,Z1589⟩,⟨Z2330,Z7308,Z2330,Z2330⟩⟩,⟨⟨Z285,Z4119,Z285,Z285⟩,⟨(R (R Z938 u20 20) u27 27),Z5509,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1750,Z6720,Z1750,Z1750⟩,⟨Z2613,(R Z7512 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),(R Z4774 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z5686,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1899,Z6893,Z1899,Z1899⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7707,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z594 u108 108),Z4936,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1340 u94 94),Z5962,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u48 Z2050 48),(R Z7114 u108 108),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,Z5312,Z795,Z795⟩,⟨Z1638,Z6498,Z1638,Z1638⟩,⟨(R Z2396 u112 112),Z7400,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u7 Z306 7),Z4427,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1004 84),Z5563,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1787 u43 43),Z6788,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2668,Z7534,Z2668,Z2668⟩⟩,⟨⟨(R Z464 u12 12),(R Z4813 u12 12),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1184,Z5729,Z1184,Z1184⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6916,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7745 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,Z4985,Z631,Z631⟩,⟨(R u91 Z1421 91),Z6058,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2089 57),Z7188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),Z5355,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R (R Z6562 u28 28) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u48 Z2461 48),(R Z7447 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4571,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u117 Z1053 117),Z5596,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1821,(R Z6827 u116 116),Z1821,Z1821⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7593 u28 28) u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z485,(R Z4844 u12 12),Z485,Z485⟩,⟨Z1222,Z5767,Z1222,Z1222⟩,⟨(R u7 Z1981 7),(R Z6957 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z7762 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5031,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1447,(R Z6162 u116 116),Z1447,Z1447⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7226,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3390⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4010 u12 12),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z891 84),Z5381,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1720,Z6642,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7474,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4731,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5655,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1837,(R Z6861 u116 116),Z1837,Z1837⟩,⟨Z2857,Z7655,Z2857,Z2857⟩⟩,⟨⟨(R u107 Z526 107),(R Z4878 u12 12),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5831,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u71 Z2019 71),(R Z6996 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z7810 u116 116),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z703 u94 94),Z5205,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1556,(R Z6310 u28 28),Z1556,Z1556⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z7253 u28 28) u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),Z5276,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1594,Z6406,Z1594,Z1594⟩,⟨Z2339,(R Z7322 u28 28),Z2339,Z2339⟩⟩,⟨⟨Z289,Z4245,Z289,Z289⟩,⟨(R u91 (R u84 Z945 84) 91),Z5524,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1754,Z6758,Z1754,Z1754⟩,⟨Z2632,Z7517,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z430 65),(R Z4782 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),Z5697,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u117 Z1905 117),(R Z6897 u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2912,Z7724,Z2912,Z2912⟩⟩,⟨⟨(R Z598 u108 108),Z4944,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u91 Z1372 91),(R Z5990 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2062,(R Z7131 u28 28),Z2062,Z2062⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z805,Z5335,Z805,Z805⟩,⟨Z1642,Z6514,Z1642,Z1642⟩,⟨(R u48 Z2409 48),Z7428,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u7 Z316 7),Z4451,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1013 84),Z5575,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1791 u43 43),(R Z6796 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2674,(R Z7557 u108 108),Z2674,Z2674⟩⟩,⟨⟨Z470,(R Z4821 u12 12),Z470,Z470⟩,⟨(R Z1203 u20 20),Z5740,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1954,(R Z6922 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2951 121),(R (R Z7750 u28 28) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z641,Z4996,Z641,Z641⟩,⟨(R u91 Z1426 91),(R Z6086 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2115 121),Z7196,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),Z5361,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z6586 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7452 u28 28),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z337 7),Z4587,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1060,Z5627,Z1060,Z1060⟩,⟨Z1825,(R Z6837 u116 116),Z1825,Z1825⟩,⟨(R (R u117 Z2771 117) u125 125),Z7617,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z489,(R Z4849 u12 12),Z489,Z489⟩,⟨(R u84 Z1226 84),Z5778,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1990 7),(R Z6972 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7766 u28 28) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z679,Z5042,Z679,Z679⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6186,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2171,Z7232,Z2171,Z2171⟩,Z3417⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4031 u12 12),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z897,Z5395,Z897,Z897⟩,⟨Z1729,(R Z6666 u116 116),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7482,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4738 u12 12),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,Z5661,Z1114,Z1114⟩,⟨Z1851,(R Z6874 u108 108),Z1851,Z1851⟩,⟨(R u117 Z2862 117),(R Z7674 u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z4891 u12 12),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u121 Z1280 121),Z5854,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2024,(R Z7000 u28 28),Z2024,Z2024⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7819 u108 108),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z710 7),Z5227,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u27 27),Z6330,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u48 Z2253 48),(R Z7274 u108 108),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),Z5250,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1581,Z6358,Z1581,Z1581⟩,⟨Z2295,Z7293,Z2295,Z2295⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4067,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z905 84),Z5407,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1739,(R Z6690 u108 108),Z1739,Z1739⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7502 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4746 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5669,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6886,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2868,(R Z7688 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z578,(R Z4897 u12 12),Z578,Z578⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5862,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2038 48),(R Z7033 u108 108),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3247,(R Z7833 u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3612,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u48 Z768 48),Z5291,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1606,Z6446,Z1606,Z1606⟩,⟨(R Z2347 u125 125),(R Z7357 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z294 u69 69),Z4305,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z958 91),Z5540,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1759,Z6774,Z1759,Z1759⟩,⟨Z2658,(R Z7526 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z447,(R Z4788 u12 12),Z447,Z447⟩,⟨(R u71 Z1167 71),Z5706,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1924,Z6903,Z1924,Z1924⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z7736 u28 28),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z620,Z4951,Z620,Z620⟩,⟨(R u91 Z1381 91),Z6010,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2077 u112 112),(R Z7136 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z810 u112 112),Z5344,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1653 u94 94),(R Z6534 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u107 Z2440 107),Z7438,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z322 71),Z4495,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5586,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u107 Z1802 107),(R Z6808 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2689 u20 20),(R Z7584 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z478,(R Z4832 u12 12),Z478,Z478⟩,⟨Z1212,Z5746,Z1212,Z1212⟩,⟨Z1965,Z6940,Z1965,Z1965⟩,⟨(R u121 Z2963 121),(R (R Z7755 u28 28) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z650 u69 69),Z5006,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1432,Z6122,Z1432,Z1432⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7206,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z871,Z5370,Z871,Z871⟩,⟨(R u65 Z1703 65),(R Z6614 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z7458,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4687,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,Z5640,Z1077,Z1077⟩,⟨Z1830,(R Z6845 u28 28),Z1830,Z1830⟩,⟨(R Z2849 u53 53),(R Z7633 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4860 u12 12),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u57 Z1242 57),Z5788,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),Z6983,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3119 u116 116) u123 123),Z7788,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨Z689,Z5050,Z689,Z689⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6218 u108 108),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2187,(R Z7244 u108 108),Z2187,Z2187⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z5257,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1585 91),Z6374,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7298,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z268,Z4103,Z268,Z268⟩,⟨Z909,Z5415,Z909,Z909⟩,⟨Z1744,(R Z6710 u116 116),Z1744,Z1744⟩,⟨(R (R Z2608 u116 116) u118 118),Z7507,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4768 u12 12),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z5682,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1893,Z6890,Z1893,Z1893⟩,⟨Z2885,(R Z7696 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z586,Z4929,Z586,Z586⟩,⟨(R Z1337 u94 94),Z5872,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u48 Z2045 48),(R Z7080 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7845 u108 108),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z785,Z5305,Z785,Z785⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6478 u108 108),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2391 126),(R Z7384 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4403,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z999 84),Z5549,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1763,Z6785,Z1763,Z1763⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7530 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z460,(R Z4796 u12 12),Z460,Z460⟩,⟨(R u71 Z1174 71),Z5714,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1937,Z6910,Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7742 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z626,Z4977,Z626,Z626⟩,⟨(R (R u91 Z1391 91) u123 123),Z6034,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2081 u112 112),(R Z7178 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),Z5351,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1658 u94 94),(R Z6550 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u107 Z2446 107),(R Z7444 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u71 Z330 71),Z4546,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1046 u53 53),Z5592,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1818,Z6823,Z1818,Z1818⟩,⟨(R u117 Z2758 117),(R Z7590 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z482,(R Z4839 u12 12),Z482,Z482⟩,⟨(R u84 Z1219 84),Z5763,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1975 u118 118),Z6945,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7759 u28 28) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨(R u84 Z1438 84),Z6142,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2140,(R Z7211 u108 108),Z2140,Z2140⟩,Z3385⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3983 u12 12),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z884,Z5377,Z884,Z884⟩,⟨Z1715,Z6630,Z1715,Z1715⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7466 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4707,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5650,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1834,Z6857,Z1834,Z1834⟩,⟨(R u117 Z2854 117),(R Z7641 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4866 u12 12),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 Z1268 121),Z5827,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2013 71),(R Z6992 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),(R Z7801 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z699 u94 94),Z5196,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1499 u125 125),(R Z6286 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2230 107),(R Z7249 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z5269,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1590 91),Z6390,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2332,Z7312,Z2332,Z2332⟩⟩,⟨⟨Z286,Z4207,Z286,Z286⟩,⟨(R Z940 u20 20),Z5513,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1751,Z6750,Z1751,Z1751⟩,⟨Z2619,Z7513,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z424 65),(R Z4778 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),Z5693,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u117 Z1900 117),Z6894,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7714 u108 108),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z595 u108 108),Z4940,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u91 Z1368 91),Z5970,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2053,(R Z7124 u108 108),Z2053,Z2053⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z796,Z5327,Z796,Z796⟩,⟨Z1639,Z6502,Z1639,Z1639⟩,⟨Z2401,Z7405,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z308 7),Z4431,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1007 84),Z5564,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,(R Z6791 u116 116),Z1788,Z1788⟩,⟨Z2669,Z7540,Z2669,Z2669⟩⟩,⟨⟨(R Z466 u12 12),(R Z4814 u12 12),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1191,Z5730,Z1191,Z1191⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6917,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),(R (R Z7746 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,Z4989,Z632,Z632⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z6062 u28 28),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u57 Z2091 57),Z7191,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z5357,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z6566 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u48 Z2463 48),(R Z7448 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z334,Z4581,Z334,Z334⟩,⟨Z1054,Z5606,Z1054,Z1054⟩,⟨Z1822,Z6830,Z1822,Z1822⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7594 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z486,(R Z4846 u12 12),Z486,Z486⟩,⟨Z1223,Z5774,Z1223,Z1223⟩,⟨(R u7 Z1984 7),(R Z6961 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R (R Z7763 u28 28) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5033,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1461,Z6166,Z1461,Z1461⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7227,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3412⟩⟩,⟨⟨⟨Z182,(R Z4026 u12 12),Z182,Z182⟩,⟨(R u84 Z892 84),Z5391,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1723,(R Z6646 u116 116),Z1723,Z1723⟩,⟨(R u121 Z2547 121),(R Z7475 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4734 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,Z5657,Z1103,Z1103⟩,⟨Z1838,Z6864,Z1838,Z1838⟩,⟨Z2858,(R Z7656 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z4881 u12 12),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5835,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u71 Z2021 71),(R (R Z6997 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3211,(R (R Z7813 u108 108) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z704 u94 94),Z5206,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1557,Z6314,Z1557,Z1557⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z7259,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z5286,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1595,(R Z6410 u28 28),Z1595,Z1595⟩,⟨(R Z2342 u125 125),Z7337,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z290,Z4247,Z290,Z290⟩,⟨(R u84 Z947 84),Z5526,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,Z6759,Z1755,Z1755⟩,⟨(R Z2635 u179 179),(R Z7518 u108 108),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4783 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z5699,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1909 117),Z6898,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2913,(R Z7729 u108 108),Z2913,Z2913⟩⟩,⟨⟨Z599,Z4946,Z599,Z599⟩,⟨(R u91 Z1373 91),Z5994,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2068,(R Z7132 u28 28),Z2068,Z2068⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z806 u112 112),Z5337,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1649,(R Z6518 u108 108),Z1649,Z1649⟩,⟨(R u48 Z2411 48),Z7429,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u7 Z317 7),Z4459,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1017 84),Z5579,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1793 107),Z6797,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2677,(R Z7563 u108 108),Z2677,Z2677⟩⟩,⟨⟨Z472,(R Z4824 u12 12),Z472,Z472⟩,⟨(R Z1205 u20 20),Z5741,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1955,Z6934,Z1955,Z1955⟩,⟨(R u121 Z2952 121),(R Z7751 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z644,Z4997,Z644,Z644⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z6094 u116 116),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u121 Z2117 121),Z7197,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),Z5362,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z6590,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7454,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z338 7),Z4631,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u117 Z1064 117),Z5629,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1826,(R Z6840 u28 28),Z1826,Z1826⟩,⟨Z2825,(R Z7623 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z490,(R Z4853 u12 12),Z490,Z490⟩,⟨(R u84 Z1227 84),Z5780,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1992 7),Z6973,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7767 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z680,Z5044,Z680,Z680⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6190,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2180,Z7233,Z2180,Z2180⟩,Z3418⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4041 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z901 84),Z5396,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1734,Z6670,Z1734,Z1734⟩,⟨Z2560,(R Z7485 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z370 71),(R Z4739 u12 12),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),Z5662,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1857,(R Z6876 u116 116),Z1857,Z1857⟩,⟨(R u117 Z2863 117),(R Z7678 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z573,(R Z4892 u12 12),Z573,Z573⟩,⟨Z1288,Z5855,Z1288,Z1288⟩,⟨Z2030,(R Z7005 u108 108),Z2030,Z2030⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7823 u108 108),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z713 7),Z5233,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1577,(R Z6334 u108 108),Z1577,Z1577⟩,⟨(R u48 Z2254 48),(R Z7279 u108 108),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39377 ok39377)
