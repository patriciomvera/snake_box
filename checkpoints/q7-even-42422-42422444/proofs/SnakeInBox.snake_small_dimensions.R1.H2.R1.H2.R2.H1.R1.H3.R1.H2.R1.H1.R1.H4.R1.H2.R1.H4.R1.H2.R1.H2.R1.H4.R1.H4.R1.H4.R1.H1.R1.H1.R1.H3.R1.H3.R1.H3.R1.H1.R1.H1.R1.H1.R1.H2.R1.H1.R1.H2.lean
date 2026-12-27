import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644137080) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 9150485879449511854132) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1130491477332590612) (lf 1663051) (lf 1663051)) (node (lf 1157561459784024256) (lf 108864402407486) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 9731907717) (lf 8855247886883911794712) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125901) (lf 8855464076158700388406) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101255881) (lf 1130534359494672422) (lf 15101255881) (lf 15101255881)) (lf 3178801)) (node (node (lf 10403111059) (lf 1116991674104348724) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675319459988) (lf 9150611991234194735176) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1099004218327990436) (lf 7010438362724686807048) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3285391)) (node (node (lf 85772310036618) (lf 8855247897879028072492) (lf 85772310036618) (lf 85772310036618)) (node (lf 1597507) (lf 15436824702) (lf 1597507) (lf 1597507)) (node (lf 811059) (lf 104463671476246) (lf 811059) (lf 811059)) (lf 12080701492))) (node (node (node (lf 1335429) (lf 15436873867) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 1026943872423198772) (lf 15369347237) (lf 15369347237)) (node (lf 7449731147) (lf 16845553686) (lf 7449731147) (lf 7449731147)) (node (lf 3178761) (lf 15972810832) (lf 3178761) (lf 3178761))) (node (node (lf 1155085) (lf 9150449835259330035736) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 15033958464) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066907) (lf 138000521101360) (lf 122610245066907) (lf 122610245066907)) (lf 3473723)) (node (node (lf 99516071190661) (lf 126456723374144) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 136353804124246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642341) (lf 9127657480) (lf 66528037642341) (lf 66528037642341)) (lf 3219847)) (node (node (lf 846764701413179532) (lf 900814491930394668) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 6778560579) (lf 1080990369707851876) (lf 6778560579) (lf 6778560579)) (node (lf 1728691) (lf 91270202834976) (lf 1728691) (lf 1728691)) (lf 119858982379574))) (node (node (node (lf 2483101701) (lf 15436070923) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 8412580088802280210486) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396716465226540187664) (lf 1130514567479771162) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3326223) (lf 108858631127110) (lf 3326223) (lf 3326223))) (node (node (lf 1187975) (lf 1035945572240637976) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 1080987068757049408) (lf 11879686289) (lf 11879686289)) (node (lf 123710025162959) (lf 16846274670) (lf 123710025162959) (lf 123710025162959)) (lf 3195211)) (node (node (lf 84023517546404981246148614) (lf 15302099044) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523358271) (lf 15301689444) (lf 8523358271) (lf 8523358271)) (node (lf 69826572574827) (lf 91268860657676) (lf 69826572574827) (lf 69826572574827)) (lf 126454038847512)) (node (node (lf 1297071879269629976) (lf 123156845903916) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12027664488512300269574) (lf 136347898544234) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781943) (lf 11006509092) (lf 16577781943) (lf 16577781943)) (lf 123158187737099))) (node (node (node (lf 13221798021) (lf 119857237655576) (lf 13221798021) (lf 13221798021)) (node (lf 7181033515) (lf 15436529718) (lf 7181033515) (lf 7181033515)) (node (lf 1761367) (lf 16443015204) (lf 1761367) (lf 1761367)) (lf 3211553)) (node (node (lf 9731940489) (lf 9150666008041444212760) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 15436677192) (lf 12282405043) (lf 12282405043)) (node (lf 15504023779) (lf 134703462809670) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 1261025489527685140) (lf 126459139293284) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926223028256) (lf 119861129592918) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129856913457) (lf 96766955749396) (lf 62129856913457) (lf 62129856913457)) (lf 136349911933048)) (node (node (lf 1008911880453030032) (lf 8412535051706494795828) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1646665) (lf 137997836943368) (lf 1646665) (lf 1646665)) (node (lf 2105533) (lf 7010555475006696325162) (lf 2105533) (lf 2105533)) (lf 109960223506504)))) (node (node (node (node (lf 548869) (lf 1117010364392734806) (lf 548869) (lf 548869)) (node (lf 55528357404677) (lf 15033860148) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410416439491) (lf 16442884116) (lf 120410416439491) (lf 120410416439491)) (node (lf 3219847) (lf 12751536190) (lf 3219847) (lf 3219847))) (node (node (lf 110511187435657) (lf 7379517368183718068248) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 1080963973644107830) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430052505) (lf 1130512369530224682) (lf 14430052505) (lf 14430052505)) (lf 3326257)) (node (node (lf 14161240211) (lf 12215091254) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 1117019164847833160) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 131407143526567) (lf 87970057289736) (lf 131407143526567) (lf 131407143526567)) (lf 3482023)) (node (node (lf 88521223397525) (lf 8412535047308448284716) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 126459139850340) (lf 5033746499) (lf 5033746499)) (node (lf 2056437) (lf 10066984982) (lf 2056437) (lf 2056437)) (lf 119858848161844))) (node (node (node (lf 1335431) (lf 1080989262411497479) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 8855464075059188760628) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893198023) (lf 137998776270870) (lf 13893198023) (lf 13893198023)) (node (lf 3293449) (lf 882809987549134910) (lf 3293449) (lf 3293449))) (node (node (lf 95118293082253) (lf 8855337958876459368472) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 131954281152576) (lf 7449600047) (lf 7449600047)) (node (lf 1126021967331868826) (lf 16845881406) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3440961)) (node (node (lf 810733705035423890) (lf 105563586281536) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 172627486720026) (lf 1884378) (lf 172627486720026) (lf 172627486720026)) (node (lf 1621357445551784008) (lf 7453340364479616499720) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3408255)) (node (node (lf 6375612447) (lf 15436447788) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 1117018059967381604) (lf 125907571876035) (lf 125907571876035)) (node (lf 2007221) (lf 111061412429856) (lf 2007221) (lf 2007221)) (lf 126456052146230))) (node (node (node (lf 4630618117) (lf 136348770959466) (lf 4630618117) (lf 4630618117)) (node (lf 11879637129) (lf 9150449851752004452406) (lf 11879637129) (lf 11879637129)) (node (lf 5839151171) (lf 1130534358689366042) (lf 5839151171) (lf 5839151171)) (lf 3227927)) (node (node (lf 113259362467974) (lf 1026943870544150552) (lf 113259362467974) (lf 113259362467974)) (node (lf 12953460881) (lf 1026926276613275712) (lf 12953460881) (lf 12953460881)) (node (lf 123160269373646) (lf 138001460625470) (lf 123160269373646) (lf 123160269373646)) (lf 3211601)) (node (node (lf 118209782145171) (lf 16644276344) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 1884266) (lf 8523341871) (lf 8523341871)) (node (lf 69826438324303) (lf 792710507210866700) (lf 69826438324303) (lf 69826438324303)) (lf 98966515908615)) (node (node (lf 88521223381137) (lf 1026915280154820652) (lf 88521223381137) (lf 88521223381137)) (node (lf 118211393167559) (lf 1130494775062216712) (lf 118211393167559) (lf 118211393167559)) (node (lf 206716307161192) (lf 104464745218086) (lf 206716307161192) (lf 206716307161192)) (lf 1116998270033264704))) (node (node (node (lf 188423) (lf 1080949682677350424) (lf 188423) (lf 188423)) (node (lf 11476942986) (lf 981902378725457974) (lf 11476942986) (lf 11476942986)) (node (lf 12618104419007622332438) (lf 1130525563267301412) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178789)) (node (node (lf 11879456905) (lf 819749700650844204) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 13422805064) (lf 12282388627) (lf 12282388627)) (node (lf 15504007331) (lf 134703731245130) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 10268893333) (lf 15436316798) (lf 10268893333) (lf 10268893333)) (node (lf 106115691421873) (lf 1026938371241181270) (lf 106115691421873) (lf 106115691421873)) (node (lf 1657386792662138928) (lf 111060607123476) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 11543830572)) (node (node (lf 3422855203) (lf 105565196386356) (lf 3422855203) (lf 3422855203)) (node (lf 57729796874311) (lf 1130494775330652172) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153058959936815292) (lf 7305766430581369323562) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 1835143)))) (node (node (node (node (lf 548875) (lf 14630600711) (lf 548875) (lf 548875)) (node (lf 10773348927598900822020) (lf 131953475846196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 981897982089117834) (lf 1130514567077117972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3293443) (lf 13154189380) (lf 3293443) (lf 3293443))) (node (node (lf 106507) (lf 819738703521300504) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 109964048269376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711950489) (lf 138000118644778) (lf 16711950489) (lf 16711950489)) (lf 3473717)) (node (node (lf 1677893637) (lf 126456052285494) (lf 1677893637) (lf 1677893637)) (node (lf 105015642742935) (lf 109959619362888) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407143297191) (lf 7305676339897124077576) (lf 131407143297191) (lf 131407143297191)) (lf 3375481)) (node (node (lf 103914386186389) (lf 105564659515436) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235326147) (lf 125359358984292) (lf 15235326147) (lf 15235326147)) (node (lf 2023651) (lf 8191210135125922136086) (lf 2023651) (lf 2023651)) (lf 1116991672695062580))) (node (node (node (lf 1597579) (lf 1117018061242564708) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 126455917822004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 1130493676758532122) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 104460584615998) (lf 3244301) (lf 3244301))) (node (node (lf 774698310208405636) (lf 15033630744) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446957) (lf 8855401031261475225664) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826911) (lf 16443326538) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 1237015) (lf 123158725361736) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1785982) (lf 12953559213) (lf 12953559213)) (node (lf 1630363545429098538) (lf 7305793433487435923464) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85772108619800)) (node (node (lf 4228112407) (lf 963864885371519020) (lf 4228112407) (lf 4228112407)) (node (lf 1026930679425286276) (lf 131956831289450) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121147447) (lf 130852622024736) (lf 8121147447) (lf 8121147447)) (lf 1116992772206690358))) (node (node (node (lf 10000343173) (lf 131950724497520) (lf 10000343173) (lf 10000343173)) (node (lf 96768164659336) (lf 1035937877672394806) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430134419) (lf 16845635616) (lf 14430134419) (lf 14430134419)) (lf 3424537)) (node (node (lf 3288473613) (lf 8855464059666025971736) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564863632) (lf 1080969471202246720) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101321377) (lf 1103490773510832196) (lf 15101321377) (lf 15101321377)) (lf 3342673)) (node (node (lf 963870386017198214) (lf 1080981568782991446) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12886466742) (lf 16107044970) (lf 12886466742) (lf 12886466742)) (node (lf 132507192058063) (lf 891789699013197836) (lf 132507192058063) (lf 132507192058063)) (lf 100066028249142)) (node (node (lf 123705863938193) (lf 1080990365949755436) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007486173379) (lf 16845438984) (lf 127007486173379) (lf 127007486173379)) (node (lf 17249018103) (lf 11140726822) (lf 17249018103) (lf 17249018103)) (lf 963880277192015879))) (node (node (node (lf 1237127) (lf 6715389545532692463640) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 123159933534262) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967038151) (lf 16443031590) (lf 14967038151) (lf 14967038151)) (lf 3227943)) (node (node (lf 1543675923) (lf 864790094971142196) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 1080983770759037000) (lf 169328347856932) (lf 169328347856932)) (node (lf 57731139018789) (lf 16442523728) (lf 57731139018789) (lf 57731139018789)) (lf 3211625)) (node (node (lf 88520954912905) (lf 131951865348208) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557105825) (lf 131956429504624) (lf 106115557105825) (lf 106115557105825)) (node (lf 140753663541484) (lf 130851816718356) (lf 140753663541484) (lf 140753663541484)) (lf 119858311290924)) (node (node (lf 12013838499) (lf 8412580087702768582708) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 1130507969470382092) (lf 44535120437257) (lf 44535120437257)) (node (lf 1720444884563509310) (lf 891806191687614506) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 15301959780)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630838398) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 8855401024664405458996) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005711) (lf 1130494776001740822) (lf 6376005711) (lf 6376005711)) (node (lf 3482023) (lf 13556645962) (lf 3482023) (lf 3482023))) (node (node (lf 1155211) (lf 1008911879848329240) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 1035937878343483456) (lf 3288719399) (lf 3288719399)) (node (lf 136354475983000) (lf 1130507971886301232) (lf 136354475983000) (lf 136354475983000)) (lf 3522871)) (node (node (lf 99516071190675) (lf 900825489059938368) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161190) (lf 14631485526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1071983720075411622) (lf 108860778528776) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473785)) (node (node (lf 720662262378037388) (lf 864785694911365164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 131956428636266) (lf 14161633475) (lf 14161633475)) (node (lf 2056403) (lf 104463939911706) (lf 2056403) (lf 2056403)) (lf 900819990092513334))) (node (node (node (lf 7158066364012550996100) (lf 131956831510640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 105565330604086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843385361) (lf 16845586458) (lf 62127843385361) (lf 62127843385361)) (node (lf 3211535) (lf 909834883848290372) (lf 3211535) (lf 3211535))) (node (node (lf 385035) (lf 131951596797976) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 119859653197888) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1576329145188204574) (lf 16846143582) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3227975)) (node (node (lf 47832447000599) (lf 1117002669220626504) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 16107962480) (lf 12684992669) (lf 12684992669)) (node (lf 16175177901) (lf 81373255860236) (lf 16175177901) (lf 16175177901)) (lf 900803497418096664)) (node (node (lf 35736342749209) (lf 1080983768879988780) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 131956831404144) (lf 1630279) (lf 1630279)) (node (lf 16712130791) (lf 7010555471708161441828) (lf 16712130791) (lf 16712130791)) (lf 100064887291958))) (node (node (node (lf 11074117765) (lf 864776900563173400) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (node (lf 680005) (lf 1130534359092019232) (lf 680005) (lf 680005)) (lf 3277083)) (node (node (lf 5435957257) (lf 126454038773784) (lf 5435957257) (lf 5435957257)) (node (lf 3557187619) (lf 117661166649416) (lf 3557187619) (lf 3557187619)) (node (lf 7181475939) (lf 1130514570432561222) (lf 7181475939) (lf 7181475939)) (lf 3162463)) (node (node (lf 13745439023113) (lf 136354072854648) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564854) (lf 16107159664) (lf 1564854) (lf 1564854)) (node (lf 131957436235982) (lf 87970862596116) (lf 131957436235982) (lf 131957436235982)) (lf 125354795368455)) (node (node (lf 123708011454609) (lf 1080958477025542188) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 1130514566271811592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 882796793409601574) (lf 2056429) (lf 2056429)) (lf 1026930675263766600))) (node (node (node (lf 9739988966106397196292) (lf 774702707247513624) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 119858982273078) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577650839) (lf 1130514568285077542) (lf 16577650839) (lf 16577650839)) (lf 3195179)) (node (node (lf 10134659219) (lf 123157383184436) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574692) (lf 126458871218248) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1603338648727093284) (lf 138004682096744) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391851)) (node (node (lf 720660063086346376) (lf 98967589650476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1153027620231151776) (lf 1080989269525135460) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 140753663541424) (lf 6125039690877872898070) (lf 140753663541424) (lf 140753663541424)) (lf 1116987274916986924)) (node (node (lf 15235080355) (lf 1008916279773954100) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 137998105182220) (lf 110514274869385) (lf 110514274869385)) (node (lf 17249018049) (lf 855780693203468336) (lf 17249018049) (lf 17249018049)) (lf 16107266160))))) (node (node (node (node (node (lf 90117) (lf 1138814) (lf 90117) (lf 90117)) (node (lf 55528357404707) (lf 900818889976905780) (lf 55528357404707) (lf 55528357404707)) (node (lf 1486230763019452426) (lf 1130494775867523092) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3162371) (lf 111063425695806) (lf 3162371) (lf 3162371))) (node (node (lf 10268778629) (lf 9150395792063801491480) (lf 10268778629) (lf 10268778629)) (node (lf 97318390243469) (lf 1026920779055136822) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711950551) (lf 1130500274902138922) (lf 16711950551) (lf 16711950551)) (lf 3211569)) (node (node (lf 12013723795) (lf 98966516514868) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1026930674659786824) (lf 1499191) (lf 1499191)) (node (lf 9003074083391570215076) (lf 7453160220494521352200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309935)) (node (node (lf 119857237680266) (lf 810742499382820908) (lf 119857237680266) (lf 119857237680266)) (node (lf 4765294659) (lf 131956025983082) (lf 4765294659) (lf 4765294659)) (node (lf 679987) (lf 107762206408726) (lf 679987) (lf 679987)) (lf 12080021515))) (node (node (node (lf 1597573) (lf 15033524330) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 126458871054388) (lf 12148056197) (lf 12148056197)) (node (lf 6375989319) (lf 1130507970141470742) (lf 6375989319) (lf 6375989319)) (node (lf 3211529) (lf 15972810856) (lf 3211529) (lf 3211529))) (node (node (lf 9887652990688889487364) (lf 864774699795087384) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 125357211287616) (lf 7449468971) (lf 7449468971)) (node (lf 122610245001371) (lf 1130525564072607792) (lf 122610245001371) (lf 122610245001371)) (lf 3522875)) (node (node (lf 99516339626117) (lf 105563586117696) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228276267) (lf 14362329174) (lf 4228276267) (lf 4228276267)) (node (lf 62129454227529) (lf 130851011411976) (lf 62129454227529) (lf 62129454227529)) (lf 3416479)) (node (node (lf 2214846491) (lf 117659287601196) (lf 2214846491) (lf 2214846491)) (node (lf 6778593349) (lf 1117019166726881380) (lf 6778593349) (lf 6778593349)) (node (lf 9224480056518695862450) (lf 747685504442744864) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026920777309929479))) (node (node (node (lf 4630585349) (lf 15436177534) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1035933479625818166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 137999044706330) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 1071965570348154950) (lf 3178773) (lf 3178773))) (node (node (lf 1695889) (lf 8855401009271242670104) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 1035953271506501696) (lf 16174686381) (lf 16174686381)) (node (lf 122610245099727) (lf 1130511271360757822) (lf 122610245099727) (lf 122610245099727)) (lf 3244363)) (node (node (lf 84023517546408279781031942) (lf 1884316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211743) (lf 131956697071716) (lf 35738356211743) (lf 35738356211743)) (node (lf 62129856929871) (lf 7010528436916257636364) (lf 62129856929871) (lf 62129856929871)) (lf 1116976279532273688)) (node (node (lf 1297071879269629968) (lf 1080987067414872108) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 113812943986883) (lf 1130480481410842632) (lf 113812943986883) (lf 113812943986883)) (node (lf 16577650871) (lf 11006705700) (lf 16577650871) (lf 16577650871)) (lf 126456723234880))) (node (node (node (lf 7231862348606289805445) (lf 1026906487148806168) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 12214681654) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232641372183) (lf 16845668388) (lf 52232641372183) (lf 52232641372183)) (lf 3244321)) (node (node (lf 10805715085) (lf 1080947481909264408) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 13422641224) (lf 12148170915) (lf 12148170915)) (node (lf 15369789635) (lf 1130534361642156102) (lf 15369789635) (lf 15369789635)) (lf 3342687)) (node (node (lf 1261021641035644936) (lf 1080989265364385892) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1441187619047604256) (lf 119861129756758) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129856716849) (lf 104463537258516) (lf 62129856716849) (lf 62129856716849)) (lf 136349911965816)) (node (node (lf 1335331) (lf 8855256909476329340980) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1130534357481406472) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007277) (lf 792726999885283370) (lf 2007277) (lf 2007277)) (lf 14362402902)))) (node (node (node (node (lf 286727) (lf 1117010364661170262) (lf 286727) (lf 286727)) (node (lf 55528894275589) (lf 125356405981236) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263322349706) (lf 16845537300) (lf 113263322349706) (lf 113263322349706)) (node (lf 3227907) (lf 130854635290686) (lf 3227907) (lf 3227907))) (node (node (lf 13490069641) (lf 100065759117336) (lf 13490069641) (lf 13490069641)) (node (lf 6936768500368374268044) (lf 100064014712886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711868569) (lf 1130514568553513002) (lf 16711868569) (lf 16711868569)) (lf 3375413)) (node (node (lf 7748434236364146507923) (lf 119858982518838) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 126457259999304) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 127008828350631) (lf 91268592222216) (lf 127008828350631) (lf 127008828350631)) (lf 3359091)) (node (node (lf 88521223397517) (lf 819749697295401004) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 125359358820452) (lf 13356277955) (lf 13356277955)) (node (lf 2007267) (lf 122055857782806) (lf 2007267) (lf 2007267)) (lf 1026919677798285319))) (node (node (node (lf 1597575) (lf 1080989263955099748) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1026919679543509044) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966972619) (lf 1130525562327777302) (lf 14966972619) (lf 14966972619)) (node (lf 3326217) (lf 891817185193279550) (lf 3326217) (lf 3326217))) (node (node (lf 95118293049477) (lf 900803496814116888) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 1126021967331803290) (lf 16443277380) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522881)) (node (node (lf 810731505810817156) (lf 13423050824) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 172627486654490) (lf 1785962) (lf 172627486654490) (lf 172627486654490)) (node (lf 1621361844068098120) (lf 855758701360300040) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3441023)) (node (node (lf 2080595991) (lf 131952938975276) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 125352782151780) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023543) (lf 10738073632) (lf 2023543) (lf 2023543)) (lf 100064887128118))) (node (node (node (lf 2483200005) (lf 9329164394) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 864791192469504054) (lf 11879620745) (lf 11879620745)) (node (lf 5839151123) (lf 1130496975696117792) (lf 5839151123) (lf 5839151123)) (lf 3277079)) (node (node (lf 1187857) (lf 1080987066072694808) (lf 1187857) (lf 1187857)) (node (lf 16174817457) (lf 126456722964544) (lf 16174817457) (lf 16174817457)) (node (lf 123160269340878) (lf 1130525565012131902) (lf 123160269340878) (lf 123160269340878)) (lf 3244369)) (node (node (lf 819738705199775878) (lf 1278078) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341855) (lf 16108011632) (lf 8523341855) (lf 8523341855)) (node (lf 69826438324271) (lf 104463000387596) (lf 69826438324271) (lf 69826438324271)) (lf 98966516588596)) (node (node (lf 106113677893785) (lf 8855464070661142249516) (lf 106113677893785) (lf 106113677893785)) (node (lf 127007486189767) (lf 1130496974085505032) (lf 127007486189767) (lf 127007486189767)) (node (lf 206716307161192) (lf 107763280150566) (lf 206716307161192) (lf 206716307161192)) (lf 105562445430848))) (node (node (node (lf 319495) (lf 1116978479696379928) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1035945574253903926) (lf 1417261) (lf 1417261)) (node (lf 14967038163) (lf 1130534359360454692) (lf 14967038163) (lf 14967038163)) (lf 3227941)) (node (node (lf 11879587985) (lf 11544002604) (lf 11879587985) (lf 11879587985)) (node (lf 819754100241744018) (lf 8412679177889687191624) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1035953273856082082) (lf 138002266128458) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457381)) (node (node (lf 88520954929289) (lf 131951865233514) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691421857) (lf 126458199523414) (lf 106115691421857) (lf 106115691421857)) (node (lf 1657386792259289136) (lf 9932767252) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 11543085067)) (node (node (lf 2886000675) (lf 7896071253637961613364) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 1130496974353940492) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438225983) (lf 7453340383171314171946) (lf 69826438225983) (lf 69826438225983)) (lf 1835147)))) (node (node (node (node (lf 286739) (lf 14630871146) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 136351522422836) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 1130534358286712852) (lf 1695823) (lf 1695823)) (node (lf 3318163) (lf 13288210502) (lf 3318163) (lf 3318163))) (node (node (lf 221195) (lf 105563317338136) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 981894682815037504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711753881) (lf 1130534359763107882) (lf 16711753881) (lf 16711753881)) (lf 3522869)) (node (node (lf 3556974613) (lf 100066027978806) (lf 3556974613) (lf 3556974613)) (node (lf 135802505322663) (lf 9150666034429723279432) (lf 135802505322663) (lf 135802505322663)) (node (lf 135805189808295) (lf 7010555456314998652936) (lf 135805189808295) (lf 135805189808295)) (lf 3408249)) (node (node (lf 88521223348365) (lf 981890283426283564) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 15436873834) (lf 13624729795) (lf 13624729795)) (node (lf 2023635) (lf 855766399552307222) (lf 2023635) (lf 2023635)) (lf 1116991672963498036))) (node (node (node (lf 1335443) (lf 15436177514) (lf 1335443) (lf 1335443)) (node (lf 1324083581831888902) (lf 9150666023434607001652) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 16040845519) (lf 1130494776270176282) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 1071961172301643838) (lf 3260685) (lf 3260685))) (node (node (lf 774704907479523466) (lf 125354526933016) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62125695672337) (lf 963875881829974080) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825364418639) (lf 16845979722) (lf 69825364418639) (lf 69825364418639)) (lf 3227973)) (node (node (lf 47830433718291) (lf 1026930676673052744) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953559197) (lf 15302656100) (lf 12953559197) (lf 12953559197)) (node (lf 1630363545428901930) (lf 882780300735184904) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85772108652568)) (node (node (lf 6375596055) (lf 963864886713696300) (lf 6375596055) (lf 6375596055)) (node (lf 1026930679425286276) (lf 136354877866090) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523800663) (lf 91270471270436) (lf 8523800663) (lf 8523800663)) (lf 1116992772475125814))) (node (node (node (lf 11074084997) (lf 136348771008632) (lf 11074084997) (lf 11074084997)) (node (lf 11141415048) (lf 8855337975369133785142) (lf 11141415048) (lf 11141415048)) (node (lf 14698569923) (lf 1130507970812559392) (lf 14698569923) (lf 14698569923)) (lf 3490073)) (node (node (lf 5435957261) (lf 1026904286380720152) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 105561572851776) (lf 1466419) (lf 1466419)) (node (lf 17248821409) (lf 134703328395332) (lf 17248821409) (lf 17248821409)) (lf 3391829)) (node (node (lf 963870385950048390) (lf 117658214187094) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12886466742) (lf 16643981418) (lf 12886466742) (lf 12886466742)) (node (lf 16108085478) (lf 6051207677487115059220) (lf 16108085478) (lf 16108085478)) (lf 109961632866376)) (node (node (lf 123708011454621) (lf 126455380951084) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023044291) (lf 1130507969201946632) (lf 127008023044291) (lf 127008023044291)) (node (lf 140754200477940) (lf 122056931524646) (lf 140754200477940) (lf 140754200477940)) (lf 119860190306376))) (node (node (node (lf 1368199) (lf 94568200896536) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 126458468417590) (lf 26941055082509) (lf 26941055082509)) (node (lf 16577716439) (lf 16845684774) (lf 16577716439) (lf 16577716439)) (lf 3260711)) (node (node (lf 1812111379) (lf 900818891990171700) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 1117012567778066504) (lf 169328347856916) (lf 169328347856916)) (node (lf 1603338648727339076) (lf 16845176912) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3228009)) (node (node (lf 10805780629) (lf 136349911859320) (lf 10805780629) (lf 10805780629)) (node (lf 141300197630113) (lf 15034171518) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153054011731837104) (lf 6125012669280108625942) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 123156846174252)) (node (node (lf 15235063971) (lf 1035933479491600436) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 1103489670241091596) (lf 57729259970569) (lf 57729259970569)) (node (lf 1720444884026638398) (lf 1071950177185366058) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1884171)))) (node (node (node (node (lf 1106053) (lf 14630871166) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 1026940573888315444) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 1130496975025029142) (lf 7449747535) (lf 7449747535)) (node (lf 3514795) (lf 13556842570) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 8412580072309605793816) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 900825487046672448) (lf 4228259887) (lf 4228259887)) (node (lf 136353804779672) (lf 1130512369932877872) (lf 136353804779672) (lf 136353804779672)) (lf 3359035)) (node (node (lf 99516339626131) (lf 12886179904) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161174) (lf 15436791894) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108012517094375590) (lf 111059801817096) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506553)) (node (node (lf 846764701413228692) (lf 109962706092076) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235375299) (lf 15033417834) (lf 15235375299) (lf 15235375299)) (node (lf 2056371) (lf 10335617050) (lf 2056371) (lf 2056371)) (lf 12214919222))) (node (node (node (lf 1089541) (lf 136354877988984) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 7896071254737473241142) (lf 12282290339) (lf 12282290339)) (node (lf 1513254010252492816) (lf 1130507970409906202) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3244303) (lf 107759119499332) (lf 3244303) (lf 3244303))) (node (node (lf 385055) (lf 136349643374616) (lf 385055) (lf 385055)) (node (lf 11216124835161333678096) (lf 1080983770222166080) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12913288357382309134366) (lf 2007144) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3260743)) (node (node (lf 47832447049751) (lf 109961632792648) (lf 47832447049751) (lf 47832447049751)) (node (lf 864795044384964764) (lf 16644833400) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906676909) (lf 87970325725196) (lf 15906676909) (lf 15906676909)) (lf 10201653272)) (node (node (lf 35736342700049) (lf 1117012565899018284) (lf 35736342700049) (lf 35736342700049)) (node (lf 98530627489893313900199942) (lf 136354877915256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130775) (lf 792723701350400036) (lf 16712130775) (lf 16712130775)) (lf 900825483422728203))) (node (node (node (lf 13221601413) (lf 900805697582202904) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 14631223350) (lf 3154485291) (lf 3154485291)) (node (lf 679957) (lf 1130494776941264932) (lf 679957) (lf 679957)) (lf 3293467)) (node (node (lf 3288604689) (lf 1080947480969691160) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 14631370824) (lf 3557187603) (lf 3557187603)) (node (lf 6778806339) (lf 134703462613062) (lf 6778806339) (lf 6778806339)) (lf 3211615)) (node (node (lf 18143619768329) (lf 14631010430) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 16644030584) (lf 1581121) (lf 1581121)) (node (lf 16040902862) (lf 90169885884436) (lf 16040902862) (lf 16040902862)) (lf 125354795368459)) (node (node (lf 864779649611399312) (lf 1116987274044571692) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8486466154191170060422) (lf 134699301863432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056381) (lf 891803992664358950) (lf 2056381) (lf 2056381)) (lf 126457260073032))) (node (node (node (lf 79791760533807327459983364) (lf 98966247473176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 1026943872557416502) (lf 97318390292621) (lf 97318390292621)) (node (lf 118211661586583) (lf 137999850012710) (lf 118211661586583) (lf 118211661586583)) (lf 3244331)) (node (node (lf 10403094675) (lf 1026919681556774964) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319574676) (lf 1080987069293920328) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 125909316706469) (lf 7010393326728413020168) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 1269787) (lf 981883686356418604) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595480224) (lf 125358956331108) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140753663525040) (lf 87970996813846) (lf 140753663525040) (lf 140753663525040)) (lf 94567329153068)) (node (node (lf 12013887651) (lf 8412616116499787612212) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 134699570495500) (lf 13490512009) (lf 13490512009)) (node (lf 17248952545) (lf 891809490222497840) (lf 17248952545) (lf 17248952545)) (lf 16643981319))))) (node (node (node (node (node (lf 155653) (lf 126458199195655) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 117659824472116) (lf 55528894275619) (lf 55528894275619)) (node (lf 1486246156383641610) (lf 1130496974890811412) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 3187075) (lf 12751339582) (lf 3187075) (lf 3187075))) (node (node (lf 13490004101) (lf 810731504266543128) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577741) (lf 1080990366620844086) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101255833) (lf 16845717546) (lf 15101255833) (lf 15101255833)) (lf 3244337)) (node (node (lf 14161207443) (lf 864791194482769974) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 126457259835464) (lf 34638307581975) (lf 34638307581975)) (node (lf 1099008066820014244) (lf 7010456377123196321800) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408241)) (node (node (lf 981870491076804746) (lf 7084369473998944649260) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 14630764650) (lf 5033730115) (lf 5033730115)) (node (lf 1666396739890462770) (lf 108861718052886) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12080734260))) (node (node (node (lf 1138823) (lf 136354475368568) (lf 1138823) (lf 1138823)) (node (lf 15369412773) (lf 1080987067951743028) (lf 15369412773) (lf 15369412773)) (node (lf 7449731143) (lf 1130512368188047382) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 7305793463174249873470) (lf 3227913) (lf 3227913))) (node (node (lf 1206973497100812292) (lf 981894680130682904) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228243495) (lf 15436611648) (lf 4228243495) (lf 4228243495)) (node (lf 120410684874907) (lf 1130534360165761072) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 1080969474155085888) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228210715) (lf 1835226) (lf 4228210715) (lf 4228210715)) (node (lf 66527500738633) (lf 7231979435594699227144) (lf 66527500738633) (lf 66527500738633)) (lf 3359103)) (node (node (lf 2214846487) (lf 15033794604) (lf 2214846487) (lf 2214846487)) (node (lf 6778560517) (lf 126459139047524) (lf 6778560517) (lf 6778560517)) (node (lf 2040053) (lf 104464342564896) (lf 2040053) (lf 2040053)) (lf 1026920777309929483))) (node (node (node (lf 1409392645) (lf 131948912394251) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 864791191127326774) (lf 11879637157) (lf 11879637157)) (node (lf 712787) (lf 1130525562596212762) (lf 712787) (lf 712787)) (node (lf 3195157) (lf 111057654382666) (lf 3195157) (lf 3195157))) (node (node (lf 1695883) (lf 123159933288472) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 1026926275271098432) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008928926708973774) (lf 1130512370872401982) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3342667)) (node (node (lf 100615582834835) (lf 1278058) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823350956087) (lf 136354743648356) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129856929839) (lf 765688909446594572) (lf 62129856929839) (lf 62129856929839)) (lf 1116976279800709144)) (node (node (lf 10625612834976808763408) (lf 123156846067756) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 118210990497987) (lf 1130488177992351752) (lf 118210990497987) (lf 118210990497987)) (node (lf 1117028512710705334) (lf 93469628776486) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 105562445267008))) (node (node (node (lf 1105927) (lf 126454307422232) (lf 1105927) (lf 1105927)) (node (lf 11544125578) (lf 131953610063926) (lf 11544125578) (lf 11544125578)) (node (lf 12618104422856248672326) (lf 1130507971080994852) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277089)) (node (node (lf 11879456909) (lf 1116976278928293912) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 131954818023496) (lf 12148170899) (lf 12148170899)) (node (lf 15369789603) (lf 138002265931850) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 88520954929301) (lf 125354795581540) (lf 88520954929301) (lf 88520954929301)) (node (lf 1441187619047604256) (lf 1080987070233444438) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129454063665) (lf 107762072190996) (lf 62129454063665) (lf 62129454063665)) (lf 864785695783780396)) (node (node (lf 2617548835) (lf 819754096684089396) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 1130484879725854732) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007229) (lf 104465013653546) (lf 2007229) (lf 2007229)) (lf 14362435670)))) (node (node (node (node (lf 155659) (lf 15034171531) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 15436513332) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593516682) (lf 1130507970007253012) (lf 119860593516682) (lf 119860593516682)) (node (lf 3252619) (lf 108864805060676) (lf 3252619) (lf 3252619))) (node (node (lf 13490135177) (lf 8412535036313332006936) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486564) (lf 1080963974583681078) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711950537) (lf 138000118448170) (lf 16711950537) (lf 16711950537)) (lf 3391797)) (node (node (lf 1220629) (lf 123157517402166) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 1080973869248757832) (lf 105015642841255) (lf 105015642841255)) (node (lf 135805726941383) (lf 7453232278088559411208) (lf 135805726941383) (lf 135805726941383)) (lf 3391859)) (node (node (lf 103914654638235) (lf 8855256905078282829868) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624713411) (lf 1080989269927788644) (lf 13624713411) (lf 13624713411)) (node (lf 2007219) (lf 10067181590) (lf 2007219) (lf 2007219)) (lf 1026919677798285323))) (node (node (node (lf 1204363) (lf 1080989262411497483) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 126455917658164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714443) (lf 1130534358420930582) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 891817186803892286) (lf 3178765) (lf 3178765))) (node (node (lf 6346382602072256233604) (lf 117657945423896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 12885934144) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126020317460381850) (lf 16443293766) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3547567)) (node (node (lf 810733704834072708) (lf 963880281889751112) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 172626681348122) (lf 16107913328) (lf 172626681348122) (lf 172626681348122)) (node (lf 61030076604459) (lf 855758702970912776) (lf 61030076604459) (lf 61030076604459)) (lf 3539327)) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 125357748953282) (lf 9150666049822886068324) (lf 125357748953282) (lf 125357748953282)) (node (lf 8523817079) (lf 122056528871456) (lf 8523817079) (lf 8523817079)) (lf 1080963973643681799))) (node (node (node (lf 4630814725) (lf 1117024658043895920) (lf 4630814725) (lf 4630814725)) (node (lf 96768164659336) (lf 109963377180726) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698602707) (lf 1130500274231050272) (lf 14698602707) (lf 14698602707)) (lf 3293463)) (node (node (lf 1140957193) (lf 1035953268822147096) (lf 1140957193) (lf 1140957193)) (node (lf 16174686353) (lf 1080990367291932736) (lf 16174686353) (lf 16174686353)) (node (lf 122610177982670) (lf 138001460822078) (lf 122610177982670) (lf 122610177982670)) (lf 3260753)) (node (node (lf 963853893275631750) (lf 1026938373254447190) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216672815) (lf 16644882552) (lf 69823216672815) (lf 69823216672815)) (node (lf 13503521126143666798638) (lf 9396092940) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 98966515908619)) (node (node (lf 123705863938201) (lf 1026915281496997932) (lf 123705863938201) (lf 123705863938201)) (node (lf 127008023060679) (lf 1130500272620437512) (lf 127008023060679) (lf 127008023060679)) (node (lf 25233924214) (lf 108862791794726) (lf 25233924214) (lf 25233924214)) (lf 13422878792))) (node (node (node (lf 581639) (lf 85772108546072) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 8855401025763917086774) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134471) (lf 1130496976098770982) (lf 14430134471) (lf 14430134471)) (lf 3162407)) (node (node (lf 792721505079361672) (lf 126455381196844) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1482805) (lf 8855401035659521736776) (lf 1482805) (lf 1482805)) (node (lf 1876069) (lf 1130534361910591562) (lf 1876069) (lf 1876069)) (lf 3539301)) (node (node (lf 10805780631) (lf 10470015082) (lf 10805780631) (lf 10805780631)) (node (lf 106115691323553) (lf 1080981566769725526) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507192107185) (lf 122055723565076) (lf 132507192107185) (lf 132507192107185)) (lf 11543863340)) (node (node (lf 11208532131) (lf 981890283963154484) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 1130500272888872972) (lf 57729259986953) (lf 57729259986953)) (node (lf 1720444884563640414) (lf 855777394668585002) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 15301640199)))) (node (node (node (node (lf 548883) (lf 131956026204272) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 12080627764) (lf 12148056227) (lf 12148056227)) (node (lf 5436465227) (lf 1130488178931875862) (lf 5436465227) (lf 5436465227)) (node (lf 3350935) (lf 13288407110) (lf 3350935) (lf 3350935))) (node (node (lf 352267) (lf 7896071238244798824472) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 1008916280579260480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136354475983048) (lf 16443113520) (lf 136354475983048) (lf 136354475983048)) (lf 3359031)) (node (node (lf 10182836929063844724740) (lf 1080963976596946998) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505322647) (lf 1080973870188331080) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108016365720846534) (lf 104462731952136) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424633)) (node (node (lf 103914654638229) (lf 864785693569187884) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 131956832206960) (lf 14161600707) (lf 14161600707)) (node (lf 2023603) (lf 6125039693076896153626) (lf 2023603) (lf 2023603)) (lf 98965375664180))) (node (node (node (lf 1597587) (lf 131956831289351) (lf 1597587) (lf 1597587)) (node (lf 1324087979878400006) (lf 1080962875072053300) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1071978770998051014) (lf 1130496975293464602) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3326221) (lf 891820483728162884) (lf 3326221) (lf 3326221))) (node (node (lf 774704907278172292) (lf 15436283928) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446929) (lf 1026940574693621824) (lf 62126769446929) (lf 62126769446929)) (node (lf 69825364418591) (lf 2007120) (lf 69825364418591) (lf 69825364418591)) (lf 3162439)) (node (node (lf 30238650343447) (lf 126457260245064) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 1884384) (lf 12685058221) (lf 12685058221)) (node (lf 1630361895557480490) (lf 891787499989942280) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 810731504870522904)) (node (node (lf 6375858207) (lf 123159933452332) (lf 6375858207) (lf 6375858207)) (node (lf 125357547602052) (lf 15436071018) (lf 125357547602052) (lf 125357547602052)) (node (lf 8523800631) (lf 7010528450110397169700) (lf 8523800631) (lf 8523800631)) (lf 100064014286855))) (node (node (node (lf 13221568645) (lf 774704908015599640) (lf 13221568645) (lf 13221568645)) (node (lf 11812520072) (lf 9150485880549023481910) (lf 11812520072) (lf 11812520072)) (node (lf 14698569875) (lf 1130514567882424352) (lf 14698569875) (lf 14698569875)) (lf 3162395)) (node (node (lf 2214731785) (lf 1080990364607578136) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 1080969472141819968) (lf 3691421747) (lf 3691421747)) (node (lf 140752589668512) (lf 134703328591940) (lf 140752589668512) (lf 140752589668512)) (lf 3490133)) (node (node (lf 1253401) (lf 15034171548) (lf 1253401) (lf 1253401)) (node (lf 1573055) (lf 1032298) (lf 1573055) (lf 1573055)) (node (lf 131957436235982) (lf 82473304375316) (lf 131957436235982) (lf 131957436235982)) (lf 1278091)) (node (node (lf 106113677861009) (lf 1080958476085968940) (lf 106113677861009) (lf 106113677861009)) (node (lf 127008023109831) (lf 1103489669972656136) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056411) (lf 11140923430) (lf 2056411) (lf 2056411)) (lf 123158725189704))) (node (node (node (lf 1630343) (lf 774702705905336344) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458404) (lf 119858982109238) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14967038103) (lf 1130507971215212582) (lf 14967038103) (lf 14967038103)) (lf 3309863)) (node (node (lf 5570207763) (lf 12080873524) (lf 5570207763) (lf 5570207763)) (node (lf 169328347742228) (lf 119860190232648) (lf 169328347742228) (lf 169328347742228)) (node (lf 1603338648727339044) (lf 138004682096720) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3309929)) (node (node (lf 10268876937) (lf 7084360466799689891884) (lf 10268876937) (lf 10268876937)) (node (lf 869299194305052832) (lf 126459139801188) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 132507124990128) (lf 7010456384819777716246) (lf 132507124990128) (lf 132507124990128)) (lf 126455381057580)) (node (node (lf 11476983971) (lf 8855301945472603127860) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 1130512367516958732) (lf 57729796874249) (lf 57729796874249)) (node (lf 17249018097) (lf 104465416306736) (lf 17249018097) (lf 17249018097)) (lf 1138794)))) (node (node (node (node (lf 1138821) (lf 125359358771207) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 1080983769416859700) (lf 12148121765) (lf 12148121765)) (node (lf 5302214727) (lf 1130500273559961622) (lf 5302214727) (lf 5302214727)) (node (lf 3547567) (lf 130855440597066) (lf 3547567) (lf 3547567))) (node (node (lf 1400971) (lf 864774698452910104) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 117660629778496) (lf 7449485359) (lf 7449485359)) (node (lf 136354475868312) (lf 1130514568956166192) (lf 136354475868312) (lf 136354475868312)) (lf 3391803)) (node (node (lf 86321931657349) (lf 963875883843240000) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 14362165334) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108016365720617126) (lf 9127460872) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539321)) (node (node (lf 846764701413228684) (lf 1035937877001306156) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8338874188302428700867) (lf 131956428750960) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859795) (lf 8191210137324945391642) (lf 1859795) (lf 1859795)) (lf 12214255627))) (node (node (node (lf 872488965) (lf 136354878021752) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 981890284097372214) (lf 15503515811) (lf 15503515811)) (node (lf 12396716465226540187664) (lf 1130511268944838682) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3260687) (lf 1071964470836527172) (lf 3260687) (lf 3260687))) (node (node (lf 81605370723245044590002182) (lf 10201579544) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333661712) (lf 119859653361728) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123710025195735) (lf 2056296) (lf 123710025195735) (lf 123710025195735)) (lf 3293511)) (node (node (lf 84022336846697872777953286) (lf 1786012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1835134) (lf 1564735) (lf 1564735)) (node (lf 131957302001836) (lf 7010501415318493364236) (lf 131957302001836) (lf 131957302001836)) (lf 10200743947)) (node (node (lf 10625612834976808763408) (lf 119858311184428) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12027628456416746422278) (lf 1117024657037197418) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16712130743) (lf 104464611000356) (lf 16712130743) (lf 16712130743)) (lf 12886007872))) (node (node (node (lf 11074183301) (lf 10470227992) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 15033876534) (lf 58827026571307) (lf 58827026571307)) (node (lf 565269) (lf 1130496975964553252) (lf 565269) (lf 565269)) (lf 3326235)) (node (node (lf 5436088337) (lf 1116976278525526040) (lf 5436088337) (lf 5436088337)) (node (lf 450611) (lf 15034024008) (lf 450611) (lf 450611)) (node (lf 7181459523) (lf 138001997496390) (lf 7181459523) (lf 7181459523)) (lf 3244383)) (node (node (lf 18143619751945) (lf 15436873884) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 123159933796438) (lf 35738356162593) (lf 35738356162593)) (node (lf 1974385) (lf 91269397528596) (lf 1974385) (lf 1974385)) (lf 125354795688036)) (node (node (lf 1008894837687255184) (lf 7084369478396991160372) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8486466157489772093574) (lf 137997836746760) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2105589) (lf 91266445082662) (lf 2105589) (lf 2105589)) (lf 1080973870792310856))) (node (node (node (lf 9740205138888510980100) (lf 8412526029114077249560) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 1080987068085960758) (lf 130304007577771) (lf 130304007577771)) (node (lf 122609976533143) (lf 1130525563401519142) (lf 122609976533143) (lf 122609976533143)) (lf 3309867)) (node (node (lf 12013707411) (lf 126455918067764) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1035953272043372616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1099008066820260036) (lf 81372987424776) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457387)) (node (node (lf 1270031589404983306) (lf 8412526040109193527340) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1153027620231053472) (lf 15436824682) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 974947) (lf 91269531746326) (lf 974947) (lf 974947)) (lf 819754097288069172)) (node (node (lf 15235113123) (lf 1035937877538177076) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 1130534357749841932) (lf 13490495625) (lf 13490495625)) (node (lf 17248952513) (lf 1071953475720249392) (lf 17248952513) (lf 17248952513)) (lf 16644104312))))) (node (node (node (node (node (lf 286725) (lf 126458199195659) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 14631206964) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328513094792527882) (lf 1130500273425743892) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3195139) (lf 122058542137406) (lf 3195139) (lf 3195139))) (node (node (lf 10268844169) (lf 7084369463003828371480) (lf 10268844169) (lf 10268844169)) (node (lf 103915460010125) (lf 126456052039734) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711868617) (lf 1130507971483648042) (lf 16711868617) (lf 16711868617)) (lf 3309873)) (node (node (lf 12013756563) (lf 900819991501799478) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1080990367828803656) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 131407143526599) (lf 7305604282303086018568) (lf 131407143526599) (lf 131407143526599)) (lf 3457393)) (node (node (lf 119857170497674) (lf 100067101294636) (lf 119857170497674) (lf 119857170497674)) (node (lf 5570601027) (lf 131956026097776) (lf 5570601027) (lf 5570601027)) (node (lf 2023669) (lf 111060741341206) (lf 2023669) (lf 2023669)) (lf 963869285364187188))) (node (node (node (lf 1204359) (lf 126459139121252) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 123157382938676) (lf 15369281669) (lf 15369281669)) (node (lf 7449862223) (lf 1130514567211335702) (lf 7449862223) (lf 7449862223)) (node (lf 3260681) (lf 882809985938522174) (lf 3260681) (lf 3260681))) (node (node (lf 9887652990688889487364) (lf 8412616101106624823320) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 12885770304) (lf 7449468967) (lf 7449468967)) (node (lf 1126021967331868874) (lf 16443228222) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3408193)) (node (node (lf 702645114753925252) (lf 1116998271174115392) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 172627486720042) (lf 15302606948) (lf 172627486720042) (lf 172627486720042)) (node (lf 66528037642313) (lf 7305766411889671651336) (lf 66528037642313) (lf 66528037642313)) (lf 3383707)) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (node (lf 11953940559313576148996) (lf 1080989262411546724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2007269) (lf 108862389141536) (lf 2007269) (lf 2007269)) (lf 126456052113462))) (node (node (node (lf 2483134469) (lf 131950724382826) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 8855301946572114755638) (lf 11208532105) (lf 11208532105)) (node (lf 680003) (lf 137999044902938) (lf 680003) (lf 680003)) (node (lf 3162391) (lf 130849266532432) (lf 3162391) (lf 3162391))) (node (node (lf 1695879) (lf 1117012564556840984) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 8855464081656258527296) (lf 132503030833297) (lf 132503030833297)) (node (lf 123160269373654) (lf 1130514569895690302) (lf 123160269373654) (lf 123160269373654)) (lf 3178833)) (node (node (lf 118209782161559) (lf 16107405424) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341879) (lf 15301853284) (lf 8523341879) (lf 8523341879)) (node (lf 69826572574767) (lf 7010555458514021908492) (lf 69826572574767) (lf 69826572574767)) (lf 94568470110252)) (node (node (lf 1297071879269580816) (lf 1035953270164324396) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 127007083520195) (lf 1130493675550572552) (lf 127007083520195) (lf 127007083520195)) (node (lf 2039929) (lf 96768163708966) (lf 2039929) (lf 2039929)) (lf 1080969473014235200))) (node (node (node (lf 73735) (lf 85772108382232) (lf 73735) (lf 73735)) (node (lf 94569476931722) (lf 12214845494) (lf 94569476931722) (lf 94569476931722)) (node (lf 12618104422856248672278) (lf 1130514568150859812) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326241)) (node (node (lf 10805715081) (lf 810742501396086828) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 136352864600136) (lf 12282388643) (lf 12282388643)) (node (lf 15504007363) (lf 1130525565817438282) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 84122774184073) (lf 131956831649904) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926222913568) (lf 8855464093750886432854) (lf 175926222913568) (lf 175926222913568)) (node (lf 1657386792662138960) (lf 108861583835156) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 11543085063)) (node (node (lf 2885984291) (lf 7379562419573154644020) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1130488178260787212) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941693) (lf 11409358890) (lf 1941693) (lf 1941693)) (lf 1785995)))) (node (node (node (node (lf 286731) (lf 15436824711) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 12080463924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860392116362) (lf 1130512368053829652) (lf 119860392116362) (lf 119860392116362)) (node (lf 3260675) (lf 13153992772) (lf 3260675) (lf 3260675))) (node (node (lf 7379382255801213173892) (lf 8855256894083166552088) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707655931444491223180) (lf 1116992771602710582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101141145) (lf 1130525563669954602) (lf 15101141145) (lf 15101141145)) (lf 3424565)) (node (node (lf 3556941843) (lf 1026920781068402742) (lf 3556941843) (lf 3556941843)) (node (lf 105015642841239) (lf 1117002666804592712) (lf 105015642841239) (lf 105015642841239)) (node (lf 135805726941351) (lf 7010528434717234380808) (lf 135805726941351) (lf 135805726941351)) (lf 3252619)) (node (node (lf 86322065875085) (lf 819749698637578284) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1117018066946818148) (lf 14161584323) (lf 14161584323)) (node (lf 2056439) (lf 130851950936086) (lf 2056439) (lf 2056439)) (lf 126455917928500))) (node (node (node (lf 1335435) (lf 1117018060974129252) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1080990366486626356) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 1130491477735243802) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 909831585313407038) (lf 3195149) (lf 3195149))) (node (node (lf 702640716170477700) (lf 14630977560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416605713) (lf 963875880487796800) (lf 35737416605713) (lf 35737416605713)) (node (lf 9224371956382669815962) (lf 16845946950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178821)) (node (node (lf 810733705035423876) (lf 119860190478408) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12953559221) (lf 16644784248) (lf 12953559221) (lf 12953559221)) (node (lf 1630363545429098570) (lf 8781505937789120135176) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100064618266635)) (node (node (lf 6375596059) (lf 11543756844) (lf 6375596059) (lf 6375596059)) (node (lf 109964384813188) (lf 1080989263351119972) (lf 109964384813188) (lf 109964384813188)) (node (lf 8121147479) (lf 10738270240) (lf 8121147479) (lf 8121147479)) (lf 1080963975187660854))) (node (node (node (lf 9463472261) (lf 1117024658312331376) (lf 9463472261) (lf 9463472261)) (node (lf 11812520100) (lf 8412616117599299239990) (lf 11812520100) (lf 11812520100)) (node (lf 14430134467) (lf 16442982432) (lf 14430134467) (lf 14430134467)) (lf 3326231)) (node (node (lf 2214731789) (lf 1026904285038542872) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607889) (lf 126456723128384) (lf 132504104607889) (lf 132504104607889)) (node (lf 17248821471) (lf 1130534361105285182) (lf 17248821471) (lf 17248821471)) (lf 3293521)) (node (node (lf 7896026202252887867526) (lf 126458199769174) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823216672799) (lf 1884286) (lf 69823216672799) (lf 69823216672799)) (node (lf 13503584177088541343790) (lf 855760901994168332) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 98966516621364)) (node (node (lf 106113677893777) (lf 126455380787244) (lf 106113677893777) (lf 106113677893777)) (node (lf 118211393151171) (lf 16442785800) (lf 118211393151171) (lf 118211393151171)) (node (lf 25233924200) (lf 111061815083046) (lf 25233924200) (lf 25233924200)) (lf 13422911560))) (node (node (node (lf 1122439) (lf 6641602569237720039448) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 963870384271835190) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134423) (lf 1130500274633703462) (lf 14430134423) (lf 14430134423)) (lf 3211559)) (node (node (lf 1204243) (lf 1080958479038808108) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 1026940575230492744) (lf 29140480991253) (lf 29140480991253)) (node (lf 57731139264549) (lf 138003608223824) (lf 57731139264549) (lf 57731139264549)) (lf 3178857)) (node (node (lf 10268893321) (lf 1117024659453182064) (lf 10268893321) (lf 10268893321)) (node (lf 141300197744801) (lf 15034171498) (lf 141300197744801) (lf 141300197744801)) (node (lf 141303419363505) (lf 9932963860) (lf 141303419363505) (lf 141303419363505)) (lf 119858310512647)) (node (node (lf 11476967587) (lf 1008911881727377460) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 16845471756) (lf 57729796874309) (lf 57729796874309)) (node (lf 1720444884563640382) (lf 8781505956480817807402) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 15301640203)))) (node (node (node (node (lf 548899) (lf 136354072715384) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 8412679166894570913844) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 1130491477466808342) (lf 5436465223) (lf 5436465223)) (node (lf 3449251) (lf 130855172161606) (lf 3449251) (lf 3449251))) (node (node (lf 614411) (lf 981890282084106264) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 8412616123096857378880) (lf 3288719403) (lf 3288719403)) (node (lf 123159665246360) (lf 16845766704) (lf 123159665246360) (lf 123159665246360)) (lf 3408183)) (node (node (lf 86321931657363) (lf 100066028142646) (lf 86321931657363) (lf 86321931657363)) (node (lf 855784546461073558) (lf 1117002667207360584) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108016365720846502) (lf 107761266884616) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3449251)) (node (node (lf 103914654638221) (lf 8855301941074556616748) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235342531) (lf 15436873854) (lf 15235342531) (lf 15235342531)) (node (lf 2056419) (lf 91269800181786) (lf 2056419) (lf 2056419)) (lf 864791193341919286))) (node (node (node (lf 1597603) (lf 131956831477872) (lf 1597603) (lf 1597603)) (node (lf 1324087980348203014) (lf 7379562420672666271798) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 62127843434569) (lf 1130500273828397082) (lf 62127843434569) (lf 62127843434569)) (node (lf 3162383) (lf 891820485338775620) (lf 3162383) (lf 3162383))) (node (node (lf 253969) (lf 10201415704) (lf 253969) (lf 253969)) (node (lf 11215908654132681342992) (lf 126458468499520) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1576312102153994270) (lf 2056272) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3211591)) (node (node (lf 47830836387863) (lf 1080973872201597000) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 1835114) (lf 12685058205) (lf 12685058205)) (node (lf 16175177957) (lf 74773770665992) (lf 16175177957) (lf 16175177957)) (lf 819738704125280280)) (node (node (lf 1318945) (lf 119858311020588) (lf 1318945) (lf 1318945)) (node (lf 125357748953220) (lf 1117024664419238000) (lf 125357748953220) (lf 125357748953220)) (node (lf 7986667575) (lf 765702103586127908) (lf 7986667575) (lf 7986667575)) (lf 100064618856502))) (node (node (node (lf 10000375941) (lf 810733705034629144) (lf 10000375941) (lf 10000375941)) (node (lf 11812503688) (lf 900819989488533558) (lf 11812503688) (lf 11812503688)) (node (lf 981902380672499858) (lf 1130525562998865952) (lf 981902380672499858) (lf 981902380672499858)) (lf 3195163)) (node (node (lf 3288473609) (lf 1117019161626607640) (lf 3288473609) (lf 3288473609)) (node (lf 434227) (lf 1116998269160849472) (lf 434227) (lf 434227)) (node (lf 1859683) (lf 1130534361507938372) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 18143619768341) (lf 14631010410) (lf 18143619768341) (lf 18143619768341)) (node (lf 12886466742) (lf 136355548954736) (lf 12886466742) (lf 12886466742)) (node (lf 16108085454) (lf 84672327663636) (lf 16108085454) (lf 16108085454)) (lf 117658214293590)) (node (node (lf 123708011454617) (lf 94566456573996) (lf 123708011454617) (lf 123708011454617)) (node (lf 7896134315035445444742) (lf 1103490769484300296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105595) (lf 130853024677926) (lf 2105595) (lf 2105595)) (lf 123158725222472))) (node (node (node (lf 1122313) (lf 9150359763266782461976) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458380) (lf 1080983769551077430) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430036119) (lf 1130512369261789222) (lf 14430036119) (lf 14430036119)) (lf 3162411)) (node (node (lf 1812127763) (lf 119858848301108) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 1026943873765376072) (lf 99517816152213) (lf 99517816152213)) (node (lf 1603336999258325028) (lf 1130534363252768862) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342697)) (node (node (lf 10805780617) (lf 7379508371979579588652) (lf 10805780617) (lf 10805780617)) (node (lf 1153027620231151792) (lf 125358956167268) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153054011731837104) (lf 8191048005539336503318) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 94567328989228)) (node (node (lf 12013854883) (lf 109963242962996) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 134699570298892) (lf 13490512069) (lf 13490512069)) (node (lf 17249018081) (lf 11812012080) (lf 17249018081) (lf 17249018081)) (lf 16107044871)))) (node (node (node (node (lf 1204357) (lf 125359358771211) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 119858848055348) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 16442900502) (lf 6375989323) (lf 6375989323)) (node (lf 3383707) (lf 852048) (lf 3383707) (lf 3383707))) (node (node (lf 1663115) (lf 8855301930079440338968) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 14631305280) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066955) (lf 134701986218032) (lf 122610245066955) (lf 122610245066955)) (lf 3440955)) (node (node (lf 99516339658901) (lf 1026926278626541632) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220062870) (lf 131955757547606) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076870067985174806694) (lf 122054918258696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3187075)) (node (node (lf 846763051944411276) (lf 8855337969871575646252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 126459138883684) (lf 1613893) (lf 1613893)) (node (lf 1859763) (lf 8781505947684724785178) (lf 1859763) (lf 1859763)) (lf 963870384875814966))) (node (node (node (lf 1409359877) (lf 15436144766) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 1008911881861595190) (lf 15503646887) (lf 15503646887)) (node (lf 1513271052884099088) (lf 1130512368456482842) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3293455) (lf 909835983359918150) (lf 3293455) (lf 3293455))) (node (node (lf 1187979) (lf 8412679151501408124952) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 1026943873228505152) (lf 12953460909) (lf 12953460909)) (node (lf 123710025195727) (lf 16443621486) (lf 123710025195727) (lf 123710025195727)) (lf 3342663)) (node (node (lf 84023517438318590189256710) (lf 1835164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592311) (lf 15436906596) (lf 4362592311) (lf 4362592311)) (node (lf 1957999) (lf 738667311682322444) (lf 1957999) (lf 1957999)) (lf 963853892201398296)) (node (node (lf 1297054836638023696) (lf 1026943871886327852) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12027664488512367419398) (lf 131949851967594) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975)) (lf 963875882433953856))) (node (node (node (lf 13221666949) (lf 963856092365504536) (lf 13221666949) (lf 13221666949)) (node (lf 7181017131) (lf 125356540198966) (lf 7181017131) (lf 7181017131)) (node (lf 186922480205844) (lf 1130500274499485732) (lf 186922480205844) (lf 186922480205844)) (lf 3178785)) (node (node (lf 5436219409) (lf 83571340296216) (lf 5436219409) (lf 5436219409)) (node (lf 417811) (lf 125357748158536) (lf 417811) (lf 417811)) (node (lf 7181459491) (lf 1130525565549002822) (lf 7181459491) (lf 7181459491)) (lf 3277151)) (node (node (lf 10330320810210796666888) (lf 131956428996720) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 175926223028272) (lf 126458468679766) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129856913489) (lf 93468420816916) (lf 62129856913489) (lf 62129856913489)) (lf 15436316811)) (node (node (lf 1008911880453062800) (lf 100067638165556) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486466157489704943750) (lf 134699302060040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105581) (lf 1071947978162110502) (lf 2105581) (lf 2105581)) (lf 1117002667811340360))) (node (node (node (lf 9740205143287027277830) (lf 1035926880542687256) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 1026920777712959542) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 137999850209318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391789)) (node (node (lf 14161191059) (lf 1080962877085319220) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1026930673317609544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1099008066820260004) (lf 82472499068936) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162479)) (node (node (lf 120407060603027) (lf 1035926881884864556) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620096835744) (lf 131956832157808) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 974899) (lf 7010528442413815775254) (lf 974899) (lf 974899)) (lf 900818890580885556)) (node (node (lf 8338730055520019054755) (lf 8855337974269622157364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514207752328) (lf 1130485979774369812) (lf 110514207752328) (lf 110514207752328)) (node (lf 17248821441) (lf 107764890763326) (lf 17248821441) (lf 17248821441)) (lf 16643981323))))))
set_option maxRecDepth 524288 in
private def p30541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b960d281ab185d1a0e33c868305710ace00582b31dc939ce0288e729ecb00fc03c4f6385ae3a8675085ca9dcb166c2c78ee49e671c843174ebf9d7e0ae276bccdd1e7633ba372c5851dae1b92306c05901590ace7618cc1192e0a7400585d51e663a0c79d82b31ec631b46478c351916109c79d8c8f035e025c035860d017a037c646460d80d618ec3068671046e0c0c1ac4f63813a09941348213049d3d8604a806b03d63cfc13188118cde1c8433c42b39982002c64b8f330566204429685d50b2e163c783c51716f9204604a8f3b0baa3a0c7618c4118f2339c0d781eb084e3d8478342b3812a3cec2ea8e831d860a747b185630ac20acc4088c4118f2339c0d78f1380d63cfc2138ec898ff3c4c33848118baa14b4408842119de02547b2860d0ce23cfc63f4f6983a60dfa7b2c63b017a06bc6214f639ec614b47b24f6780d63cfa7b2c5d90bae15cc2ea8b829ec7025479d85d51d063b0c14e8c4118f2339c0358f3f084e06bc338860d0c7602f47b0c0df19c93cee2178f3a9ebf15045c04f5d813e10327adc5631ea93d6631b871f0c593d5e04c804f01593d562ea8b7e9ea701c42ed8f53011e05ac0b3819a9ea7176c7a8c04f00a2067a7a7c03d0c2601f41198621002e181435a83bc9e3b10842128cd88c2b02f430a86408c2719b433a86050c26188435e8f1c9e83163c2cb851f19823d0464b4f4d8c7602f27a0c5d90bae15dc2ea8f4119193d2e05e86370c76181430686210d723c7678e807c9e67002c2c785970a3e330464b85d90bae17542bb8f3316fd3d2638786b89e8f09fc1324f458cea1b8435e4f4380d601b463b4f418ac62dfa79fc1eb04653cf61c4846307813cee2ea8f349e7300cc1344f3780d608c476281e304d2320a626cf0118993cd623e84cc9e5f32747418c9a9d87026c7614bef89a21322005ccc100163be47978359047e325c5f7826f0bb2175c2bb89d11e67158c2b08cf29e633a0c66f4f2f80163be4796ced519093cae07780f71d5a30d2794c079000a04f2793c52d19651a0e390868298c7318c05e4f238e1e192278bc46318413c563248f138e1e18ea631c63d0dff39c409e400b9d66318c04c8f0900e633042ed85d706aa0d64064835b06fe0c447808f1704d6002a343c6130d0d002e20985d90bae175400580b701763c4c78a82b70d02181437f8f21085615dc79181ab1852309c2b18f258a5a2e0a791cc431882158c296854c9e433c7c62281b318293c7e0d581af1855002e0058c969e3b00241de400b9e36104c00582471e31002e14e85d5056e3b04340800b00d201b43028c1b184a19dc74182630a5a309a78dc093012a30d278cc0df01ae2f7278bc059016302640584c6381323c240398cc10bb617642eb828d06aa0d641ad83111d660dfc0648f0118c632146108c9718720a8c0d58093082602640348ec101ae3b4c5e84f15986e06ac60e4f13986a06ac60d4c63992e3c4c6314ebb8132064c75d4f1384da3212788c71f0c8d3c3e0348ee09e1b01e405e8ebd9d7a1882785c4630285196638086589d67176c2eb80e31d653c260fa82689cfb39f415b4f07853201ac05e8ec10c760d6c30683530ce20c0c1184f059d8a0d6c18183529e0702640574ed99db219b2780c18b1dd53bfe15b8e7d04613bf638f866c9df71c8432b4ef98bb6176477bc291052a3bd604e81ef04d13bce38f86b49de31c8431c4eef86da0d5275ac5db0bae3ad2776c35501920d6c20981bd017a3af432f4eeb8baa3ba604d81829dcf166c2c7807100e63b9618e83589dc7181431080789dc302f431b86050cbe06fa76fc0f902953b7632587010ce53b6e09e80790c8e3b6638f86209daf1c9c3854ed5813a0992769c04f01613b4632681eb04623b3e30986749d9b074c26a46f98e461be2765c0dd03793b2633a80bd0c2618fa761c5d51d853b1e04d8ec29d8b07ac1184ec38202061a760c2b71d7f02f43408ebd8e3e18da75dc05701593ae62ea8423083e1c1e6718e8319d9186630c87069d6f12c426a4eb581d23ace1bf83549d63394c2e44eaf844a3a02756c5d51d57026c0c34e578b5a395a34cc5d90bae0b2c2bd461d8c3a1a62748ce910d3507e60fb81f90b45186e30d871a9d533a5430fc61f0e493a9e0a3831c8be316b42f84e8b9d161a6a752c2d71d471734750c2f31d3f1c4c346c7230d193a762d48e9c8c2f1c5430b86a906bd187e30f87110b993a7617082fa9d3716942fa85d29d3316b42e64e9783e200e274ac5b50be11a5639386949d271c94748c7270d153a3e16a82f29d1b04e418446538c36194a745c7270e211b5e39386d68d1f1c5c34742cf859e0322744c2b503760d9a357c0190d5e1c7c3014e878b6a0d141834e85803e00d41d74e83813e10a41c984109d0316a419782f89cff2cfc5a58521169939f63368e7b8e3e1a0273cc3310bd139de06181dc9ceb01d41ec85bf07ad39ce03780e702e2023a738c7010c9507ce06280c7007107c60f881f30b4539be03a842907ad39b6073816b03b539ae2b88e6988660322733c0e700de05dc1fe808e8db31c7c36c4e6581d60b42731c43b1cc31ad472fc71f0d8d397619985e89cb7172c27a8e598e261b9e39186e69caf172c72ac5ef1ca71c44728c7270e49393e2d785cc9c9b16c42e6456b856215aa725c2dd067e0c9a724c1f50485) (ReplayFast.packedGroup 6 0x11c428d500b81ee0c147b75007813e17548038ffca0130eec803c381081d401601e80a6a007019c7625001885a18227ffc0d7083a3f627fdc41500ce0e247fd4ffd80ce3fee1f583bc9ff3184c7624c6980ce3c241348c7d03de0a947f58c689fef035c0668bec9dcf3b9c1674ff5813a09a401b85d5085a1042633c0671916339404e8f0901b209a41f58c7903de0a946338feb817a01047f54ff38c9a33727f8ccf708c630b27f7cfad1909190632080bc999f3fbc15082a3198a19346674fef9f5a321c644864d0c513f7e3148fde8e0f17543834fdf990e0a8c6674cc388223f7c1c68cc289773eec1928c1b191e17ac23184ba9fdb02f47f5c6370e3e188403e4fe987d6056403d4fe782b204fa7f2c06702b604fa7f1c463184d3f8608a8f8d1891101e296840692b717542f5895a8c530a843144fdf8c6e1c7c310806700860f9c03e4fdd8baa1b2c368870f0d4a1ae432083bd017a0e041c482a10822322a7edc6250d953f661f68f4b80ce3d2a7ebce8319cd3e6e2318f6e9e3b056c7cd4ced9e3a338c20e8cec9fab18dc05e4fd39dc60a6c6434fd19e3630d47e7c1eb1d913efe7df82a7055231d27dfcc81054a333a798cf3119cd3b2676482328e1b1c8c3868584957b0cfc7df4a3d8baa28f41a38abc9f9b0e2c1d74fc380ce3f0a7e5c6250d093f262388cc49f8f03547e2c06700fd3f0e02080789f83324c13c8c6a9e53019c7864ee385420a5c64c4edb80ce3b8a326c5110ab518a61548c928027019c31486e10cea08c400980071db518a603386290c9a3ca275cc4271d7131fe63f82369f7f17541a08a789dc73b8c31b4fbd99320c1460e4ef1803202f477886068cfb1b8433e4c5f98be3bd46414fbb9f6e312213cc1ef04f13ee6038847502993ede1928c928d671c3c3594fb58d4a1afa7d9c09904f609927d8cf590179397e05e84411cbe18da7d7cc83064a32627d6c09d1e113eae75e836684f3027413c82669f53165c2c78a2c9f4b019c0668fa49f4f05646054fa5814601ec7d1c6250c613e8607b813c9f3f0d041af4f9d8e521a76391869c9f37019c06a81a5037a04f45ffcf230cc5060e2ed809b0baa060c75680fb034202847618be517fe057460b4f998da23e2e35286348c1b026407282830c193af638a86a88c2b185436846118dc2184236ac0bd1d7a01ea30dc61b0da93cae2d685ca8e2b1c5c38a4eb398763b0c6114e7b98421b4e7618c388cef1c8c369460585ae0bca08acf2b022a30e46548ec30bb6175c302859b0b1e0c6a302c3771f31162633b8e7b056d04561aa8f2b022a162461b8f8b18660a640358ed31df20264159835b1dce3acc1ac80c9060610b46208c43012e037c30282b7186a1a14134870f03c619c41184f2b822a166c2c78f2b18723b0c1ac8355063a0afc7cd4f2b8b36163c7958c3b1f3a0afc7cc8f9f06820c6411f8bb49f3f3cac61d8f9d057e3e642cd858f159608fc18c4f9d9e5630ec2cd858f13ae0d1c4c583191f3708fc4e74f999f320cfc1a38ad29f332a2c1a08a449e573b0c2cd858f06363cac15f89d71f32262a795c59b0b1e0c6c7958a4515a63e661a38ca89e57166c2c7831b19520d0419f8a8a945b145c28d869b8862155a321ce9f05e116267c48c96822b166c2c781150d361c9c345864318723b0c1ac831d06aa08fc2c48f2b056516261ac823f0b12165c2ec824509fe28b47ca8207173d190e3218ca89f2b0b5c1784f578c12331a53ac09b04ce00cc756464583c6099a08ac1150c8730e432183470baa2e12321c33d1d8617542cd858f063629d212dc2f10d261ab438e85cc822b0ca419582df05ba0b5c12d8114830b3aec1bf41158c8a3e541358c3b17a63b0c6118f9917e203847ab81850316303462981571d86308c0708f570316314c0d28185181a01a409e86470c961c7c38086430ce60454762804b18ea091c6324f9984e209bc632824b193119162ea8f951876026c7618c231f32314c0c38f0101f62fc460680cd02b219127cccec3184603540ad86459f2e019c03c86210c461c7c390866d0c8a3b1463a811517e209c41378c65048a326208ac185022a30320c2c09b0baa06127cbc09b0baa00f401f8bf1181a061607d818f03093e5661c8a2d9d863e0c2ed85890b36163c1ac82fb063a08fc5164f899d86166c2c782ab05660d641aa8f8906393e4e16e834706513aee0718eba97cb056c0ac8c011e022f92392c7270e4a17c27c6cc350a5a310275ac0e71d693b4e1ac8ed51f160aac15985d70bb20c0c1aa835b1da610c478cc57b0aad3b4e7c78f8d0196034406f8f91018a3c647698bf89f23165c2c7851b0ab53e3e14b829918d93e367a182b70d0a1c3c3388f8d1d8a31ca7c6cf43046e31b27c5c2ab05660d541ac8f89847e3cae34c85529e1701a46478c891e5606cc7854f878c1233627c2c0e11ead3e0e07d8eac9f0331540d28c269e0b0b5c7824ee59dca30540d18c169eff312c0d181a5186a3b0c60d46ff8dfe01ac33982389efb17546458e8319113dee63f8ec49ef31c3c3384f77983630145e58f7582b204f27b9c6630c4b1c3c3124f6580d63d927b8c15b03793dbe03480bd1e2a050a7b6c5d508c2118c2668c7c9e0b0bc474883288cf31c9c34d46098baa3d72302c1eb00d6098c33b86790c0a1824340866f1e0a0ada7b5ce9f0b95)) (q (ReplayFast.packedGroup 6 0x3e447418cef083e339225dc1ad080a024c03384bb101e40dc7df80bd0c761c3c35c8cf52082409425d8405101e06b40498067206e3efc05e863b0e1e1ae467a90410baa133423084b1201640d2407c5d50b2e163c062842f086610ac8168ce50a3e2df45c0852d068215047a38ab716fe0b1413244bb835a024c20284bb17f2203c67a8cef00ea17542f5881b019205ec2ed80e501d606744ad480f880a17542cb858f0a3e33d44078b7d17020c942f58541191e0b1c5bf4bf99f22155c03a82c718f6323415281eb203112ee0d684050126019c06284bb1f7e02f431b871f0c5a0c946468bf904ca00f482c44bb835a10140498067085a10c46728c7b19ba0e2415280bd0c761c3c35c83bd07da33ca202c4bb1e96101425d85d518ce133481b846119823f242ea85970b1e0ee41f58bf50a3e1ad45c0900916f9319e049842f0856319c662505b8e421b02202c4bb080a3d2e20984170836105481b8706880b12ec2ea8405099a40dc7df84711e9540be04e80c89e9717542668461012606b403380bd0c761c3c35c8bf518ee402c23a8c2497eb019c1f583be880b12ec2198fbf012606b403380bd0c721c8436086370e3e18b4215842f018a3d2c1f5903319b21014201852d00122fd27a5c093035a019c05e86390e421b0431b871f0c4210bc2158f4b19b240bc2014f4b812606b47a544bb8126019c2ea84bb20b6419c8318ccb18ea33140d780751d06331c8348fbf017a18e439086c120d6100a834c557058e333464383f5053e417a833c5d5083210547985063835a416c25d809300ce41a47df80bd0c7a1c0436f8cdf20ce418a836c0eb0191419e2ea8e83012606b403380bd20da0c94833506f88ee0532836c093035a019c835c0171d91419e31e87010dbe18e439086c1035a024c8338fc0a0d33e442ab8075058e41a41928c6ca0d306b404982a520be0fd41928c90a0bf019c05e86370e3e188403e80071d910b1e04e8265058e032282dc4bb0126019c2ea80c50826416c6658cc5035e3a0c2188cc71f7e330405e86370c721c7c390862d0d82100c004905f190e41962968404a0bf3ecc132905917e1416e20984bb0126019c2ea81ad20be3efc05e86390c7a1c8438086c10dbe337c741905b20ca419e830840319cd419625d806720be104c04981ad1f7e02f431e87010dbe419431d870f0ce2005c1195065835a104c831cc7d190241862f584b899bf17542cb858f19be338c28f905ca0bf06b420980c5012610b42188cd918ee0a9405e86370c721c7c390862d0d82100c004832517eb32247d9826517ea416613580a69f170c9464444bb8126019c2ea85970b1e0ee420b83eb09763e447df851f1f16332c66081af20b13e2e1dc84bb1f223efc20b809300ce06b47c580bca0bb17ac5c04f8b8c761c3c35c86390e42195c0d684171f163ff282dc3251f813e2e049801502f912ee1f584170772024c03385d50b2e163c25d8ccb035e3e2c6608fbf0a3e416605e8b8116fa18dc804c5410e3e1b1c2204f8b882e024c2168c67998e0e247fd86bf8d6e1c84360840289770fac20b83b90126019c0d686bf1f7e10d405e86370c761c7c38786210d72319c23084bb1f16055403d80091ff93e2e06380c50baa0534634c035081d12ee04981ad00ce02f431e87010dbe03140bd84bb18d209a423181e320323062633c63b0e1e1ae406283eb082e019c2ea90088d7f06b406380c5082e024c033905b0d7e118482c80bd05420a9463e8c6d08c609a460c803302da05325f4c59b0b1e0c640a846bf885a06b406283eb082e024c033905d017a0a841528c6718da0e247d9826507762fa413586bf1f16401282ec0670c761c3c35c90550775416e2ea85d709aa2c9282cc42d082e18ec38786b920aa3ff282bc0c70b36163c82b831902a5415e0d6809301de05f282ac1ad01260e241928c66a0a71754266859b0b1e0d6423a831ca0a302f478a813e881b1034663504f8dc219d4119504d82f6068c7728c5320970c441ac50499f5a3232823c4170aae15747305041884a1754266846100ce41041c08389208a40c41df50458baa410e04f8410a08310942ea84cd08c2019c1e04e61877e3984220503f8c761c3c35c8ffa841b40f40498067041a32742b18ebea07b0a741538c6ea05700f4052862f0e421b24815503b80e603225fccbf91f66323281cc3f1087540de2cb858f0ab6407c28d50359dae30a2805c1ad0126402a819c42f0866338a818c3eb19c940be033800900f940b62198cf4a0570fac21d5029813e409e215840c92330d7448c50179f5a405a812c5d5203a31da106c09300ce02f41c49023013a18e439086070c6e1c7c33486210126019c132826904d6008401981e303de316c020801900f20834079815505da04ac6015023813a4086033826903c63b2280fc5d5203b10bc80dc471099940660338ec89e8f0aa404981ad00ce02f431d870f0d7217546458c6d202e322479d842f1e8e306a80bcffb1919405620a8cf49e8f133407b830508c23dba635cc6b07d633d2635c09d00ce01f401e804117fa3d1c6354fc18c761c3c33886370e3e1884649809d1e12320419e8fbf00ce3f040f28fc304d208c40aa802900660c0c182814b1859404e8098cd9082a3372809c41d082e3392808c29b054a31ba807c4331e33175c2ec8f18a01b) (ReplayFast.packedGroup 6 0x1fc0058cc10a3e3d547af8b7c80ff101425d820d07d6019c2ea807f1f5a3ebc2038c67198213342b184611cc1101e25d807f1f5a3f7c20285d70bb215dc7d7820d0126019c2ea80bd0c721c8436086b51982321c2b18407102a103235ac4bb00fe3eb47ef809300ce02f431b871f0d8e10147d783eb064a1824649407f880a175c2ec84bb0aee08341dc809300ce165c2c78fbf0a3e01fc05e81ad19823d6c64c407f8772163c2cb851f1f7e175c2ec857707d6175431b863b0e3e1c3c31086b90ce22fd423084cd0d6a3d6c7f8807108c2019c6408ff100fa01fc003815504620c0c0a846b58772163c2cb851f0baa3264652905d194512ee2028f19041b10142ea85d70bb208347d684bb001615dc7d786b5035a319c6608c870856158c407cf25198d1ad6202820d1f5a12ec0058faf1fbe0fac0498067017a18dc38f86c7198218262b184408977083421984bb18ce412c78f44bb885a10cc1068fad07d60ee420280670baa163c2cc84bb06b20c0c188847f0c121ad414b864f04c22d8235ac3eb0126019c05e863b0e1e1ae43248f171972317c7f1464f9946118c60e46098772323c6458c1b07123c2c231864f1f6a0eea25dc42d080a024c033880f085a08347d684050126019c6438c83053612ea106c3eb077210142cb858f0bae176430485770a3e1ad410681ad19823d542b18c9900ce184c661420d880a182415984050c121ad410683eb18ca0c9463a4c658126417a35ad03d1981083620280c50c121ad4132826904d600dc0498067017a18dc38f862118ca08346354c658baa103a35ac3b91e8118261f5840500ce10cc30480bb035e319c63e8ca306aa0d641ad83030d6a3fe464746b5818a09a413281e304d63bfa304c433080a024c033860906b20c0c35a8c7d19460a6405e8f7b199d1ad620286b504b231947c7829f18dd319635a860906b20c0c216809300ce02f431d870f0ce2317c8018c7898bf024c0338c5ba07e02f235ac609085a03141f584050126019c63282690066078c0f78ccf18be0a6463c8c5b008201f4310871f0d6a3fea62fc0c7080a024c0338c9d18be0e24020807d0c421c7c35a860307760064230846301e6307460381690299333e06283eb06aa0d6c632826504d6019c05e863b0e1e19c47608cc386b20c0c0628f3718dd31966418c6d0532417a304c42d018a0fac202809300ce330c304826903de333c63a8c9918ca0a647f54ccf880a024c03390110975330e21684050126019c407cee3097712ec05e4609880a024c6418c8718da0a6c82f4405880a203c2098cc3199e3fcc66084210c11333e6618413083a18263048ce49987104c20b841b082a1c1c3268f8698ff0c946644c5199ea2fe62188cdc901f203c65b4b5d886633ba407c40500e6024c2ea8b5d101e06b40d5904d1dde03ac6338c230192133423e8099198a40ac5f8480f901e2fe4202835906220c0c1aa8eef16ba3eb42ea8c511982155c77382c51026097c3b8480f96ba10144078c7f1986332c80f8cc499873eb42ea8caf96fe13341928471191131fe049806716ba10144078ccf017a18e439086c11f5a175463f8cdf1e8d31fe5ae84051f5a193463f480f96ba10147d6809300ce203c6578fdf017a18e439086c11986321c66084071ead330e2028609064a3b5a657c4051f5a32bc5bf8cca995f0fac03385d5099a11848234b7f864a323a407cb5d080a3eb404980670baa203c7ef80bd0c721c843608cdf190e33042038cc7013e330a407c3eb16ba10147d680730126019c2ea85570aba2dfc4078c5301d61f9c064480f8962203c72f4b7f880a2d742ab855d1f5a01cc04980670baa2dfc07580c9013e206c25d834901792dfe25883eb0126019c2eb84d50baa11044068fdc96bb10147d68b7f067a3bbc1ac904d06060c445ae8bff198231460498067190a0a8c05e863b0e1e19246108fa102b631425ffc431195d07165ff81c496bb2dfc202835906220d541ad833d1dde41347d6809300ce3d2c6608b5d197210ac5fc82a3017a18dc31c871f0e42197c360840718aa3dc461344078712101a78bc3bb002a0e240a18c2696bb0fac049806709622d7415180bd0c761c3c35c8f17077d3d2e2198cb916fe10141ac831108663bbc2eb84d5067a41347d6809300ce17545ae8f4b017a09845b74f4b885a2dfc202835906220cf4777904d00ce18ec3878649207e3154613815b01ee118c09f4b5d8b32163c1dc847f0bae13542ea8c1b08c62d727a3cc87198a33047419065198d3b5e31d870f0d723eb480b8c8a99bf0c9431e87010dbe41847e04c7f9f163312633c1ad035e332a5fccfef0809203e2eb81b709aa203a5bfc4051f5a32145b8c3251951203e2ea8b7316de09841a48c86897718ec38786b91ff63ff482a8cc6880b166c2c7840506b20c7425d841316e22dfc7c88f3b101d2dfe6608eb9084a3b5a5b8c413082e414c83344bb897610141aa8eef0baa175c82984d516e62dbc4068ee70aae2dc42a08cc08977101477784bb0346314225dc4bb198231cc20283590606024c03382a712b512ee25d8cb692b731fc05e44bb886212ec65746bf853e3b1225dc42d19660e247fd80930d7d10162028cc9080a175425d841312b6133481b8471156f17542098f5d19d9256e2ea880f1d7233dc21284211fae337a407c4130baa))) (q (q (ReplayFast.packedGroup 6 0x32462eb85d90ae2324c6478c910bd6157c1fa8b1498c701fc5ae8b7f156e0d247df8c6296ff031403f81152066407c2158b7f0a5a3362631c0d90826031403385d517ce3b0c0c3803301de03ec1348cb708023a0c7be8c77184a303c04a830502b2318a65bc41300fe04540338cb7012a02f431d870f0c92330c2968c79184e31946084cc380ce30b46098c65190132de20980c500ce01dc5be8c6d1836025c18280bd1e2a3dda5f3c0d90826031403f811500ce175461f8c491d063e3462082791f66099404b8c3117ce09ac05e80411eb2029a62cc3eb01b2104c0628067147a2df46138c11012a00fc0ac86d496bb163c1a48b5d1d861bfc06385d5018a061c01985970772145464b46ff818a17540c3803304d203ec0778ec300fe045462c842b0dfe31fe0d88c2d184e31f62968c1a8dff18a437f4c65860a3dd237fc0d9082603140338a3d18f22df461386ff182131661dc80c50baa061c01a840f08692ff662c8f0117f91bfe0f5830502b21bfa5ffcc9318da306c2f58305150d2d7606c841300fe04540338c4905522ffc7d68f1b1f1a10ac55b8b5c97ff01fc62482a907d60364209811518662ffc7c6842b17f12ffe03f80671f663d3c5f34bf980fe31241dc858f0b2e147c15480d90826019c55b8435188a17ac4208b5d817a18ec38786b9200d0d2603f85db0baa1c1c1a48c3b1992026c7758187004e03ec5ff807f1d6630ec2ea809b030e03ec60681591f2e019c209842d086610c46638ccb198a0e245fc434980fe176c2ea834918fa0d2462d8c6516ba3e4463f901f20cd2d765ae855698ff0d242ab870700fe019c2cd858f1f2201d480f82c7059e2adc20283211d8630cc1528fd098cb155c1dc8b5d1f21316e2ea87e696bb0b3481d43498e0e01fc2ea858f0b320314209842d086610c455b8c6518b6310c5ae8ce51d86061c04b8c2908fe03bc2318b63069231fa632c07f08662adc2188413018a1c1c0338b7f012a0a8405e86370e3e18846324c5b80fe10cc55b8431085a104c06287070baa163c2cc8c5b16fa3104673809505423b0c0c38c2708fe03bc2318b6318ff0d1c7b74c5b98b63eb403f8433156e104c062870700ce175463f8ec3030e03bc07d8ffb147a1aec1508701191e306c602864b195f118c7f34c978b36163c18d824298ff316c7d6807f08662adc2098707186a0a8451e4c5b80fe10cc55b842d0826031438385d518fe31e45be8c4119ce0a9404a8c5a98ff01fc2198ab7082603142ea8c7f030e00cc1348c970542326e1528c6c992f1c1c51e4c7f80fe10cc55b84130e0e30cc1528a3c98fb310c635c09b1dd6061c01380fb17ff2ffc0644c6580fe019c2ea8c3f1d86061c61280fb181e317e01f815900f1316e7618187184e03bc1828f9a97ff039407581a097f30fac231807b07762fd6779862096c301fc2ea8c3b190e026c5b04b7f80fe175461f8b6119112df603f85d51882322c5b0cf39030d2ade0d881b518563b0c6224a3d80ce025c62d480f8baa165c2c7851f16f901fe03f870781b232da35ac5db0bae12ec2cd858f063112ee1bb8405957a28f203fc40500fd10362ea8f3080ff103403f85d519ea108455b8e8319c91016206840508263c62206c40509760acc25d840d00fe10141ac86b5052e1c1c181809318f60c4478c8c2917f22d7407b81ab1f351c1e20686b5052e12ec1ac830306aa0d6c03f809300ce3b1433a866d0dc21c7c31f8681017a0aec0d7855d16ba155a35ac4bb081a01fc1ac830306aa0d6c0338c8d013a3c2476a826918f609ac0f182991dfd12ee03f84bb18fe4122322c5970b1e145a25dc4bb080a3b8c03f809300ce31ec66481eb035a3b2225dc40d00fe31ec6468cc9054a02741348265035a078c1358bfe881b101464b407f880a01fc20984170836105478c8706880f1754797407f880a103415984050bae1764206857700fe175425d8b7f080e3eb4407864516c232ba322c40d080e3eb403f84050bae17642bb84bb1f6e203a203cb7f097610142eb85d9081a15dc03f85d50d6a19140d681ab080e319a322c40d1f7e12ec20285d70bb215dc03f809300ce2fd46608c75101e158c04e8ebf1d9209ac3224bf5881a3efc0498067017a18dc38f8681097610142eb85d90aee17545fa8563170e0d0415d4bf5881a3efc0498067017a18dc38f862100fe10142eb85d90aee12ec35a807516fe32045fa807d07c20fc466b838b07ae118423b900b18592fd60498067017a18e43908657000a05f25bfc4bb080a175c2ec840d0aee01fc5fa8fad1fbe203c0d68b7e901f17546608cc5190e158c741880e96ff024c03380bd0c7a1c0436f8fad081a01fc0bd8f8b085e2dfc8308fba97eb12ec20285d70bb210342bb807f0d6a10bc63385d500fe103420285d70bb215dc25d86b51d063efc062809300ce2fd46608cc70ac62e0c75f852d04d609946434bf580fe103420285d70bb215dc35a842f018a2fd4134826503c609ac5ff8c8116c231f25ffc09300ce02f431d870f0ce23b04118830315792fd620285d70bb210342bb817b16fe3eec5b0c5d50ac617ac5c346b58b2e163c671851f1eb512ee202840d193232947d78405013a3c2463782a9035a024c810440d80fe10145ff8f18880f3cd4611420d993610c478c407f880a17542cb858f0bae17641dc84bb0aee) (ReplayFast.packedGroup 6 0x153e808834b00fe019c6248c371866109406b854f208a0e3461e83e720be184c00782328a9f01fc2158bf918850d2e2ea8e8300fe019c2168ff5208a00d41c68ead187a30dc61f8c33186a010c1f380d700fa188438f866d1e7d00ee03f8115108200ec7d6863f1d8631fc420803b1f5a18fc2ea809b030e03ec1a48c031d8618a41a580670a9e33646138c11191600fc0ac80951db602f42098eb92036339a2a7c84100763eb431f85d50136061c07d834918063b0c3148067012e153c05e841319da107c210901b19ed153e03f81151f5a193c03386370e3e18842a7852d18be30122a7c6370e3e18840338c5f182500ee1a58841069201fc2ea8fbf00763b0c2a781b1156e4074612454f869221041a58fbf0076175404d818701f6300c7618c1910823efc1a4834b00763b0c2cd858f0642153c2bb8421202915de53a80970baa026c0c380fb01de300c7618067017a18ec38786490aee025c033826b157a3b022bbc067183a301c6328c6e8a9f175404d818701f603bc7618b7f17d500ee03f8c490c7e30dc6208c3f1866025c210803b03622adc79d8c148077035c03f8067017a18dc38f86210d0200ec60a830512b500ee06b809d00fe00ec019826704d60ae42b18c42807701d404e807f00ce153c7e18079186200ec02181ef00720e2c61e454f80ea0554837434b90820d2403f811506963eb431f8ec31806153c63f863f0baa026c0c380fb1d8618a41dc8ced00ce15dc36a8c8b184e304404a803f02b202f431b871f0c4240c403d46d58baa026c0c380ef1d8618a403f811500ce025c32780bd0c761c3c32486d5099a132423084d1030604fa36ac62900ce025c05e86370e3e197c310807f022a3b0c32785d50136061c07d8b5d0daa40ac2968be517fa0d740de45778c7e175404d818701f603bc76183b919da01fc08a80670aee025c05e863b0e1e192432788070a5a3fc47f38c12900f019c6028caf191d193e63e8c2c8aef019c6458c271822339c04a815908c641422a7cc9d190614b4652434b90820d2403f8fbf06963b0c2a78ab717de1bfc5ae454f869221047df834b0baa026c0c380fb01de00cc2cd858f1d860c8460183b919da15dc2a784cd099213442408485030622241f5903119ea31ec04b902316fd153e4208fbf06920d2c04d8ec3180617540c3803301de03ec2bb83b919da019c40380bd0c761c3c3248b6110820d247df834b1d86201c2ea809b030e03bc2cd858f0642300c1dc8ced0a9e193c53a826b181d201e2cc858f077211fc2cb851f012e309c6738463100d303e0338ec1067e256a327cc9d1f7a307432780971edd153e1a58ec318060ee467680670a9e02547e7457784d232da1a5c3b90b1e165c28f8ced00fe175c2ec8c49186e310460785771886158c1a58bb8981f025c03f8c3701ae3f646234013984a004c6074c1998f2309c6088013860a05640094bef80fe17540d881a7156e2fbc60b4c0381aa035c6268ff696c330646018f6d1fcd210642083491e3121061a4807f00ce17540628413086610c43838ab7081a3b0c0c3803301f609a451e884119b230946078097007e05647864841869203142ea840d030e00cc1348a3d01f63b0c03f8433156e210251ecee31fa6320a420cc5919e632346728ca1012a3ffa36ac70700ce301460d8c8d007e3fa2206c07f18710d2603f811500ce17541a4840d18763acc660809b030e3e5c01a80fb181a05644208095054614b46638e8308223314209842b0e0e332466583eb03661b52420cb61081b0d242ea840d10823eb45f38f5d0c7d2106206807f0baa210451e809f1d06104461f8035030d28f64208349081a2f9c51e4beb80ce30b46498c8103620c147688cc296ff175404d818701f603bc761807f022a019c04b84210a5a31b46028c1b02b20c1409e864b0e0218f405e80d5019a312c7808bea947b01fc61f863f00ea027413282c1019121061a48fbf081a01fc03385d5108213342308a3d013e104401b803507023ab46248c33084a0f0435e86e10cea09a403f80671e7e30d251ec40d0baa2104266846106923efc5f38a3c911322241a388aa947b0ee4676807f00ce30cc620863f071209e41e08c310d7a079482748418b1e0d242cb83b90a3e3efc206807f00ce175455b8a3d013e104401a8381071a3ab461e8c49188a0f9c21285eb077a210435c870f0c761c1c05e4a3d881a28f45f38b7e947b0d2403f8ab71f7e10345f380d9077233b403f8a3d18812f9e2ed85d518d518fe03f8fe0881b01fc08a85d5081a18fc7d68c6318a232342968be719c9318e063834916fe3b0c2ea80c5030e00cc64b85970b1e0ee428a4bff98363c746254b7f80fe310a31fc07f081a2d7455b80c5069217547df863f18863b0c0c3803301de03ec1348b7f17cf3a0c66e4b7f8e0e32da5aec0c500fe04542ea902d0856310c67281870a5a00cc1348c8c8c7f163c1a485970772147c206807f0b3233d46218cef1d8617ac614847f08c62daa2a7c58f0b2e0ee428f8bff191d103606380c5069201fc2ea85970b1e2d745bf8ab718c63eb43148be71d86061c01980fb192e10347418514881b3eb4314807f156e0364209811500ce10d41e58c91012a02f431b863f0e3e1b843108703199e14b42068ceb0bd6157c2a74ccf81b2019c6168c1319f200fc0ac83f500f5)) (q (ReplayFast.packedGroup 6 0x1fc2eb85d9002633043228cc90ae233342af8f548027024c03f8013013a09941358fb304f2166c2c781ad014e00a40a140a78016029c5ec402980260274134802900663ecc2ed859b0b1e175c18c814b02ce05ac0cf8379030e02e2053c00b17c610845e4806b014d060e2ea8a728173245c1a0890480ff004c04e82690016166c2c78599030610cc218807f188a30fc61d8bc5186602e41908c1508fe0c142318a5880ff004c0c1843108660274134800b0baa163c2cc807f17a6332c66280b9184611fc2318b18830702741348029058e155a03fc09300fe004c04e826504d609a47d982791e86404c05380b90b1e166c0a1c3210baa2cc41a38a5a817300cc014859b0b1e0c640b7814a814f002c5e48bdd178e2f0c152804701a63ec40534013802601fc7f081ad0356319c6638c871982308c79d840c80ff02e461d81b1156e01fc60a40b9835a06ac6338c2300ff3cec0c14013995202e420880b91fc2166c2c78013064201fc00585d51796321c6368c1b192601ac07b8305041a097421784cd08c2050c32587010ce6092c62e81e5046109762ea8c8f0bd629e2106c5d50b2e163c28f8a728173166c2c780130642002c1068c3b178a01bc07480b90862097205ccc33182a0c142ea858f0b32060c61f847f01723112106c01316e2166c2c78321001617545e58c8718da306c03780e9060a083421887a10191083660d85d50b1e16640c18c8908fe323c05cc46314d1004e64280131fc202e41068407054211dc1a442a1990a004c7f0820d080e3cec20882a1198d10461928fe0880f163c2cb851f017203a40388325198e33042968833019108360098c85017208341a4847701720d240b580c3086a13040f082cb1966163c2cb851f064a33246608ccd0a5a157c5d8420d990a004c209807f1e36101c79d8f43082231e41068fce8823004c64284071e763304206c52d101d101e1508325198d0a862eb84d50baa33042968b6e80273214038800b002603ac1508f910ab6032400e840701722f12203c0eb00e205ac1a483cd011d0a8600980eb0016165c2c7843105422f141a4840708190a862198cb3054232e2206c16b03c239b42408f528543104c0098c851e360a8439086db01720d2423084b6880f0b2c1a5c51b0aa50d260b5807117d10a8621884130d820c946628389080502e6005832517a5004e038807f001602e45e28c43185e03a406e801304bb316c06440b9990a02e47c885d71e761354038800b0baa0c945e980e9101a032205ccc8500fe004c19280b8841b339406e8c548173332406e8c5280ff01fc150829f18e901fe64d8c86802710c47a1843308263c6c05e801300fe02e420984311e8602f431d870f0ce2061c79f8c74830f0c0c20240b9882610c47a180bd0c761c3c338859b0b1e0c64762840518e901fe165803b9f52154a009c63d0e021b7c31c87210cae104c6438c35191e12dc23090568017004c05c803b06aa0d641ad83030622002c03f8eef1dca061c2158be680ff002c01d820d0025002e009825d1f1200ec009807f0016097404d80731dd60d542eb85db06b20dfc0e780c908660c4405c8c1d0366328a03fc25d002600ec1ac831106060d541ad8fad1dde2f9c03f81870866330212ec01300760d641888fad01723b94790863f1dde403a03fc0b900fe04547bf852d1f01061e2ea809b030e03bc76180b904ba3c740d98c5684bb305c0d48c2a830710cc7c840b9802602e401d8183041b40040054183802602e4383803b06b20c44181835506b63eb404f85d51dde10340c3818317ce03bc2168bff0546330205cc707002600ec1ac831106aa3eb42ed85d706920d2c7c1840700160dfc78084111f1202e403f8115180e320c5f6820d194200fc0ac825d07d63e92208cc1d052e306a203c5d50696026c0c380ef00260d64181835506b601fc08a8eef04c22ffa1a5c07f022a098461a4349802600ec1aa807300ce176c2ea85d7081a026c77581871f0603bc0c1837f039e03242098349017a025404b8b7c8693004c1ac830300ce18ec387864906923e9c09e434980fe39ea0c1c5d50136061c07780131f060d64188830306aa0d6c7d6807300ce3bbc5f3818317fe030c20980951dda02f4600803f1db500ee009807f0b36163c1ac86d30639004e03f85d5002630ec04d8187006a00ec2078cc6807701fc0098eb31876175404d818701f630340ac834918063e5c08a8097007631d47d68c87147a14b4660834b1e5206cc8078cca8697104c20e864d198900ee04b807f00263acc61d85d50136061c07d8c0d02b20d246018f971eca188c390862f007606946298f01014a2fc201dc3490026326403f8eb31876175404d818701f630340ac8c031eca188438f86470c6e0a6404b80ef00ce02f409f8413083e11842668cca80270d2403f85d50076027c0098fad147a40041a59027156d0d2e2ea8e83013e01fc1a58407187d0d2e2ea809f0696101e6348186869701fc0338c371e36312406b8425017a18ec38786b900fe312421290071885004e2ea803b00fe004c55b842b099a11d45f74013869240442ea803b1d06027c200807f0696101c61f8c7701ae3b0c0c380fb00250d2e1a4803b20220d2c2ea8e83013e166c2c785990a9e3b0c0c38321006a104437f842b185231ec67a8cef08fe0c142f5846314dd) (ReplayFast.packedGroup 6 0xdb41a84c8580a6023a641c5250a422c1a392c7250e21320626c8e5a98ff148427c8c7d9cb2172a27bc4d909ed31ee2b486190e3131e66008e4c97b32f641dd4c77882e0fac5ee83be98eb00f40524c6f80ba04aa636c511048531ae32c863301491b5636a863098d3181c3114c6780d24142632c0610071318e0738177011d317e27385c10b45079e14b81e704da098a62ec4250779316e23b8c598202054a62bc47118ab10bc1ee4c3b885230ea629c2e1066e0bea628c285189b03940584c4b89a212a2354c68f0d51312612f85411bdd311e1a38ea8988b047c17d4c43843a0be2620c5bd1d3530fe22684a8825f03ec0c04129825e007c0944c3d8a8217ba61dc39307b119d633a86fa987317d42f443b78a6e15ea1d6c3ad00460eda61bc05b186b0e341d74c338c9e0bc213bc091012a09da618c22905fd30be0a38c2d8b8611fa615c5c3063530a619782250601309e2fd85e8984b0b541a283089847167427f84fd00c20e3c1d74c21865e17a260ec2e105f9306e19782fa98331a7c3478604982f12c42544c1583a60de2609c5e70bc215c2608c5fd05960dfa607c7130b9930362fe85e8980f139427180388a67025c04a8532980b2ffc26a4c038b9a300675e836097ff07440644277856209da5fec22505f12fe616b832c97eb07bc1334bf1812e02545f64bef857e0dda38ac7150b992fb626c853497d70e2c1fb83d697d3016c7814be797d206ac5f34be997d235d40d98d9c97d306c40d681b51aed2f9e0d781ad1b212f9679986b697c70e241f68be1877a2f765fa807c97b32fd403d44c389862f4e22684a697a304040c04bcd8186155a083c107030107c62d181f10072138c1164bcb889a12f42534bc988ea054a5e3c0fb0312060223ec38b08fa1c1a5e2c0d30092028a5e1c1811dd204242534b7f80b602c25bec36d03c12dc6283850d0b450e561cb83950b452d860938b5d866e0be258cced901792af602d8ab78da20eba1b8c37306e217a2385c5910ba508d6385823494e70b8417c4a6987f6023a51ec4190cc9256e02b80b0922f00f41f8807b11133e8c0524841857e3e12407c0710191201e1518f4c8e4f039402c8283016119ee0f382630cf6083a391c127025e03f417c472187060eea38fc0f902a519860df80a51e66198238bc6d107651c3e05e801707791c2e7a283be8e133dcc0df4707885e0f5a381c2d7064d1c067ca8e91064d1bfe02f8fcc85130bc434686a706bd0a1e14482870bd11bf608d821500711bde0f8822c8deb189403e46f3870e13ca375c38307790a3e21880c885170a3c2f3828a8d070a5c34182628dd31b1c21d46e380b2038c143819701591b8607180b08dbf00cc08182fb04591b6e3128fc48dab189403c46d387160eca368c391071e168a362c1af0cc91b0602c828901611afe34a868a8cf719ac33d40af80ae02ba18fc14d0b860c6218bc3170b2a0c7a35cc2371e8a0ef20c1c06b03051ad60d78f0e881b0a5c20646b180d63b22309c06d0c251ab606c90388d57106422046a5883e3cf2351c1a51fc91a4e20b8ffc8d030244802467f853e3d8203ec06700f901e6033807880f7019c03d4263812a098a0bec09302f90ef603683bc8147024405143bb80da0eea1e0c06d07810efe03683be846b01ac11a423980d608e211bc06b046d04fe034813e828301a40a0413d80d204f2201c0970805029604880a48ca31c5c32846758e2e1ba2338c7230cfd182e387860a8cdb1c3c379466b8e1e19aa332c71f1fa9180e38f86028caf1ab435546558d5a1a8a327c6ad0d25193638486fc8c971c2437545858e4e1612324c6a50ded191e35286e28c8b1a94368463f8dc21c0a31ec6e10de918ee38086de8c731c0433246078e42181a307c7210d61161638585848033183c00c460b8c160062303c6070031180e30180188c6f01ac35f40b5813202d227fc5a709fd0bf62d482fc85ff16a417f440b813e102a207c09f081d090e039824284d302741344267813a099a254c5d5095112ae2ea84aa895b175425644a78baa129a1ecc07507b10546038815082a701c40a9408f80de023a056c099015902ce04c80b2829f01c40a7414d80e2053227ec5a709f914162d385048a03169c28045038b4e140a17dc5a905f50c062d4830085f316a417c45d38b4a174a0c0c09b030112be2ea84ae87b701d41ed43dd80ea0f721ebc07507ad0976200825c8c5f0e4c737462980aa399a308c0731c9116660058bd88b13002c5e6457780162f2a2a7c00b178512ee0058bd28823002c5f040af832602ba206c58904c5101e03881651dbd101607c814b80e2052a1efc33105190df602780e11e0502be04c80e3015d0dd626881dc869301d41ef42c78992132c22684ac85430df42f0837484bb004c12e83550baa165c2c782cb00763c1a132c6a50d890976009858f06aa17542cb82cb0076145c6608f5f1ea908ce38f865483073b1412f8e7c802732a400981830b36163c761831b0bae176c25d42318032184433a41838016060c1248bd0841b00d41da418380263b0c2cd858f064232a42028ec3041a0b2c7d48182841b30841828c72802730e465483251fde004a0c3c00b17a1004e65480130d69050e217851e817b01ac11940a780de029a05cc63d0179029e2428481011d01fe1358029809e038405840139872)))) (q (q (q (ReplayFast.packedGroup 6 0x40262de85d2816b016405a5007855615d2802c20720070b5417850018bea15c27ffcf1d1ffb146412285749ff7081c17a4ff9836e3ec27fbc42d01913fd6155828c9fe708fc28d4ff185863f9a7f7c39b09d53fae2df85149fd30e4c214840a9fcf0884146464385aa190a28ec51d0b9927fe290852513fd24de2908525126d2c3e2908523161d3f9634f85ad0e2931e619f8c788fbf38343ef4fe3868a31e27f0c5a50bee17a27efc44f00713f7615583669f573eac2e64fd98b6a0d142f74fd7847e1462748ce910e053f561a08f2b1d161c0a74fc6051d3e3caa7e9c39b071a13f20fec1fd03de13fa7e8c6430b9d3f3e21685569f9313847e147058df21c142b34fc38b7214527e0c541160d3efe2a08b949f7b044c436451d8a3a1c4a228c4510b4514d626c85351cb13eee19e8f389f6f11440a48c2c9f67044c42c4c398b4a30e27d8c5fb09a93ebe1d18e288ceb2fe47488f948a6b19d429a47258e4a17327d4c5410a4217b27bbcf7716193e9e2a08e569e433c847264e539ca639327d2cd631ae217ac6b64f0586823c123bfce0d0efd3e1e1108504927324e4290893698ff0e8c63f4ec58a46396266bc54119ad3aa606c8ea8988f16d462346fd84461bf236fc0f90dbd103604a840c8cc3033c3304ccf81b23b12665cccf199531de06c8c769ee716bc7c34f4f81323dca5bec0eb16f9011e0238f4e9f47034c0524fa18bf615ea48bc0d3122d1aae06e86aa8d4b01b43524f6f882a3dba78fc0451e3d3ae60808eb8988b0cdc6224f9b868a3a52340c0cd0d0135d619a8d749f2f047c6294f9180b208b27c7c093012a2fe27c6c42f08e22faa7c5c2ab06f53e262cf851a8c27001c3094f87888a11a27c1c5af0b662eea7c0c5c30b820f6a7bfc4f509b22d227bec5230a4e2e8a7bdcb0b1eef15045824f7589c21452584c5230a422c22250c10909413dce03780e11cd108e60f282a504713dc62d186d11d6313a401c45ed8b5a3ac42f64f6f870a100a0fac1f504cd3db602683ef09e20e9a7b3c42b0946132279bc3390bf63cda7b2c1ed04853d866b08cfd0496356a7afc29b01be159472f4e6183ba39840ed461f8c3e17b2330c0450cc13d6e0d98463027d3d660d9813c9eaf0ac41b34e359c6a0fc41f98e409ea70fcc6684f25834a03547a94f1f819e0292706ce0d1e3e01d40378f251a313d56013801b02593d4e0ad870900f13d3e13980a29c6b38d41fa8e369e9714dc6f74f478e32173a706cf1f00ea38327a1c67708bd185630a843e9e83097c7254f3f8bfe0d5a79ec1eb0d613cee14f8f669e731c947954f378a7217a279acf6b1d1d3cc612e85989e5f118424d4f259a420f9468b4f218e261a347474f1f87c200ac00d83ae801b1aec7a48e711e9a003409f4f1d89c213fa28ec68d05e9146628e85910a3136560d28d949c1b38341f983e71c29383670683ed1c213c6e1f38e0e9e2f1364736ce6d0b9d3b0e0f28ec28be30d042f84f158712100a787c12d02f13c3634682f099c7338c2e74f0b818205540f08ee697c33c2468c4007802e001c5f04ee780e201bc7734f0987d60fc47064f078c423bcc1dd4f0197ca029277fc5bd19dd3bb629d85e885130b541444eeb8aae1472773cee51dce33f4038806f1dd3055c67f4ee780e23b940378d089dcb3b940ad815d1aa93b966ac81591af536b60ad8dac9dc70d7c76fc6570e591d2e34682f28e631d2c3984edb80ea01c40378d851a32056c6d34ed980e601c4170831c9daf01c40378d891a3a056c6d54ed180ea01cc764c4e10a353b1631386bb07d60eec004807a9d870a6435846138c2602f275cc47702de0532759c1e5054e02f2754c43b0deb1bd43654e8d809e03840474e7d83e60f62250c4a11d5539ee227839b0b4505960b2814c8af3017c1da45758aea177c2bc4e79885a0e6c2054e6f91f6044c431474b82261d2a736c7130dce13ca733c5c30b4539862ff8e789cb30e8c724c4d909e530ee22684a7187611fa4adc5e7033a256c0cd4def89c213f261ac4ff09fa018461a4db987520eac01c420d803e08326cfc34506c1367602d80b49b23342c6e583e71b9935de2dc8cee9867136427a86ed98661bb26bac099013a14ec11482929a8f08741454d3d843a0c0258ccb1900f933e66f38d4d04de37da67bcca1101933d604f809b095533ce2dc85d299df17e42e94ced83ae0dfa3f5c7eb0ea933ae1a38c488fd733143f54ce78a6e17a2672c09901363262671c7130d1a181266fc1131d453376110828a99870cc404c809d058a330a66cc0990136067a662c3330132026c6624cd7868e395a667c27104da351a666c7130d1a3e52665cd3d04de36e2664c4d909e9331e04f8359002533160e9819c99731ccc089874e996f16dc74647a1805a054c0a587a1197232da661c53905211a8632686a0997300b46508152996f122c40b4c9b99361ee41a0879699370cfc1a387ca97c710745f147a1805a054c65081310f420b7464d8cb38b6232ca654cca9061132ce1848caf8b9a32a630e871c994b092c1bf4c218b523082651c5411b3d328604f809b193b11342564c9b868e206a64cc3330396067264bc099013607340ce4c938132026c0ce4c9183f607f42d14c8f89a2132a210c42107120f02646c097083e1992645c121060109ee072827b0161322621883dc990f) (ReplayFast.packedGroup 6 0x3a1429b8c230b4e13fc2cb859f0b222adc00e801b00be40ac24a814718570d54615502ba05615bc2ad8e7922be129c8b2502b8192443c8aa85709ee33a1429b8c230b4e45b48b7835322e2080411384fb042e1dfc1d78c3505d600c400991731ee2447c8158b24a2e714dc8b6917109f630d461185a722de0d4c0098e85042e0bac2d185c5164a11cc81551718b4e14dc27f85970b3e164455b805504ad45be2fe857aa2db3a1429b8c230b4e0b348b58201044e13ec10b824b0efe0ebc61a82eb030e00c4368916d1ee212528b6c77f0b8a2c94261c4c3019145ae29b85a71e3a13fc2cb859f0b22139455b824300aa094a8b4c4a71649459e2e0851a8eff1dfc3ef8e0d0c861e6210dc4e5043613fa0fec1fd04d131be0d0819d01f631ba890d10f224145968879108a2c7017c09551619942450401c515f8ae22b5e219855a951f2a3c56b515d89ca454a8abc44f0739428e2e190a29f073e0c5b54ee9866e06840ce811b22ad064602f8191075e0e3c256427584be09d26e1c4bd187d16266e18d4d04e2379a2bbcee51a123ba467e454f8b1215dc2a7515b84da0d7a8acc26d0e05455e04d8038a2ab17840d051538a6e13fa031c11d00c5452e89285749997332c6f08d4304e636d2828c09f229540ae29b8c23094e40ac828515186820ca2880c69d0d1a3e4c7ca89dca1fb146487e862e9da705fc8804e67889a399a2bbced51da609bc2bb514f80923e8a8a6c1010295220e46e888310ee19d612f8674a2970e3401c5149881e138c1c68502a28f03c409f5045a08a004a821c399208541de0a6831c978341dc25649db9782276a612c5b518492a3e19f8a8ea28b0d041b051439f2e0b8418fc31f062d450622a817f227e4244256513f894e12a4205817f03e51afe80186bf184932a62d68ca91d3144f62e091230b4529261a08a48a27700fc03d5139871644a289bc25f15a52f265e48178a26b0c74899c1050b452f0612f8bc0a2630fa41fa8d1888a3170c228512f89fe167c17c512d89fe167c27184e505fe44ae08d8038a2530b8c1728038a2470b9c891510580e64412893c47908de168a892c0c30ab530be1d7838b185d448e1748038a243156c2ba4e558b5a395288fc4cb086615d230fc5ad0c3d29261a38a48a23b0d5418c511b86aa004a88cc147062d445e08f8300985f12746178494a22b0d041934f9d86820c9c7ce85f2a22716f4886511181fa03fc2d1510f81860782886c2e9063107260e480c8a217067c7df8c6ea2133aac0cc4e919f2a0d047485107999a3caa882c07122070d5418b510188aa12a287fc541068a395a86fc02d21bd43f62df8516a1f716b42d78b6ca1f316b42d88a8ca1ef31640cd50f58ac61852879c53d1fc128ce1c583da940328cc2918a00a1e3136429750ef84aa321412750eda0ea1722875c5ff0a7a30827c5cfa718f60cf47c54eb7836e3ada72dc2071cb543a61038fd19fa216047a350e78b5e0bd2872d0cf05f1438e1a2835ea1c3113c73d839ca1bf00740958cd8a1bb1b9c76250db868a15041588ee2a1b3416c36450d7818613327fcc4b11ff143561d18ae6a0c340a483050d38bfa0b3c1bf50d18b7e168c758c4e71d61423e274908ea033081c17a4f718b7e3dc2392c5ad0e493d1e7a384f48ddb17f480c44f78dda13da867c215044600e2866c5c1047e139c1e3851aa1970f2c28d50c984023a02753c5c31d4d431e2278c5ea18b3e6421d4f478c963d1a607c5b1181d430e1668574a18302e431d84b69f7f067c0b9819c972f3efc5cb50bf85aa044c17950bd82f6066a85dcf9b1d26400a85cc4d90a6142de16a90b5840e30ca859c6a905e542c603a828ea15f15ec12583fea15b0e541a450ab8a7a17a2854c46318ed429e06184ca9cab39542e650a5844a1402851c44f0b4531ee2a08c7a8457048c11582fea143174c2dd8496a13f0ff4129509d8dc2426e02d819ea13315047ec5097856215a284ac3ab0a01424e2c984ac9163044c45850918856102a845c4e12115420e2df9082a11f08f428d508d89c21402845c3cd1fd542262e09082a10f14dc78e50858a6e1412841c3cd0a351b860cd86e1033d42062a08566a0ff008401b83aea0fb089c282507b8d2a08bc83cc2d50b620c1a83bc42b09951ce67068738a0eb16b42d88a86a0e7053418b507189ca085c28147d59c1a1f52837c5570a2941ae037807507fd41a62a085eca0cf02c40d05065817e0784649506383c20672830ce83207941760cd819f01c6078282cc2270a01415e1c6840aa0ab16b4751505388564146813840aa09f177c2e9504d839e0dea824c5c1047e138428b50478a6e30e2771cee30bdd31ee63d8f2aa083146c28b903f88620f5a786c2070a42396e2d68e5a961b0e342074aff961a14842938afe961b2e9c2928b0c9cb73cac72d87130b023c3281ec14b08fd40e61248518a06f0b54751503580be0ec2819c4e5042e13fa818c5bf0b4540b611e84e903fd40ae2168574a04f14dc7e950018a6e400230bc6170b950a261a28288a04b31f4724502380c20eca607c2d50e1a303a810c98f136604e443c501f8b0e162c28a501d8c7a1af280dc2cb0ae940661658376a02f13842e08ff2a02b044c42d5013840e190e3218e4ca0230b5412d42f58b9a1c4c373868d09ee117417a500f859a0322805c5251cb1)) (q (ReplayFast.packedGroup 6 0xd9c0db84d509621114089846708ca117c75181330706013427883a705b21aba8d0c0bd230626b44c885750a7e26bc225c3411ca911268c189ad2316268c439836512f216bc089851c817b0d944bc9183135a46848c589a3017a269c29b85050402333472740bd85960d944bc9183135a467c439918b134626a472787130d1a02f44c3823f2346093a05ec36512f24694105820509de462c4d1813906ca25e416a9183135a16bc3b587671c9e32cc388869506160a9405e866f181e11242258606a34b0d944bc91830c8626b28d1c2011f291c1629b8704a343460c4d6861b873e462c4d1836512f2186c439919f891e269230dc4450226117c30d8e4ea33b111460784ef0c85466e0e58333182146668be91231d4d462e8c5836512f2460c4d6899b0a4e26ac29289a7135226bc2d69011a10e08047a590111f9a261a8cbc2010c85465620a843ca327018411651918aa2145a8c1d19323050d961b289ad2322464e2fb89a4a3230d944d691838ba616e44d44bfd844a2ff417c85e70bc21c2c27f4bfd8b2a167c2e985df09fd0d964d48bfd2306269c29083651355463e1a28e5486cb0d944c8918d865e394e1ac86ec86cb261c72989af068a46347cd84b1134a17ec726857509aa1c7415581b70cae0d928c6c53f1fb226ba8c5c48113494626222918785ba1c328c1cbfd130e16a43b4876d044a1384280908709fe0e7c4d585d90bce149c4cd83ab075244a417f810d1c9a1c4c33b845f088611142d185bf13452ff68c189ad0b7a174c2f08a731d3a017474d89ab05c21da43b68bfd134e148c4cd89a9219a08fc86786df0639460e4d482e10ed21db42e0823f06320c748c089a70a4a266c86691830446433c36f9185865e0d528c1ce8106a9460611284e122ff0be42f384fea2fb139c1e9851aa123167425484ad073642426a8cdfb1aa2099c1378df0a2f70cbc539516f865e44be1128a728e0b0b2c8b7464b89b2192c326912f09e914be382852ea2f3018482851778712107403680970356190413284028c13037c3044fed80ce3fb261ac17d186a01ea8b9c41d07120eea1b5c36f06d617a26d6d1730d4d1efe2d78ea48f3f1efc1a2879e9a3f362c6d68d1ea2eb0cf439251738d3a45b28b8c5c7093145b616b83289c770f9c71d516b8b863b628b2c07300e2457e2cf85910639452e16b858498d331a403e513f85ba0cfc183512fa172080412c828ca243170476c4239992209a2118c1e5046208e2667c417199d442e0ab910aa22f0cdc88b4f87865e3042115c33704553b362ff8ecc9e8b14ec7c3404781a2011a10dc53b0435059607c8164830709840c146b581261ad2006c069001910862108f45046d442e0d2914697b30fc4021807a8d47056c66783eb1ce21a8c00a800517b144268948c44a20301440474c43866a310a859c4fd206636e2838c05f075d416617282faa0a742cc8a24ed185d20b9c2e08ed109c243346dc90592245045e29b8117066e0894897502b8136027c2565027859a093a7b8c5e10af52af60a4831c91bf107c78a4451a24611423bfc09b013e0b1c67a4145828a0c7208bc5370b4e045c19c82210586141427f82950b2e167c2c88abc8ceb0ccc0e98c1089c7097c38141f18a0a13fc27183ae8323167c2c8831a822f14dc33a8fa10a6e064483e8f4b0cea07c4282916f0af6178408b912118dd07c68a580b0822f14dc0c886750af617842d38c2320e241f428284fd09c61dfc2cb916f0b22167c88281f1022e00e404d8099221507c688285e119b207c40a2888386aa0c6a3bfc2011f421dfa33ac537032213f42c8859f0a0a0b2c122911d0a6e064427e85970b4e308c838907d1e96141410084e305560b2c3bf8c2711be0b34058824b0cea065424d8c131f6213042ad46758cea06344414c359df6188a441c1b70936370c44146758332453433a48df8a6e06442828245059613f42c8859f223a14dc0c8907d059a02c4282824b09fa138c10090711e96308c3bf85fb11be045c0f98c2f8ab615c246fc1cd033205e42428c588eff1dfc5929141227e45840f984ca832314dc61785fb032215ea2e2c16f062d143e28785a288f30ccc0e981a0832330bc16582cd16fe171423c8e850a6e308c0c89163220a237c61a818d095a414c2544c358332026c7b848df859611e4742819122c60b345bf82ab0a6e44240db8355186a220c10084ff0b3e237c18d4c358b2a164418f824509fd237e0988b31165e3a6438d871d0ca6195c1b3889713da044c0b0488396622cbc74c87130e3a1a3432b83671f2a27b20c8cc2f05960b345bf85c508f23a1429b910511060ebc01884e3204e13fc100915f021a06445988b2f0b5a2cbc28e8a069107073400e805f205517162fd85370b4e17a42cb8c35223511e616682cb185e3a1429b8c230b4e45ac100822709f6085c1258245075e30d41758f31006200ac1c585a316fe0aac23c85190aa2032223cce850b8a12145e5847922c619d40db8b31165e3a6438e865706ce2a7a33ac1990aee05ec441910111be21e433a8884a2033a64389871d2202195c7cf515f839a40ae0cc8eab1ee3032425f8fb0985f14dc7b88fcd2056308c8b88227185e447e56b8574a0573dc47e682cd16fe40aa7e6c5371e3a138411f9167044e3f32815c2cb2056091424e849506aa4462815c2cd0596) (ReplayFast.packedGroup 6 0x16e474d91e681a3057c0688291060b40242fb8820852320f40afc0d1202e057a068c15f018a03441488305049609248438650860b1fac18246518aae1462182c3510d1e1ecc3e491db10a50a463a7815f01a20c1404c809d052214ec8d982210b220a4c2f085d310790a4612580bf0fd60b4429b84ff0b223a6c41e40d18e9e057c04f8099013a026c3f582910d3e1ecc42487c90f42194419f8d051a1e33ec6948d131a02098406891768d3f057c3f5869f0d1e1f0a34fc15f05220314347855b0d3e17d429b85728d3f03142ad883910861ea44198541068a34ba347c0c51f92155c2fa8cf2860b0c144194651813a026c68891d91a0d0a463a3875705221a3c1a086510d3e2ff435f86a50ba61bec3c446a584021a9478246bf8132027466546a58b6a0d0404f820121761afc70086a51c051a7e04e87ab04be3792328c757052219443b886fb0ba51a3e3dc868f0ca21dea347c33f1096026404e825f1c96350c6f0869f04e61a3c6da9003044a1e52148c0c5013202742ef85e10bee17d414885571f921d7c3dc88510ef61d44425475f90721dd43aec341013a312441147578fd61e5c32887650f8a031404e87570bea1f2c3e3855719d51d5e2e985b90f851d1e42487b3013a00bc3f587c90ca21de43a38243048e421c427875185620cfc12f8de08e8f19443bc87eb0f9221243d9809d107a138428c851b0f4214fc2df82dd067e097c429880b1bd235fc2318f9c8ca3026404e8cdc82bf340c0af8651106220f41ac87468e9f1fac1a84747813a1ecc04c87eb0f92214c1a287470492091c1458ccb0ef11d1e2da884909b2146429f8fd905ba1ca438684432056205a3a2c5951f11194632885f50132007404d8745011a174c63185b902ea06643af47458ca217d406287450ba616542dc855b182615d412582f88e8b194400e80bf011e121c2fa80c50ba612342dc855b182630bc80d857520ca14e41258cb9003a00b4092814b0ea21d743a787470e661d5c10381391aa51bee04f809b2125194632885b9017e00744108491091a023a328c5d30bee208467785d30bc203142fb855723ce41bc123859f05f219443f887f90a461f3a328c09b06ae0314663809f058e12ac016808d20ca1d2c65c8fa51035057e0af8c410b7a40242fb86511041057e0af883d0b82194611f91e682bf340c429884902be19441a086fb0e8a08fc41e4745805a450c3b146fb813a026400e802f0df608b412585391ee20a4237dc099013a1bec161828a8df702743bc879304be36d2328c35b06a9057e424801d005e1f241658cc302be08b48c5883c82bf1f24661877904be340c41882e1065e3e1c5398e9d036e091c08681710e8a20f42e08519063a14fc09890b902be194437d4d039a1a4774062809f013a20f44218eff06aa1f0c1a08d291882156468188329a1b47744198359060b1e84062809d0ab60c1468187a9068e210a681cd0f0a5a34ba182c02f0486027c6948d031a1a0c143d451dda3ba478c2e08358a3c747948f191e7818a3baa8f2d1e523ba0d646208816a3c7478c8ee51e5a3ba027c04d84ad0b26167428d91e3847e0d628eed1e323b91a960d580f70d4a404435b51e38b7203140189045013e026c2e985f7058e2036255880ca3c302fc04c809d04ae0a4c16851dd90a647748efc5c10d6147763d991db0fd61f228edc3451a292fbe1988bee8d6308fc28d859f06310a960f282a50d6147661928d26a2ff16442ca917ea3af00dc01a82eaa3ab08fc161824ea3a7087488b4c398a7230e28e8c1810959473e2928c7ca39b0cd410e828c993f2f7c64f8cf0a397039c64251c983ae12527f9c58b0b0e0f347f94f6b8bba178c2bd4c9f87d6338209fc0f1036604fa06bc0d901ae327a0a0c0f102811b962d88f6b200516062c082f089e71b942794cd1875a3342780c0d31e0245ca8e3c1b1228d2f6606c8bd8a38b075c60846d380aa1b4a480c1131201470e2e08320a3830b5c8dfc25f06593f4e7e9840aa37b37546c683051c113fd619f8e4b06be09647fa51bb8556192a8dcc4710c5d46de8888038a36b171c24e51b3844246c629d84fe88a3114401c51af886641b28d6c5370ae146ae2f3819ca35317542f451a7a08a0e340094c7d98fa402a8d2c34705ba0c9a8d0c4330aad290e56783471485467e066807ca31708fc1274ab195620d045b6479390621de41038792a3070cbc1bf50119df605f27e5c0f7027d3b06199819c9923324413349a39f960ada4cdc389083a0ef2439c03d00f50ca616e83288edb18144c041c586220a8209ec1a5038a04f23b5c095052e09b476042bb852e0aea3b4c05507fa023a3b3c10102991d2e028812a8d5f039c0f0461b88520e4c1a4430b80d201ac18544658ace3dbc878444986620afc1bb85df05190f7e746824c874f14e41ef436781f2053a1b2c1130e9502f63b4876d230626b405e89ab0a42149c4d3899b1352169c27083671bde14042ec8217044e0d944c3823f0b824334768913500710d968c189ad017a26ac29089a713520d9c270850104020d94321897886cf460c4d680bd1356149c30d899a817b460c4d6918b134616bc1b28979017a266c29289a7202226a205ed183135a462c4d185af06ca25e43b5876707c2467c43980bd1322393c38987110e3a19dc36b8657089226942fd91a10556))) (q (q (ReplayFast.packedGroup 6 0x16b45c085b114f216bc5b1857f137b0f347eb457f8b5a15fc5bd857d15ea14941d18e6c9037139c1e98514903313fc2f38a728aff16b42d88a7920922e02178c2e11d4d0b1e2d785b10b5a15fc2d5881916e62d8c53c8b811036351450f8b87170a354c8438f4b0402018411f8c67042e45f44de803922460524178831b0d160cf41634d7f9c12379c1928d9a9aa716b450f8b7b0b5a16bc5b18d530a4a120457a4d538b5a2e042d88a790afe42d44de8c33040247525c3c5ad170e2e042d88a79047e354c6bf8b7b0b5e2d8c5c284810b9e2bd486e87129aff16b45c085b114f208fc40d85af16c620642d584e11d9245f46bf9123044e094c02a85009aff16b42d78b630b6229e42d584770639354e2d68b810b5e2d8c2d585210a4e2dec57a8d49879a3b226a2c5ad170216c453c82e11a8a35245c3852123022dea6a4c5ad10362e042d88a790b5e2d8c40c85ab0aa235226a2c5ad170235145c385510b6229e440d85af16c620642d58d4985c208fc18e917d0292203c86790269a8b15742d685af16c62f342428d4515ea16b42d7848116c535162d68b810b6229e429f85cf0e3218642b482ab07c208fc8774d43866a08745394d3f822623fa697c11311ed344e04f80731fed344604f842b019109c61388d491a7e09b46a24d0f8bbe179c1bb4d0d9b1235ac0ac8d1c9a0f3bfc24c4c158bfe0ccc60a4cc1a34233020f6c07303d91a0e14f868298630cd4172811b1861340e29d850299bb036c75f4ccb868e0b7409c8ca8982f3e4c1a3817b182e1c92663c25f2349330e74c83450e3a395432b853f1973401c1af4ca3988a126264fd0f702f1323626c8c0e99070b541b287131c9d319e29d82211e39303620c81b50cc92c4e0aa81290aed29a61998c0c8eeb1dd41a387aa86f70ccc1bd465d80a229a2132c41901a605f432e865904ca18cc2018009014909c65898de304e236ea589c27304de36da51ec0dd14792c261978e9c95fb2bf46418b091625319602d905083db07b440a4c6387160f5a609c04307e21fc258cc47702991f5e14b87d68deb010c1f886f4951f0fac3f8470f8532105c1f487e50d963d247bc870e8dd7105c1f186ea948705b40a6451387da3172287c1a91919142e28585130b451426284850e906306a441842a988360aa47a6400d801a0eea473c023011d2196322843a90ab0f8c390400f854e003a428c0d91fd9212e2188348908f03ac40748438aca465241ed01d0a5520e608191329063106472f482580de03a40644823834e0a6c332481782da3ee240ac6d118c9203623a8766901701043f847f9803e318a3f8c0d900f91e3e3c783bc8fcb037c2b284408faf09b415c478fa03a14a2341c0951e79003e3c78003001e2c622b1c5630d051f36268847e8f970be474e805d024d1f2661f8b248f8f14e416191cc8f8b290c19f8a868f872a0c19f8ac88f7f0d041a38a408f730d0452147b38f6626141a389988f670d0419f898e8d07037c34147ab8eea0cfc45147a99eca095a3bac77511211e5e5248a8e8f2b3934541479390aa044c47346f581b21bd48ca412d80be04b23c7c2a720bd1e267ed807a8eff327c1f483f517ad1dee633800d002b00541dd477790ca044c47e47758682221a3b9cfbd12051326264815f01911dc6537833f15651d96610833302511d5e1f583e31a651d4670687cc860b02fc129830504a9009601787548017002c0128755066e00be08f8cd88017027c04d802f021a1f9c64e87850ea2002a017c02f0132026c3ab4025805e00923afce4d1d16392a3aec225210d009604c809b004a1d5e0cc87548ea31efc3f2402f805e1f9a3a3c1d3024d00be67a84d102bd00960128099006200b400e802f024e3ba409540d1804a0264018801d005e3ba2005c0d1001620920afc5d5018a1dfa005c00b018a00c4016801d005e057c73e84870691057e068800b018a00c42dc815f07ae35dc3a3848b0ba61d3e2f090648e8f057c062803100160f5c068809f013632744aa4733813202742ef85e105250c1610e82d082bf002c06883cd013e031404d84cb1019034600580c500622004241848d07ad002e0af800b060a20f2005c7eb02be1f0c005835b06a2057c017824301a201dc3d4833f04a61ccc10e877504be20ca0afc00b01a201dc06288010fd616e40af85d3047e0d5c2ef85e10bee17d48f08557043a1d1c42587c50eee1d74423474786ae326c399825f0ee51cce04c809d1a8600f4066809f013a37ac5f18de88d7f16542cf85148d3f08fc12a400b81a2002c40044e38bce3dc2163c67909c50a466d2815b1b01077e0ac8d628017002c14887eb01360d5c0ef87cb0f2e0d1c6cc41df80161fac3d08077017e00b400e82c70b72174c0ef85e10bee41940f081250ca315dc39942c7801601dc017824304aa094c15582010f1e1a7c421400b85221fac00580c5013e026c2de900918820d5435885f70aae0b1c25587c3102a210c419834119450a461488031003a124424983af0ca21f5a34fc2890f51077e05f8099005a007404d85d3092217847df81df1e1d0a4604c802d003a026c148869f0256066234fc7eb0d3d1a9616b90528d3f02fc0f0868f813e026c26884ab0fcd19461f68e3485231fac05f81db1972007401681250e660a440168eff02963b92148c09d06aa357c1928d6282bf) (ReplayFast.packedGroup 6 0xc5c76c833d0b56300a063c0c7091a1fa2063c0c71c1a1f742fa85d30b721f6a063c55d018e38343ed40c7818e01d403985b91dd52f1619e807300e246f25dec05f213507560ea837e8eaf1d5c69b8e3b1c811d5e78487571a692eee62c8f048213042437044378a8610dc2b34bb39c6638bc2968dec975300d40138c530dfa29ca587c25f17152bfe09b8494952715fc0144a499f5a0a324b9caff17522c3c5de477b81360322008c5dd0bca0dfa006c77b002200324aac49f0856410a49dc5af2099237e20a843b1f32028a421c5391f41114685184508dd70f1c35f44558baa168c131c45504c5114e0e6857e84c7114c01c41eb83d60a7c131456383d6158a362c6c5034606ac6bc46c59b2a35ca0efc1df1a29184e19a8d3c8a1f10b420544a588aa042a147c0df07de210a11cc85517ca2f12007c00f1ada35ac11c83fb051d0efe04986c4851f01d420c83e119fa03641df8d6101d60fdc6b78d650016304c3158645087a157c1478d70877f33f406c83bf0d96189460983f71ac90efe20c83e1087a15946b742399ad610641f08d67047233f406c83bf1ac20a6430943bf81b210641f0843b00d61b2c36486c71e92416c1df846108c63554521802d0202355c04981af0cca0a9c4238d71085a237c6b443bf87c20efa11ccd671ad6106428786b71e92183c365807707c20ff46b28d6f07063db43f28f60801f35b46b5841907c2356406e843b0d963d24312800f053e0a646af8d610472359c13c8d5b094a33f4287c3fd0dd63592252c0411d5108e61538d710532358414f8d5f07c201d421883fb19fa40bc07290531a71003e6b58d6d08320f846ac80dd08761b1c36c86cb1e9206a4035850f0cca35a404a80910022357c69c82391ae20ef46b380750852003c67e80e1205d08e60498d57012a357c0088d6d1ab206a46b5841907c2302c6048239077a359a11cce83094a12dc230861b0a1a08e2287c41501ba143c374492987462cfa493c06f00a246da206c26f081913ee69f8868876313ec1d84903812a0a5c7a6490197662eea47bc5950b3e145a436c2c30bc20eda163c34110ad06e616381b906722552430cdad06c1216616183b690af0d8475e8f2a8ff32a4c2928ab4858f1214163450b8426087c01c412d9d0a04b20fcc1f90a1608fc1754749927614944b242c783720ce419a88f7066a120c19c81b912b221841638d2f1d4906e619c8335066242540dc87491252249c47888590e9b0b5c08990548e93121485a41b98ff242d424283350672370c0bd846110ae21b4481874d0e923a641a090b31fce1c7472a8427037206ec32b90c1053a3e7a436c339216a370c0bd87f91fca252a42bc86d1fca215a3fcc339212a42d424283350902370c5e884bd17960cc422689730ff23fa4616486b920221aa3fcc12906a629244358d6317a236046d2815903021fe468a50b5967a42d485d8331154142ee22690bb095212c485950bb867242544a48335066205ec59e8aa11fca282285ad09506722522500c33f065127fe4ff8a00a12b120c19c893e9fcb3f9484a4da59ac636940ab8d808cf70a5c33d50b386821c923e1c1811b851efe3df87c2a12b0d048b6505f8b2a163482f4937926e258a76ec329064e3f2c76e8f3aa127040c0a9507d8b2a417e2cd85a1047141362d885ad14dd1d5e1f487569fff0ccc82646098836182278ac1af02f93be60198ffe98d7107478a480b87ea202a439c58b18d5215620b8854903716fc40d465d82ea19722a7cef90a9d0e9e0668872858b0b141d35053807a467a357c16b0d5d409e2df917c9f07171c7c1501d866e44b280bc2e9226910861538420a00f15442054fff803e450236fc01f0dbd399e2ea8e669f0716b47c14ff18a763fc23d4c7a904a93a5e02e8e969f9706ac7e54425854e10927fbc5370aa20f2c7ff4be197c2384a635c5910b3e165c6354fe7a28a3af474c4fdf867e3efa7e6c3330592073c1bf4ce78b4e339a61cc33918713f2627091a10a29090612081fe9f7f0b7465b4f89821a42f209bc1cd09a904ce09b81331de13bb62d38eec9efb3f347a54f7982f6370a5dbc53b06620afc7f34bb3976e15045d9429185223452691cdb11b1e056c69146b9863e052a212c4250d713dc60d481a71e713d962748268984317fc6104f3d81d60782787c05f1d0a04aa783cda11afa056c6854f05805205e212cc33d04b13b9620b843c8b03081c373868d0b0213d2749c2071cfb333474c4e6d87fa0eb258bc5230a422c5a71ac2c906fd15be2b78355066639b471a809b0866434c5e64e6d80ea01cc219835922ca459c2ad47e18e4a1f82351c4170d45397e0d281be9c6b39a404d856f9d820d522b6c56f0ada17a26f5c5f9065e0de26f4c0752271378e1ca83d69bc3048c08d8eb08e2f017c38b4dbb8b7236de2fb85d29b6b038c0594d9b8a8242e254dc33f068e2a6a6c4ca8f082e3c1a02bc19d00ae066a6a9c05d00b2067a350c0ff1fbd14c629886a1064d08a660382291a0531ae1ca83da94770d0451d4afd95fa3df4635852517413516046825698d73df45db40cf8092033c635817c970f14e44ad4501980e14025c2d0b32066301c6dc907c96e7400c7498fd896c717f429c82c50af52bd62709094943f0cbc8bd805d1d390486170812105f9096612c83268aff0ce40cd42c7858e)) (q (ReplayFast.packedGroup 6 0x30ee2e0851722ce0f2c2ab4c2da02e41da609c23f2111301e11d821504a50486111812095ef2bdc2938b8c980b1d0c8bd4c038a422b92600c6a120612ffe60a833d17db3ce45f2c4b11d992f8e0ec8e3497933a3c5074a9585ca2a525e2c23915cd2e1619786ec962f075c1504239925608e456e4b01889a305a529c401179508e6529867504712a560e681a11e6e00a45e48fb094a729344268ae91602294c54a4b01847229345748b0115211ad616e8e4d188e463c7f38cb30e261c74213869d0cae46948a88f9f052e1ad2580cc471ff23f9a0ddc1a9084e152c0dd90c08d6b036c35a4a9b84be366a527cc7b04da366a1bdc5ff03a60dea11cc23915cd0ca62ff8cec847308e45748adf149a2b6c19489ff068e0b742d685cd1d4632a4389871102261a7434a919d1dba41e2194cae9068e16b47958f390e261c44258869d0d2a3e4c8d2817b0952110c8c384d913ee404c33f907884732b9c4958a4f146e0ca411c4a55868e294e16e85ad231e393463c87130e221c7462381a90d3a1a5432b8427234a0c1c7cf80db0d05293e56d8ae91e561c4472887130d3a29341a38f931d2a05ec2588c3f09521684622849a888f150422343298b6a0d1c16e85cd1966311c38987110d3a1a541948327060e03dc79d866f1df63c5211cc239149d28de5818b17162921364268a9b146d26860208f24909b0cfc1a08a56907f097c85c483b89ae115241cc25f17d920de290894685830b04064482f9b0234547038e051ac6380401f90a8905703645f148278186076a40aceab1d812026129824f01d2023a3fed14d20b91fa63148e8d03411dee16480c881670394059400f801e1dea22ac00f08a9098e007826288a3003c22847e3801e3a5a285c00f0a151f86007900e8a03003c2804229801e08a23efc00f1a211a8600786a08fbb003c60247db801e3ac23ecc00f21a11f560078de08fa7003c8cc47bd801e31923d8c00f10291ebe00791788f4f003c89e479f801e301a264c00f09911e6e00791088f33003c8d74791801e2e123c3c00f22c1072600781c88987003c2614781801e40723b2c00f20a11d860078ee88ea7003c8944747801e448a3a1c00f219d1d060078db88e7f003c8364739801e2ffa37ec00f0df91cde0078e68859f003c1674735801e39aa064c00f019100e600780388e2b16bc38a45ab840233222b4cbc3095504d619782bf043a04d22a3c2d7204a117475044478c3246ec2b4423994a6148452a41358c26095c739837e824b295c80989a0818f435458040c1801e439203ac5e70ec901ce0c481da80e3118c11c406f801e048c89540658bf615c2015c0f90299009e41c814c803716542e9400f818e00ac00d8071076a006c0328027001e04ac039806f044a094a007c00f00ea0ccc3c882bf0182006c833800f00ea074c3f44071a0d6019424e80650e7201d43ef800f03a60194038802700363b9c086812b093645ac2308e0d1db61e6472687130e361f4c33b8653097a04d4223407580ea1fa4240878680eb1d840388073001e1e4400d802700ca151c09280751dce0db418b87e30f02320c3cd40758ec201942a385ab22ca01cc032807522ce1d022d5c73f0b5e16ac39b47318a4243a22d5c73505aa1cc475145478f22003c165806500ea01cc0388547161230a460d87450e8e1d0c42688090f6220bc77381390b560db45e28d928e8f1e44007832f0a8e0c04039807518361d1458487470ea60db47048bc50f4d1d4e0328ee70e81151e03280270036049a032c7fd00ca151a3a3c225001e0b2c4138521106d151e2a384850fd1151e3cf85470f2201cc037802b092a1d1c1298225206a1ebc03a806f0eae1d4a3d7c2250f5e149c29087d88f6f0cbc2ff81d706f11ebe00782cb0fba149400782cb044a20aa3cfc00f00ca1ebc2ff874703ae3d5426a8c1509620cf43cf47af80ca1f523cfce0d0fc11e46039806f04a91e1e70687528e8f003c038806f03ae05e20e3c5ff06663da20e0c1131d4905860e380b7038104d609a8d8b03520582223c00f00e201bc013801b088e35b43a38d1e888f108c2234547801e01c403781cb0a8d1df60bd8a008ea303dc0be43bb882e0eea223c4b70dba3d2439083bb088e117a39dc4bd18751cbe19f915b1c9516ae290883a8a8f047c0bc4111835206fa007c00f0ea21fa4247873a80cb123c3f4400f8ea2031c3de807500e201bc013801b02aa019409585771e161344240800f0f2220240898d551ace118c6b6400f80e201bc00d8155004e04ac240857709a201cc08885470226003c6ae454780de01c400d8155004e04ac2bb81b700e6151a088c07100de006c0aa80270256343424083e100ea16c472687130e221a3436b90bf0f0e111409c84671b0a33fc6aa842302223aa22a3c77d0f0e0c5c727833d180101962d5806f00e201942a387bd0e5e0a443928357224220fa397c07300e20cf418b90b30e5d01963de81550b5601c403780c709621f6c24c84d5220a3cfc14880650e5f0cfc3db406580e201bc2d587bd0fb60554063849909623ec488284d51e7e0a4476b875107c21e7c1a2872f00ca1eba3edc75109021fa22a3c0c70ff9019676d841700e201bc0328463096a33fc6bd80d508761b24363905b0cca31ac2a38d871f9e348a2d5c0c70ffa06dc3de8c79036e1ef403980710f36) (ReplayFast.packedGroup 6 0x11a62fe84e306ed112e2fe853f0aa2395416780c9067a3ffa1dcc2d906390d968b1874b07fd0c8602d81a085b70b6c2ba42ef8af20ffa16dcf191ed6142216cc2e1029a03e417d408396661494498404d871640fa008c5c1028e002c11f804d204e020c16c82cb180a2d8c127869f00a61d1c1168319063a13a484782ef18260f5406491cb1d6a004437b42d9809a0b6411f902706420b6c1b2851907aa102c5e587f886cb0c8416d8147009a0b6411f90270ff215442058bca86430b6c1b28321028e3a6438e865707720cf465c43b9847e013447b851908ee470a190c04d047e14641ea902708160c821b2c14705b6013411f90270a7e112c803832197962cc217ac08323690bbe2ce847b22cd0b6e0a3804d010646d416cc147009a170411f83cd1fe6304c499908f0e8a165c0a3800b01921f84045825107fe08343d84083847e44644548354809b013404181318b8e126a041c14707720d54358404d809a051c1dc84ef11ea051c1dc808309de013450a8355064101360a383b906aa013202cc2c31085013602c85ad028e020c2478321009a217c3e9894c809b051c041848f00b20c841f08e990e221b5c38986770b5a051c11f855d088a0bbc45f836502261d6c294875905a60b6c16c851d08be1bc48e1804d0c0e04c41c1846885df111474c87130b5a219c43184d90b061c3417782f4864308fc499848f0bf6002c3ee87390962187c29f88f700ca430c8e18767170d01660a3823f1266020c247800b0642016404580c88643254c2d789651f7a160a02ccb23028e0ee4041800b047e24cc39c85c1091e433482284ef0b5e393c38886d7064224dc4218fa11ed609442f386f700b231ba49bc00b047e1f84499c551079614621dcc23f0b82002c1658b6323161a7c029893311520ee48e58f87045922a6165869f2316014c11f85c10016051404388a89267014c11f85c1219a023460283b9045923fe4fc85251441232e5018525145522ae469852511550ee601982e720ed020e8b8823f0b82051c005814507720b2c34f8087010622a606487db23210ee61dc88378b8e1252358c23f0b82002c18c86b111ee10c406487e1010e1a7a277c23f0b8213ba1dcc147011a1a7c16683550b82002c35883cb0191051e2e383b9106e2bf42408147106e14845ca48378b8e0ee40a38525106e12142908481146e22a42d685250b8e1f4c4ff8ba9127120de4658837028d232e0a385210a4a2bec5d481470a42289411f83b9079a1d1475381470a42232c2d68b9c919714843e988ca8773171c1dc8e7e90d312fc06444ef85c244721dcc23f0b820ee40a385210a4a171c00584ef126621a44a8893711fe4334602495180162ea463c89fe9267254463c8aec90d324cc27781470a420ee443481470a4214942e3800b18f2071c51b82bf1d26267a499c4ef0772051c29285c7091e24e41dc81470a4214940058c79038e0b240648ca915e113be1dc81470a421494277895115da123c29088c31752286487d87d38226160e2e6851d1d461c4c27885831e8513be0a385210fa613bc5ba893690d322fc43444ef89de051c5d48521142113be2778146917f111408985af1c9e1c4c33b88be89df393c389868d0e2216bc22284ee917f24cc28e47d38772123c0a38525180513be7ca84ef22950ee60a38521172a051c290852515f622fc0a385210772257c5d481470a4228940a385211d321c4c33b8b651196111408987d3126713c422f48bf8772051c41b81470a422ea487d8a350382238a453c5af03811f4e5b290e717310ee60a3852112be051c29087d3114e3a6438886d7047e17041aa83190d620c5c47b83b9026214fc7b98ab11ca91f4e2e0823f028a002c866808d04a61d0c3e948a7828e14845ce4147917e2ccc2e38933114e258c45388bf16662ea4514814711a21d345d74147839a051a453c8bf1666171c453893389022bf2453c5c7166622fc2938485152e28dc49988a70b5a2ea40e089fa952f22fc2408b32917f22fc5778962917f22fc5778960942f076416482a0917f17042938b3300162a5c6328aeb16d208fc866848f0b5a301445f81c1142d319654b852715de3194499800b0b8208fc8668c050b5e344647d81c110c5343651581c111a531962938aef1666123c4994a978a4e171c6328a370a4e158454b4ced8b3a145a190c5c1088616742d0916706420ee4098846898cb2ccc2478b7586aa31920a2c2e902891aa67ca86a91f3d2bbe5778b331686002c5d28ced066617fc0e9837f0592032476684bf16e933b62b08ac295df2bbc5a14c798666074c2ff8ced06fd2bbe59985c700162bbc0aa8c79038e126c676c2c919da032263ccaa30ac22d1a577c5271666002c63c81c70592032457788a719db0f2c76687371fad2bbe59981c700160b240648ba90a4e1f4c5778ca9897e3b3263cc527166631e454b848f113531e663c856111a531e62938b330b8e123c51b856186821582252c17f09492ea62e08f97066e0b840058c53175229cc11f86fd063a409c0a647d3847e170419981cb011a1a7c12982bf0fa616742cb858b09d21bdc7c8811d03411f4e11f8c3a828f08fc2e0800b028e1f4c08e808302f1319611f83170b82443435883cd0299158674c871d0cae39542b0835e988f1f6c22a4ac5958a30f45644c0585c22c2460280f90639))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217c22586b50f16055400885c70b061d7c24a45838eb200443df85828f17004453d890f0ebf16a46228337023e166c54a46b5889611a6008918c889704942e3849b10be112c00884690d6a1d665648bab139a1d2612f875e8d6b0044092893b08960d4c2e687110d2a1c4c34e885f08d21efc3ac8e550e4a111429f84b10d6a218c50746b5a0f2303c11784d70a2e43f42c984a7164d160e35a891e88d31f4c541444b824a171c24d885f08d20cf48cd88fb10fa1d22224c54b0f1504962258125037200442e384490b0608e42928527175d112600885c7178a04940dc844b10be16a400885270f1a2a0410e82f920fa2954563835908911e3609281b90b06112a3c5ce4d0e3a195c8c784271fc6438c0d48cdc8b0716a410e87c720fa0be2225c44b0b06232c455878b00221d34541478b8022149452b874d8b621d322c1c5ad0896049400885c710be160c5e2852710cd160e2c182c30a7215745b1878b13e2463c29f85730bf623fa3c5ce990e3a195c38886951ca21c4c346826b08c22a8c7cd90bf0f15160e00885ad13c20704446444b8896232c5a380110a4a2c4452b84d90b62160c22d8c0e88970554092826b08c200442e3885f08961e8c74c87130e221c743468e510d2a195c3d28bc50a4e1e3456347a590be04943d18e990e3a195c38886951ca21c4c346815504d611842ae87a50f1b3e6c3c5d18f084e3f8c87181a901b60a7415c86851e4622a43c6878b1d7d22a6747914718491e96092885f08962a8a3d1c01114bd112e0dc82bf16c60ca457b412580220494225885f1606149c5d789cd17562a0c12f918d1151112e225812508c2217c00888fd231a00443df81bb14aa2a8a0ddca41111a1e943d18a7f21663f9c0dd8e5491fb00442e382390a4e25cc54089cb1c9a3a2c663444b8022171c11c85250a4e112c5418bab139a2ebc12f835908d222a63af8ac8889700440928359089622a400885c7047214942428a55157d22a600885c7047214942428a7a889700442e382390a4e14945c287b71719049622588cb168e004429281248897112c00885c711522f1419e8e550a7e3a64389869d20361d6a454c01106a521f600882cb2336243c3218e9904021c4483d824e90bf00442e385250471112e00885c708962f123fcc0110ce7171c11c444b8ff2118400885251d32112c3888e510ce621f450789e10f1a1e2c4f8918f1fc606ec7cd46738022118442f85ad05aa3a8c74c87110d2a1c4c34680110f7e395439281130ce5112e00885250a4e16b4225886794522a043a688d08897004474c87130d3a112c50789e110c7331c4be444b8022217c16a82cb0b5a002c7518e6f089615d242fce990e261a34421c88d1033044c30247f98022171c5e284610eb314940aa80111d321c4c388868d0d3a1a543ad84690f7e395439287d30eb219ce321907905aa18147598cb30ce606cc73891468fa729044f0808313111d6e29385250022171c4b98a81198e272a3acca5513e11d3616a8cde8e5715441ea85188def05cc1bc46f186723bb22b0c029034113a64368ff0862707240d0414782f64702008c14700220c4c00584e905c2089460e912f103246042f386f10f2203ec84886f689d30c4c0a384e914621cac2b089f28e570c4c2748a2311fa002c0e382c9019232a450343138e560c4c2748f8303811cae0a384e90e561d3424788b48e9b13a459a472b8a4e2b820a3c4e9028d1c562f38790828f051c5a546b18bfe3972303c263094d13a60a380110016170411f90491d922f3485843138022051c189860709d21ac424086f08def0b841128b5d12791bc62938011161627f48b7856115311ac6008814709d20c4c51782e1044a2d744b34699857e071a274c4e90a4e181c00881470626120457044e9802213a40a3831317721d3446a4607828e00441898b3489d31224242814700220c4c5ca852715f1085e113821700710c4e2e1823f1d920f542ab9048859b3c742ef908d09aa3e347e44147802214dc0a383131f420b34032800b0f2213a4240848f061a0aac28ecf83006a17ec61784330a3a135477c81b70a533eac54f451d83b61352274c2cd1fee032223dc37109a90c4e0088537028e17ec8d685c7022e3df4611855b085a10cc253893c861b17ec17ac2cb076d051e00881470a6e002c3c88035127e3be4592420d868227ba0f6c43107fd07662eb8f31076d051e0a380110b8e045c4ae41478b8e0bd424a40839d321c7432b87130d3a0d0473e91591f3d00460a381d90bf600440418b4f1fce3adc85940838022020c55241d980222cd20eac5251711020e0a380110016020c28e833d059619d40ea91c51822076406485750a7e2b5c2168431178612ac0f682e100221f2c7db8f8312d217bc395871516bd07b619e81ed09023e0c6888e551462236445f8b6a83db11ec4b285ad1a21075616584e2833f007c0584083828e0044274808316123e1c5e3855b086610b42558b248107171c0a3801109d2020c24c800b16c60b2c2718c110ab644942188433085a39dc7db84c31d5612741b286e1033e427402783fe810713a40a3800b010614740ea84310596023434c8f6b04aa0ffc12b830d062608340f6451d828e11a616584688107051c8cd808289d3406c0a3447b8a4a24d2167c05701623b020eac5fd00160b3c06484e303a9) (ReplayFast.packedGroup 6 0x117c2228b1e90fb0cbc2d4821d057e310c83e828c90db24544b588ef1e82249242ec8f5024a24fc0088909091e3c84089885c90c7089c57a48598152251a41ac5af0b6229b2417c54117491f162c9859d20dd15ce4a38521128106ae79d8309035603dc808866e80e338147008d811bfe352c0388e0683ab38147018e071b3209946a540a983aa15cc19c853905861f140548ef68f8b075402c8b3503aa0b0c2ba800b10bd1ee61278611051915ce0ea8059127d1476524825088d31ee43e241d583aa15cc234851d106a20bc4e98bb50e922b3a41acecd0596447a2b9c4690a3a15cc0ea8011028d15ce76682cb096245d41bd451d83aa2cd2234c12503aa24fc2fd8469076e14dc032848f224a0aac00587910596120428e4469929611a4008891b19862422234c4690ae520be0088a868eb3449486145ef8eb22a0a117c2cb0f510766083812f05f507560ea81250022002c11785a70a6e3fdc7a5908707520804205882f00ca3e84125824503b2309c19b85ef14ce190c50a482f845e04947a583a903aa14dc0058b251df21e421b2c5370b4e29a2117c1d5024a0044117848f090224ec33a83650b9a1eae388869514ce1c943d588bd1fbe2c8a3d5ca4b15663efc451472594ce0cfc5564365802204940ea822f06ca19d4240893b0bf6002c2e687130d3a1dd439284b110da1f723bac7b306821fcc51c4365824a07541178481091e00443c58365002224ec2e687130d1a0d4c6868ed50eea37940a88d812042097c465478da26e26623bac0110ee21eac45f8a1486cb00440ea822f0f16002c1b285ef8bf614fc2a8861f09621f721b2c01106a6049424784811276173438e86570bf6002c2ba82ab0bde1c941af84b1153e3b4c3fc87dd029609241e58365105d17be0088353090224ec24787750bde0d0454f45ef8aea0aac2fd848f001617bc25f87e08bdf002c26a8ed30fba06dc1e58fab06ca3e9408989e8860f154439c422f967a08bc00881d510fa04942e385ad164a297474c87130e221a7472886950f1a218c2f7853f060e328a3c6c0110b7e0f3441a853f0c3e122425888aa8893219c111821510b108be008887d06a62cf459285ad1d321c4c38e869d0cae218c72a87250a7e12c43fc822f0aea0aac122835f1b7a27bc3c6844890c72cf443187b29197283c1038f9491571134769903c90fb075400883331ca51fe628c8fe90ff121b62a883cb0d7e3ff45ae478b85961e2a183c5b105a623dc1178e87060e1fcc3d94867866e2d7418081230ea520d62df83cd211e20d2431c3410fe628fa42cc33700de1d4c17d4835866e002c40d86bf00de0bea3fcc4a70b2633b20eac1d50022242448d8cc312951fce6638aa683ab11a42b99087040207522b9c011121216c405e8941128a406447a4449930a081c52041d58022242432188f4826b16fc6a44125824a2b8409281350a4e2d2a09ac1d5026a11220eac92b026b04d400581d510c614dc112878122a6167c11541f18b5e16c453541d5824a250a0a3cb4914c226a43a48aa4826b049400885c7026a051c0ea8bc5044224d40f882ab057e049446585b1160e2c1454c8573161507c619c853b03e107560a381d50893171c08b87f883ab051c09a81d50bf621643fc41d59262051e09a826b024a004429285270fe6051c5d08a85176220d42d3853b2366165c5ca89670d622b342248bb8828f04d409285c7028e075408b88638a4a049459f41d58bf62164431414783aa051a0f8c295015607c20eac5c7022e04940ea4147826a0494008886310da0b0c1108ff10c22093a09ac135024a27f409a887d115604944658867024a232c2d881d306662c140a3899c9197004452848ab826a24aa433cb05133a1d2454c4135826a049450641358a4e21f40928867115616c409a89d117621d2456681d30666051a09ac8ab0b8e04d408b8525024a271c5cf8749158522ae092801114c1219e293812512ce0494455852510ce1c144b048ab8022244243ecadd024a21f40ea8527024a2e54454c5c7022d21f60928a23024a218c293801112222e5438288678b62190c2e687130e3a23b4490869d0cae1cba431c52512c1217e2a880c89053283c4c0874913e91f4e5d38a8113961d2456347a5a1ae13523c6ccaf20f11e2e1ac837a828f3a942e6810d0e26066c34e81468ebb089488b475b83422eec0cd46b5a26234741f68e12826b0b2c2d885cd0e221a541bd833d20f208bc321903704020434128802908f104960928c67026915ce1a290e31dbe30f2225cb99158229f43a489c2826b04d42b9801108962b8c5748a4d0a820d1c72a4573826a149c008844ba1f217343898a6516b226ac5a8869d198d04d60928c6702690bd634586951d0d04d6092875d024a04d42fd85c7022e421c1008011121a190c47c41358b8e049408b8135067600441a98f4b0a6e15c42a891a719cd04d62fe82f5024b049400885c708962f144b985250a4e2ebc5b38a81105a20a42b9826b026a2b1c224c345231e1124392413595020cc415f8b8d0bfe04d45148c83065223422b9c0110896049449d80110b8e2f142938525175e1734389869d0eb5112e42f8b47024a112c42f8b630f4614e4135855d002224ec16185cd0e223944551918f1f3614fc2b985fb1716207c40e84488b071114646444b90be2b7c0928131024a)) (q (ReplayFast.packedGroup 6 0x8fc2e08c050fb60f4c28f420985c2170411f831d0b5213bc197917b143e0b6436f8b31028b1754650844d0fb104c617085c1047e0c742d48149218e1d0a090c1210b8e2f140a28131041219a441b4209841224ec00c82750a6a24ec22d83a318fe080488b8a5508cd082649d80190412172438986e70ca619a61ac87b68ca700645c8893f173616ae2d59116841324ec2f78653239e2a2a098c131028b051424282088a6b244c53f9117040231fa13acf2b0e261be47d385410f7e20fc3d94209828a04842e38bc50032082413a8f2b17fe1c4c37386f90a6a244c474890f149e332229ac0191e561c4c34e8bff19ae2c044ab4275803209d45458a83131e097c53c8a530a6909d600c85b10b921c4c373869d04ea402c4b6832d86b2305213ac9cd1756097c16e8b7b1ef20cb2104c461003219a479587130e3a1b9c32b82750376402c104898a83771efc0dd4275803219a479587130d3a116c13a86771b8605ec7c9467794aa2ae222dc0191e561c4472885ad14aa116a334c0190bde194c54583a31e2d194e00c85b10b921c4c38e82750cae275c33b8ad284eb1b9c80541458242171c5e285a90032051449f8337188a047c88b859b05ca33643a183d304ea072c0d083ad00521d5a13ac5c704e912962ea833720ca16a42d184e70faa0bfc3fe84a50e85160e7cb893e828b04848da41338446017c18041318262048609985c1047e433426f8583011a3e5c0908145180e00e461d859d013e47443f3458385c2170411f8319063a461416c44df85c2170411f8319219a26f42ab80c5180a0d52099c4df02661fac47f8449089e45c4046811f021d113e1e384e7006a16fc2448feb089e41bc219903c8267137c19b85a90032171c099808d0822123c13ac601215504ce1f080190b0619a409987b313163e9c4c74133803224ec2e4871d0cae04cc5458209948a058e1588f9e826724ec2e487130df204cc5258a9b148104ce49d85c90e3a195c38d86530e3218643898671056209dc2b5909718f6106c2a288910f6a2a0c5378275204a3d5c1af8e890412080c22e83a1034e214409981628cd324ec00c86690f66172438886950dae3e9c4d88ccb10e91b5e4cc88791fbe26ca334c93b003219a42e4871d0cae19dc44e8aaf19962b4a33bc2b1067e0d7a334c93b0032172438987111ca21d2422d8cd7156613648c4465986823e9a2c1c4df090216fc1e6908f04ce0d4c00c85c70c02196459e8a710b060d1c6f64659866e16a42ea90aa8c070e3c1ff4583936a097c5b744df8032117c49f8cbd21d5137626b859f219213d2233c9230032409222fc0191212251448d90ff1295116e3df8ac48357243455085b1067e0b742e587130e221a7434a8e4b140206ac89f41ff847a3b540ff420f84420afc12b412583a611e407d8ec0821317642d19111021102f68d0903c80330494107848f0022049410780bd003212044ef888b114e296205ec011003229840058011024a006405e84e1044a23b409a90a51e3a0e7c2f382ff021a24ec2e687130cee117c2228a58841f004400c8a5c817b160c29080190f4502a6467889b2132234a00cc0a9017a160c29084670031043e19981cb193d00662d88a21103a207c5c586431e421734025845b021e1c4c607869d09be137400c86030cb219a41078b0f23821c0c0d6817c8c3f28843a688c888cf049424780a90b06148405e88b30b0602f4290874d141502a605480bd0b06148459940a98b0602f429084671682148400580a911fe2a8c1148b4688cf02a405e8572845315048c740bd88ce049411480bd1412319c49f88630b62173479086430e260434100869d1e3a179c370817b166e47044d24467824a08a463384e10016089447690a51e3a3a042f382ff021a223c09ac8ed044a3c742f382ff0bb2218c27085a7026a08f46004229966a02f6092848f08ce08a442e871518ce16c42c1874d017a22dc45e85cd0a821c4c8c7861f0d3a2f943f94467824a08a442e87150902218c63385b10016283c2e687130e221a7436b8a0712f221ec5028139088a119c2588ed30f2204ac2f386e102f60b748df4715824a123c38a4881941e27cc84c8a308e2b08a450685018e9a22d2114c715024a089400588ed066e0bfc08d822b0a021d041cf810d04523abc440823d026a223e2d885cd0e2619dc1cf85b10b06117c05e8445153a2c7486d8b229103049424085b10b9a1c4c33b845f088a2c6a38ac00b024a23b4757891b14aa252a114c21b18621d04114458391fa0494247858285fb089447682fd05f2046438a485989ce455a2c1c8fd0b06228c054812510b200442e38e7f165a16fc1e68845897a22aa2c1c8a30152004448f8845111e236c46888c30b062202422c91f0152228c422801113c62a0445f8a6c908b247c05488f6905b21145f8882c923f002c0548859114623fc490891f11712486054801114c9247e0548e4d0e221a5458f8fdf155123fe19b81d3038e112415f82c9006a008c29e80b118423ab40ce48a38152228c59c48fd81522ce247cc17f1b85228e05488a3002243e405488b90152004447b81c113c523de3a68a1091472164005812511da08ac112833705fe046c280839f021a228c24081249147004405490f90b9a1c4c33b88a291db167c17182e50e824292465c0fb02550a0e1418c4c9147) (ReplayFast.packedGroup 6 0xcd422688f9108a052c1a981f9237907062d881c106c72b3c2348fa6841b00642d885c90e261a34106433593da42fc44b420d841a27ba0e0c89f038227d20a3c14700320d4c19f8e08828f00640f880a90172051a106d0bf1131051e29b903304ce379c1a9878d068e382205cc22118ce06e436b40a9815202e401281468413082455640b9815216c40f884610032172438987110e3a1a347288657041a1c5419a8f9b231e15242a58fe321c63dc406d84b70c761fb43f780b8866b28ac85f88d2841b00642d885c90e261a34373900b0ce60d4c70487b3090240141068a26815302a40128335167d02a619a8e4d0e261a340548e6f1d1e23ea054c3351c9a1c4472887130d1a00641b1845701522d0a22bc5c7197632f479b849c86c70cd422b81f081530d8c85f80a888af120430f433588ae07c400c871b004a1c6c2d88335169e08a45a5471b8d46393438c81b908b60bfa351ce4d0e2216c43514715913642fc4f8445788ae00945524335866a172222bc01908ad1b5e16185390f711a8e16a845888af16c44f4889302263d8a19ac719066a116a0f8c1f108ae298a0f8c457163a115c3518025154e22dc00c81f10b921c4434a8fde8d47115c531801908ae173c3898a0f0d1a42fc45b422b9aea14ec27f859f045519de80a88f288af19dc012845714c119de22b8a5908ae222c22b88a713bd19a663382211e8a086c308c243213d115e22b88ad08ae18440128b1a8c23115c72687130d1a42fc502445788ae009430888b488af19a422b8611117208a445e44578b8e19a472687130d3a006424c80590c2219dc26c86a31166421c10086e508ad1a8e280887e8cef1114607887a8cd319a451c422b84561e02334caa5004a19a400c81511b1a04e4449461180321842334c8950e9a27aa308c13902a236321efc72f13910a5614682950c220f7a329cf970ebd01d62ed807488bf037422f464b81aa1a8a2f7c0351df117b618790928b0b09ac6a8423180d608c229ac06718d1147e17087ca89bf0fac6c444a581b6208a233c1a9147909960d7826480eb178403a445f8352070a22dc2c30a72192c29f857488af3d04437444f84023c742f387e9089e3f7412b444f836e06840cd8e8d229a34844d08d8c86c728ac4f08a29045227c217fca1113d2277c1148a148527017c391423986ce053c1728c1a826b09a41494025804a087419a85a9026a21f43098e81057e177c83e8d47015e0dfa0ddc0bd0d7d04d60128135188616840908d4318860b8c11c859f0b42059422483c70d7e3f3c0dd839c847309a43e34203878e115a0ffc6d10af106ee5e6853f0b3e16542d0801907ee1d148378d130866129c5988a9f0682395a0d5cf2b088e1c6209ac02518ce350c00c8353075a171c11c8e111c120e8c3df4025804a089478e85e7026a1d748bf8301210e24fc0b982cc826b00941128f1d0bce176484384e1214a16a409a8c291d5e1fac8bf911100be16841718de90eca3f243918ecd22d104d601282251e3a179c84384e1214a45fc180805f026a41c41c58f75179a023c1688256826b009411290871e3a179c8978019026a24ec2e587ab02ca06ac04d809d0132027c05f87e709560b4425882710f663ce20d5c4e1214a0ea41128f1d0bce23b417f81ff00dd059622f8946826b08948438135211603142ab4121a0561f9a012c019024200942e082e1047e0c6418e833d03562c241658f870d3e05940738e730e56203c4de853f1cae200a0d5c4ef004b04848c681bb024200943af83530032252c48d82031211009609081bb0032171c1b181ab066e009424a8c4505ca445c3a18223023e0cdc04683c70dc21afc62c8551039205e21b1c1bb0912171c11c83ad089e2972101c3451c1106ee090918d0242080c0dd893b0bf600642e487130e3a1a7432b87ab0eea395c29f845b1e7215d425882ab09aa06dc1b18a3888b7330c10441bb88c212042e3823900320eb42278a670b5a06ec63e8a62889f00642d885c90e261a742278a550411113e1a980190bde1c947d742098fe62642101c0190b8e06ac24c85c7093a00641e685bf164a2cf422688ab094a12c435f853f0bd9048610482031f2e04844a342098406082433481211671082610181210032082441a844b0b921c4c373869d00321f4c4368337023e445c0e68201033633240bd8a8914022b42104c2030242121422542038b8e080c2e082e1047e0c74104832f22f60b6436f84df0f96127466288fe841313bc101c121003243e410485c90e261a7410187eb04ea23fc22d4203803243e42e487130df220b438e86570e2239443e9844f15121eb4523898d14da2a3478b8c8108b217c41018f9f1fce0e941d082df096606a415782ad1de1113e00c85c90e221a54227846714aa2b42233c5c90e220b7422cc4d9204a11642c2444f91c62b547ef8b6c8413048487c80190b8e082422785c90e261a74196845a889f1fac4a38449089e1272104c12121f200642e587130d3a16fc2e3844b10da1f4c104844d108a0f345e28c7d1512305c5df445b92d624544778cc712e109d64e18b9914fa331c5ce420997062aec53b87491371048600c81210b820b8411f8319067a08247cb894b1f4e2512104c12105c2170411f8319063a0cf42d48019041213bc197917b143e0b6436f8e571f4e14fc0a28813143e))) (q (q (ReplayFast.packedGroup 6 0x5cc7c3822f9ce60c020b8c17100360cbc0b991cb182105ce0b8801b093635dc77f822e82e3006c197817302e20b362fe832f04960b341bb8e9d06b105ce00d845b02e63e1a22dc5fd065e0bec2ca8e9b23921116197844506f105c618081711821113e2fc8cef2142165419f8c8505f10f7e1978cef02ea165417d401b928a006c2e383df0935112e391830087bf006c225832f07be171c197824b089d112e00d832f08963a0453982e3004a115e1218252889f0ca424a444b844a087400d85c7092a006420890ea87730cbc17085c10771111617d85ed02f10cd67bd833487bf05d418043439c8638fc2968df0845308a41a183f507de345a1a1cd2107e2384219fc5ff17c50b7635a82dc815b3aec71a80ac85ff2f8417f8f1b1a390b766908e1f07d6385211cc59f0739006e00d849b1aee0b7419f8eff0472154c7bd8d8f10b6241c09c892c85bb0cfc77f8239065e35dc5fe8cef0b2a0be417d8223024e00d481a83db05ba0d0c4a7813912210d0e6c68d8307ca361216ec2dd0a46233216ec8c1088a233448885b709b20e8c16e84f2867f35dc4b343359f822c5200dc9490bf2402400d42ff9e120f8c68b401b8bf20cbc1ac86f700360bea166c17119490a5602f9035052700d4093427798ae0e72114ce1f1a3a0fcc707420985260c020dccf77162102e62ea8eec8153317c3ed87a6809702a40258a628153012c48481b90172012c05480190b8e28e4104822914ca261c1588c7b14cd08266338a60837306e40258a5e837302a405c84850172012c0548a590b5e473c2478a4c82cb08047e840b994ba012e02581b9017216c40548019154e172c389869d04ee2512025c0b9141e00640b284ed154e16c42e587130d1a400c38e86570d3a1cbc0254165817225140dc82090b62059400c85cb0e261a740548277839a047c19b877d0335082605c820902ca283c00c86e50b62172c38e86570e261a741ef85b10032172c389869d0e221a548748e4b0cfe44fa025c5b10b961c7432b87130d3a1b9416a8ea100960cfc725867b06bd082610480b9128908260b285b10032172c38980a9037202e4346820908a616c400c85cb0e261a743be4209821a047c5e441b981722cda0b2caa7017306e405c8485015102e60b280b903f300944a1416581720cdc0dc80a9039a047c0cd8c590342059478241f1866e24fa0dcc93f037207c405c41b9817207e40548277127e00640dc820884ef24fc0b2c0a923a602e605c88f50172059400c86e5040202e414a9087128502e60548295059a02e417f85c70453123c08b40b9859a02a414a81f90032055424788a906860cd411489af0b62172c388869505aa0c2c38e86570e321864389867104ee3d5c84b82b10ad603742a285430172185a1a1c5b10b961c4c37282010e3a195c34e853b06723fd2166c2cd03f22ce41148b3c8613036403d42cd94120a5400c86e50402421c59a4295852a23d400c86a312810a561668a0b059a0a54054848f0b62473c4fb42cd852a16c400c85cb0e261a34747810d0d4602a42d881f90032172c389869d059a1df422942cd83f21d244d3429596660064106c6a3141104ee1a1813b061108263a489be83f3246c054820d0eba2a8405480190b62172438981f9052a1a7410442958d3a114c0bd8f93155907e62d885cb021a07e2106c01901522a8424785b10b921c4c3738aa31cb22a420fcc7130d1a3a3c4f441f18eba02a20dcc5b10b921c4c37385aa828f40a400940b986863b82054c0a914c602a448480a90172009453040b98152006405c814703e206e44f2865913c506e60dc8871010622420f8c9dd110e06e60898ce2828f171c0f881470902045c0f880a90032173c38986e7028e120434686731cb2083205cc0a903e200640dc80b903f2088429d8c670cd20a541558a6518f62a1a0fcc147003207c405480b90b9e1c4c34681f9041b210c4f041f98032173c38986e714ca12047628672828f02a452e40b980b202e40dc8a7b0b9e116c38c40a9828e00940548b48828f00642d880a90b921c4c3468147141e3a3c0f8869d1162112c59541c18706137a0a3caa7015302a40128147128502a60a380a90b6207c400c85c70b921c6438e86190cae07040fc844f041a13842df81291ade13ec3c990971eae0ac429f81b71bee422c28b849d048a0b32106c0190b621724389868d041a08a44b4444f828e0064054844f210e080437288f4889f051c00c8363825208ae3bb8d6e83f3051c05481f10442319c0dc86d702c9070600c85b10b921c4c346814711e23ecc7474147815216c40f880190b921c4c34e81c103f20094115814704520d8c5c0844b8efa370a1b1cf411389051e0548147003207040fc822b066b29543a489d88457089419b85b10b921c7432b87130d3a14ec7fa41f9838200642d881470b921c7432b87130d3a1a3405481f103f208ac1b18229167a120419a8f4113050d8e00c85b10b921c7432b87130d1a07c4225848110520cd68018e8f04020434227908c845700642d885c90e223944389868d041a08a444090bf11b1083651790bf11a907e600c85b1028e17243888e510152319c2808881145d070600c85b1028e1724389869d0152070401281f906c6265c6638ad483f3089411541c1828e02a40f88019041a16c42e487130d1a169c0e085bf197a) (ReplayFast.packedGroup 6 0x4c2097c93f025e09762fb8cf3128504be09782fb05ca0c0410a8223007224fc24d814b05f616542d08577115e12f45e5839308fd04be097893f0bee33cc241836700de0d4c2348291116908a63cb81bb9202382a097c405093624fc03781bb025e370a0ddc35303720a4445741b992160d1c39241318096252207fc4d5205209da060c7a10ca102b624b849d0b763a6a037c06f015a123c00d40ad815a160c03740ad80de006c046893f023e1224087406f865e006c056833f00de19d416586ed091a0cf42ba853f0182076428f802d0e6e3a7407f84a912b2004472b894a81830cbc729806f865e02b42d4806f1852184c17d859b0bfe42aa037c32f015a0cfc2ff801b0b5204c410a821d05ee03040dc811b038e074c662806f09020914125814d01920c741e184d50b1e0ffc25f86b116fe3aac8d541b9815a006c0608481066a250a060c0ad065a04c411180ad024e03fc07d832f018217fc26881b882630cbc5398359065e29cc0568e810b420cb42ff8379178e1344060c4a9127902b60608b09231a0304056832f05f616546778498815b0304584835900360cbc0568215043a089411180c116120bec3f5875305ca06ec2ca8cef078a167c2d082010452099c0a58407073e04c42a9856b0aa643b438986e70d3a13e41e7827484530f1405e8fea837716540dd8cef052506ee2ca859f0b4233bc1e28201017a3fac4a49075045103060608eff093233dc05680c1003609741978c1105960acc0ee8215037601ba159c08b0d3e1d6212ec0c11dfe12640608eff04ba004459d425d803602b410a8223018224fc08d825d0632170c17b82250b520acc1a1831d048e0d2427586d1078a0ffa1a4c5a9104211421a1c5a908ea449c7f78bd316490ace2a982b30496104218cc3cd182608fc28c84e703e6155a12ec0ad0182170c17b8319178e0c6c23a87c88183463412e80ad0fd608540608223164a098c1778bc70a9d097612e801b090e2cea12ec93f164a02b41a180c10b8e088c10e87eb042a1a8403782f7044a08042d48019069232742538bc7096211cc150825d08a90d2600c90ed0e261a742ea8e7b08e630fc5e382a1067a09d41a483c9105e2cda1e4ce57168d0d2637380191efd0d0e3f580ad127e1bf408d801b042a088c6bb83c7059a1262178c08b04a90bbe5e084a8859b1a842df80bd1035097619e822521da1c4c37384dd04b90a4e00c894884532ccc6408b36818308a43f580ad01821bf4164849919de164c592854b01922f1c20484ac84531fac05680c10dfa0b240ddcb2508b6130a060c229037603041498d77089e0d22149c499045306ec3f582c900360f2406441bb815a030400d822504960bba0dcc35906f103060568223052502b6197917b1ca63a042ca8cef0932006c740859522f61fac2d4832f0602166c2cf82e3015a249c17283c501822cd2098c019167503062ca85a1037502b605682cb04ad02b68bd801b1d021fac172893f10ce14b42ca8cef0b420f1c35f80bd0931006e09880c1015a006c197833f090a05c6642808f00a20c02098c59b0bae02b41978e8105f6092c7399182818302b400d8461065e0d6c2d48229059a0c0c8bd8b09143e0b842e1824b048e39cc0b882f1063a3a340478149225e350c10a80bf0186032c06087b104ce04c42ac83951cf62bf42b081b9068637c46ed8e431bf616142b141b988420f8c0dc8b051be6377c0c18dfc8843376471c84211c7915867238ddd1c8a108472042cd927e02b419782cd0396047c8e98560859b1fac2248023015a0cbc117808f0592153a114cf87015a0cbc739822f059a0c02056c01b015a166411480ad1f2e3bfc24e4229815a08a400d8599998a0cbc19f80c909823b3212ecb8f1e722e42114c229015a09740e5854f86b20a82203c0230b3e16542d0915708fe3d9c3704229845202b4622825d803612742dd8cee8453097411441df83be36021e7ca7b171626fc6758b9084bb0bdc2ca80ad065e088c677849d03960a0c0d04229815a2d742ca911719de1272056c32f0452166c17c821d065e08a42cd82f9044a02b20c2c4070f9902b6197893f0bfe08a42cd82f905f6061412e8229003624fc24180ad0baa3a0c2cb858f1f9e104428a8afc84530f3c8b783cf0036170c170893f065e2c240ec8dc30b521c5c114892e879f1fac2cc801b127e0cbc17d833f0a9e0b943a183590b2a16842ff832f0f6e0de40648445079e1f322ccc54f06b224fc112805d0036120c3db8127006a0ecc1148bc48a9f0d6419783011d0224fc19f87eb0b2a16842ff801b06f2101c3e680c907aa14b2056c32f0b360bec17c805d0bae087405682cb0a9e2e1212ec0130b32153c122825c8ad72404711431986320914150454b86b237aa296ce8104a60b8c1214173875a05ca227c3591cee37aa222c40720b2052a207d061006a103a1efc3df0a5a0f9c1f88e2a87bf389c69283eb1c49006e197844500360f7c227422fa39608ba00dc445003612540e3824b222e126a222c54b1dfe006c196801b0a9617e422284968a97006c24a85ff093611160e5811f0889151631782fe8a5b349c1f18d2a88b7102406443b988b6342a19ac23f07710616306818483730cd40dc45018b260e72279ceff0935116e6e6837787d637420b9c2ff178905c619785f906fd006e197801b02e2)) (q (ReplayFast.packedGroup 6 0xbc2d480710096194c18082f90b42166c2ca82e31e6e309c74d80ad093605143ac845702e202f40c281bb8312312a0c2cfb112b61da41fd84a3047105c6040802f00e201bc2d4804b06020be42cd8c270b2a3a6c056865309360514171811b0246112414a809c828b16a42cd8f370b42046c0a28fb1023e12fc81580c90fc2022c12b41458b2a3a6c0e88145100211220a2c03110be1baa08fcfb121ae3aac4ad40ad810200bc03882f90b2a3a6c037804b0b4207245974071815a00bc03783530096154c038848d045101c6040802f00e2112400e8c97018a02fc037804b06a602b41ec8171023e2ff41d9846907be1f3a08fc79706a606ea038c06f009600bc038848d0f2e0d4c05681ba80e300bc2d4818517fa17dc03891a9023e184c29e411f810202b4017818500e216a42fb91a917fa008c01b811f028a087429e4133826631542534071830a00bc248802f030a2ff4038861305f6166c8794071805e06142fb848317fa01bc1a980ad030201c46218469097643ca0a7cd291a0234146958cfb01ee0992038c02f030a17dc040859b1fc2167c2d08483006a053c5fe806f015a0eb407f83430a7a064c0c484d104d60eb4037835300e204cc0eacbe71b02366407b81d4830b02b42a9806f00960d4c114418182e208bc3d24173850600a43d4414584862022056c06f010202b4224800b06a6326c70440ad810205140568c45005e36ec0b9806f028a310c0408b5d030a02b40178dbb188a4604104804b0f2e126c5fa83530b520604123825c818303044dd41818976095416681810522134c85542cd8c0614220c2c2450a322f341684145805e02b4040814523a6047c0e6875a828b00bc6dd808100de051422480c50096155c04e4145815a00bc6dd814502e70f1c24d41458d7e3f3c2d091a1094e00bc6dd806f017b012c59740ad805e0204241806f0b5202b46218b5d188a0bec10a8223023605140b9844903e63aac04c80bf033a0b440c283cd21de31b405e41858b7e1f140c2417380620f4c16640bd809605ca056c02f090a020401785bf05c6120c03780bd089202b405f83cd02e20c14636804b013902f62df85a105ca206c1e980bc839340ac5e584bd08920e4c24288aa815b0b8c2d08449003a02643d087cd0ec100be040806f015a00ba04ec00b013e02741a988490f2e2eca0b9c09d06a621243bc8853109e1e5c62440ad815a05cc19a8e9a83732e5c5c940ad966a06e404080ad078e0f4c24a83d107a60f1c1cb8023006216e428b849723a6047c88b81c90dc2091c62d8178837300dc0dc832f06ce0c6410e8610863300d401b81b900620cbc3a0853d01020d9c0b98487071e01bc1a9834b002616a42498e6d08ae0c6436885d10bd10c66037859505ee174c84e83191d56455425390a716fd0d9e197839100de012c0568fc316750cbe1a580ad166a139c2808514837302040dc8bfd06cd06e61d680ad00de06e42738fc3065d08e62d0823886cf1d7424e434b871a0d2c1ff808b0062116c592434b815a0e6c0b98fc3071a01bc0dcc35315ba11a40dc41d988c2137a0dcc1d9037238941f78e2a83b338b40ec8e3086872a7c1a08b30865f14542df8494805f11240179064815b02b4218832f02e63a6c2dc855a865f1a6c0564133813e0e4c22440ad815a05cc0998e9b0b2616ec59284a70866132a14ac1f30ab504ce0b98bfd015a02040998295188a047c2d0859f09260eb41ce8cd90f3504ce0b9832f17fa0204056806f06a6004c1a18133076a0e3c8d0916886930104415434380de0d0c5ae82fb0446046c1b383490b260d2c12383fe86cf16442a985d30e9e1f6a1a4cb5d044608542d4839d0b4607cc2dc8554868701bc2d085950b3e174c1ce874f08910cbe0b98bfd015a02041d6806f21421d3c224855310b2125a18cd10f1d56323c25342b3805205dc0d0417380de0cba056c081015a31142ca81731d360aca0b9c081015a027c224838d02e6125404683fe82e702040568c45023e474c3ae809f08920e34244817302de101a056c0ad0102027c224803704d21f1c62182b38b2a39e4216906f0aa502b6040809f089210b473c85a9015a0c641598499066b16e459a431d863a1dc2159c5a91cf2020404f8449015a01bc159832f80962cea18cc023006e027c22a8f5c85670e641c682b30b76175420740ad86323d9c040809f08920e3473c806f015a0ffc045802920c502b605685530b2a10b483743198b2a10b473c831909323a6c2a9859520dd0c761a38a3a86331654040809f08920e6401a903c856716ec87042759a5a38c41f58e2c8103020449f849104e90a561118c8a85270e8c5a24081810224fc246827484ef01bc025425d9bea38246e48e050e1e3802104c6df029d06ee2a981ba83032374470887718922392060cded1bf209bc6a74081818205c40378081089608941ab893f04ba06020ecc3e31c5106e61f483e51c4d060624d81d91b862f141d681b91c0a38241f78dfe825f097c7ce40c180de04bc00e802d017e076c09380c0825f04bc309821d0e46008c104893f04ea120c2fb8cf307b60bfc495412f80de24fc09784d104ee0bec2d082e5030212a422283530372077c4574277825e09d45fe829500de24fc2698cf3104e120c1ee8bc709a20bfc13b8e9b0b2612a456d427780de39943d4427580de) (ReplayFast.packedGroup 6 0x133c253408381360094041411d823a0c82091c94301360094041853b0a0a14ec09191491d0a12148b18eab0afe134c88d86f082470ce429d85ef19422f2c05c848509a6048c099cd0309ca1e7c055813482473c3c61b81a08107020c5a741099286026c2e38537022e454c842806f0bf60ea41d584e5055615c4617843303e63ec47698481036e3e0c2944083935228340418aa4813703fc012812302920ccc09984e1211a2bd478e85c123623b540a381090136026464c90de82130ea42d3874702121d020a7c33303960dfa099c14f02662eda0a7c149066600640a7870502e60aac1b682c9192605c40c2c0c903023b3425f812482e705240e38b34829f052407f8c15004a048c0a7817305560ccc376801902e105ce19982571a1e021427f90df0f2206442f780f91d8e1b820a7c1230032123c0a78d45055605c20a7d19b029324fc0b9814f029105ce1658149829214ec19881fd051905260918025091e04a400c8ed5128642346ce82710f2635ba092ceab033e0492091c5c70292045c09182ab00320b240b88cc50192305419e8bed02e506060e98333059d05ce6548b3082e32ce459b8c7b1679053e1558019128a251c63d894a8293048c15f81231daa02cc00c858911d5048e07f918b0245051e17382408267086c13441318b4e13fc2cb85e88247048c59a412f82ea0aca096d10d20e5048e0e38122824b074c0928814824703fc2e381230bce0ca449e849b0b861f0c0a4873a824714140e3893d0246009409680ff0b8e04c402a849b03ae04ba098ce8520fe0ebc3b2838f23a104be12681c502f1048e74287c3127903fe07f812314b903fe0978019024603fc02585d506ca16c42e587111ca216c459c8b37167a0d1c61e412f964a048e07f832d009504867c58a0281ff012c3828947023603fc1f08019129624244a285ad1e5631ec8348fa70a820b5438987190e220d341a786f90c321a5429985670616037c20c811f90ca190208dc02511e903fe49f89470096009400c85c711ea252c4848945125616b47958c7b20d23e9c2a082d50e261c6438882ab067a0d341a786f90c321a5458b8533086e159c18584391e5e430205ed097134902062fd91a880e31e7c22a406f8a6e3e82018c637102207aa017cd530dc10096037802509de00ba012c5a900de02f419b802f05c244bc7cb8c5314e6048c08d8215004a00c42de80710baa1e1c2268e7b094e11d46154071805e0b8405e8f97066e29cc6298123004a16a4897811b042a00c42418b24806316f408c9077048e40242eb849703fe02041ff4025805e02f419b8a73042a44bc7cb82e1004a16a408f803109022cea018c025167602f42d4806f004a00bc1708337225e3e5c6298a73042a047c08d812302421d6401880710bb22cbc097824701fd04be1ff861b0102164c815812e80631d642bc838f0f5e2cbc018812f90d2129a090c0bd005e009419b912f0aa6240473f8e22823f126c5978121167504662de8db6817b047c05e802f127e12442468118823f02f4241893e818f0a4c06341198b7a174c2fb849681ff0d5418f40bd929200960128d43005d0096012822504ee44bc2f380bd0a0616441708b5d00de24f4848835517a20c6a05ec025044a09dc60e912f0bb60b845ae85a9023e046407f805f156e41fc2c987650179047e012822504ee307402f82e116ba01bc09380f922fe220a07fc75505f903460208a8e804b00942d4802f05c203fc10082150446047c00885c301a22ca4090ce671fde2f2a068cb2516662cf42d680d0823f03fc100802f00223e0c59f8c81169103fe01782e116ba24f401782e116ba29cc2f085e701fe24fc0328c2f097e10b42b44071893217ec038806481ff0094037802f002207e41708b5d01fe2e945618b9f0cb22e8207fc06f0402004407f85c919021c7432b8bb51762273c0b18aca81ff15f47a340d18b921c4c3738c8109ea20cc41d40c18aca25ba05ed1d1127902b6644857080e342bc2188c2e805f00bc0388337128501c603780711b7600bc19b8130813b0d1c1a08a3880e307c4017c02f00de012c07f848d00e22d32040c39503e642b2038c06f010200bc038804b01fe12343cb80ad044a087432980bd04120d4c2fd809d05f633641698449078e1bac3a2853f0aa2091c3ee81df0962237445088e5025e21da04ec071005e03fc04080ad0446085417b809d018206242688cf504c612a2060c223042a03447d88263097e1f8406482db05e1027604085a9005e01c40378353015a087405e80ff0236047c0c9804b091a1e5c5fa8223044a030412584bb0ada02747fe838b0769027605682f70102046c05e83ff04060272060c0c10aea002c183409d80de020401785a9009612343cb835307fe12ec1e38b71013a112208fc11f1f62051c61340ff805e020403880ad044a087432980bd044605c424d8e9b02e6164c2ca8591075a0bec07f81330df611241ce81bb033a128c7d840ff80de00bc0408071015a089410e8653044602f4104817109363a6c2ca82fb023616442c981730bf6060407f8121089103fe1d685fb01fe134475583ad08d20d4c0c28e091c0e053c56d83f307ea389a0c2c3ad0a8a2b6a0b8c02f010201c432980bd028b36ec24d40bd805e1204037802f090602b41128bc500961e5c1a983ad052637fa056c06f0102)))) (q (q (q (ReplayFast.packedGroup 6 0x157c21e420f81aa03646d5420d813e10ac3bd420982de36320fec1e50dc907d6110809a83db1bb412c82c483d7004472d41e58402026a0f1c01918f5077e205842d0ff106ee0788f588343027c29b85fb076e15c421687e0833b06ec8b140fb8342067407d874a836b03fc02541b1804a28220c2c20705ae13da09ec33d1a1d047607a90d91edd03d620a86ac81830f8c772407f81be01fc75f40159e223bcc2318423002a3d6a05ac04300f62f6406a8da2805f0a1c017408587ea0fa4693407587ba0f6c06188e680b306c47f6403b80b201d427983e11a0e0c3401d80c100220214038824b038e0d8a042cdd5060609541298d2104f2379c31b8efd0c42414c3938d4c80eb016477f823f00ea091c038808480eb016477f80b5041e04a403a849903be02e619f80b8816b016477f820f018200446b784990bfe04f4008823f0f2601c41228bf5016a33e2060ceff010b07ac68340599a0e17fc0da80591a0e13cc08e808b010a032406082bf030a02142798d0700b2047404580c90182092c15f8eff108203d4155808b0192104c03b83e1060621ac6048d5d1ec235ac6b78d3903ae079406981e30b820f2c64890391ace357c39b82350d06276c25a8d6c83c70ff46b284f117450306209833d1dfe0f840e380c1002235bc3b98e570a7e1ddc1e58fd681830d6c4358d5d1ac235ac14c80df018209ac15b86890c8a1f946b740c19ac235ac06f8d5d06b60c0c7c28d39049e03045fa81e31abe060c2064085823a016468385ff09e63bfc60a8bef010a0b2c10683170ece082413380330299021604285ff17de0c5c0a68033045a093a08ec0591a0e3bfc0f6833d03ea0afc1b683690ef608540ef8ecd03fa12c4219842f0aee3f5c46b8f8300223ce42e4811d10f108562798d0700b207b40fa877b06d20db416582bf05563bfc10a80111ade39bc3b984fb0f2631ec7868a0e842b104c1f0886b1812357467e8d6b1ab2075c10a915f1626235c2e090ca842b30243b38315029a1b7c6ab8c911ab6024c0d18d5f00820a7c42841f580b209520f6c5ff1dfe305418b8bef0ece07b416581f5041208364358e6f0ee613ec3c98f0d11e908266b18d57064a357a0fac27904a507b62ff8bef04120c5a02ccd070bfe13cc02c81b582521a6409ecfcd0309016611d8eff07c20d6c02c808b0492091c0e380c90826030407a886a818335846b58d6f01be15943f286cf0d0e0af415d826b04ce357a02cc1b5209608fc11d8eff06b60c0c02c801101820db46b78d211b1a387c2bb8daf01e2036409e40c1838e08aa02cd04b00b20db42bb88d680b3071c4358d6b018201642ba855b04ae464c0f640c190d635840608d6e836b305411f81b5002208aa0dacc151dfe21ac67e81b5048a356c02083e10ef635ac2098ea8836b019c6b185ff17de285c1f082a11ac203242688d6b082607d46b68d5f036a02547af8d6e83af164c0eb41438866050a08ec8d3023a2212104c24d029a00cc00f822c840b37342118dd28407004472b41f38b8607ca01dc5a70b823b4411f84e1209200ec61641ff8b7a174c2ef8def1e3a175c27085a5047e3b2480b838b042d07f6763802b033507e611f831722262c648ef41f385d22af20f8c76705dd07ae4a48b2f03bf071c654877a83a3175411f81d10ece0bbc2de85a503af16742d08c2c83a308fc88141c99412081c4d241c58b8a094a0ddc2e116c2307202ec05d0459067e346869d021103fe012801901fd04263028f8922d903fe07f8b3d038a042415f80ff033e0ccc0e481cb06fe177c0cf81bb06663cac38c8b39088e2cda0e4cf2b0e261a3452e88b11d1d071607f8a08821303fc50490e9134903fe07f8699033d03fe0cf8ecd096204240cf837b1f7603fa084c2c9021202e20ddcb63039228544d781c5216e06ea0e4c1c903a2083452e41d1941e396c4e041c98f16067a07fc0ff1429071687489d6837743a44c741b985ae11620cfc025003204941008fd111e9049609280251296067c00888f5128a16b42a3419f809603d649f80f5024b026c4a040f581ea00448bd8125057e462c4a14125833e23d207ac125013615cc07a419fa1d223aa07ac09b033e250401288f51fa208141058909128a16c416a84d90b963cd481287130e321c4437c870d0c321a545f880f5070e0c2c30586c308ca15044a5419f824a251a099c2c90fd60322092c01900b20b2c09284e323890496012809b129625042d68125026506462ff847a82e73364189417194ea32420a4c0dd1061051e16c8150819f068c06741338f2623a479a88f4824b396c47a411d8b021c4a084ccc51952032207fd0e9135d02f614e90f4817304940c0409b80e2319c041c0ff013601c4843918b047e094c07482d080e3026c0418071210a006405c40718106026c00c807101732ce459b8b3d0cb22a82038c08301720eac4a1915322ba167c2c88b250b4e17bc0af80708173171c041809b0032250c08b8601017a0ce405c8b2480c702ac03140bd8b9e1c6459c81b90c3202f4550408381063d144a18083067214ec084811d0aa600941d5813321be46c4098879f0bde2c341fb83fd099e147421a82c08267123c08e412381a6237a08ec9430b8e048c0418b29067217bc05c87330266047424d4133867214ec099411d839a0ce405c87330bde41fc08e876504c6) (ReplayFast.packedGroup 6 0x48e6e980010006373c1c981231a1603a40e2cdc7053a143c6eb41238176374420c815f019606ac6e380eb1b42048c6ae815d0e120e9a0d5c15f00fa1b2c0bfc62520a5048e6e8841902be032c01c806190ca18aa01cc07702be01841d340039ba210640af80030d961b24312905b1e6600e46e380e501d603a46a08da11a163c7c1d38d5d00c305547838477005500e60af8dd118e231cc14e82971bae37140918d41008e36cc0f78f6f1b9601848298d0b01ce00e40318da08073030c05f838b07f200e41ec8e750a0e4442091cdc51ba203846858dd5101636cc08fc27f17e9000e0af8dd1019610ea000cdd11ba610640af80011a82038407280e31b8e048c68580671b42374420c815f01961b1c00183bf02aa3c1c6cb84770ecd000e03386cb0d8e1894233800300f501f60af81231ba100066e88dd30832057c0658091000235f403481b3023d00066e88dd30832057c06580c3017e00046d080e7108e342c6e3803d00fa18ac32281238fca3752045cd0b007a374420c815f1d5100060488dd11ba610640af817f08c206ac23380670002342c0748dc70116373c091826b04e606c61378db317ea3712045c0671a16022c31741ab82be374406586e882ff374c0d480911ba2106406590c102be019c685808b08ee1f420afc3e11ba2030c05f8c7118e604f46ea83f507de342c6e580e901c2039c02a838b17d63e346e38d411b420f6423b846d1ba615940d48d7d00d205fc14e8dd70a0e1e9c0af417f9ba2106404880cb0c29057e14d814386b2372209ecdd11b9a02ae1f48dd4815305bc6be408382aa3c1c0ae847500563572031cf1f1ab9015e6d08d0b1e0e05742028d5c8043015c52e8025141200840318aa101062ccc802868b0cf21a3435386951ca209ac0e482d5167a0d141448e9516e63a1c8a28e911f1e0ab415781a91e25020e0128a0900ae2974010826b010604f459d40838042018c550805714ba02a404182b116720aac2fa83b68107018c550805714ba00841af86a70d3a3d0459b40578106002c0088b3b00ae02ac59940578106004459d8c4116722c940318523166a015c56e4083804a28240318aa10042020c59d8c4116720ac40a18b330b021a9c1af83411679050e0128a0901062cec592815f015707fc59a4083804209ac2e3808280c7008413580630b8e009450481430022020e05590e90e262ccc34691a30105050e0128a09004209ac03180ff14ba2ccc09ed197010504d612f813480c706c40318b3b05ae24fc59285d506ca00842fc8b39167a2cdc12f8135068e402452e406380c62cca09ac541064e14c432a857d0e5a30f2031cb3b1dfe297416a806301530d1c59e4063966e0084103825f0e01008601089a500c635dc59a4063804a2cec031801101561c4c34e868d127e0ccc50482d71f2a08040f68b3b00c6004405587130d1a28247ca8201057e026c5998b3d0e22394449f833316722cdc2d68c3d027a06aa031c0ff0151008601089a500c602ac3898aa1167624fc19c8b3d06820b1c0db819f036102ae2e78b3a80c72cec0318aa0815307d459940638022297452a8b3c804300844d240578926121c0e84021964a082459a85b900423eb47b28a2c804302a4012893f00423b4c02b85a123ae0bac25381f703bd015e49f80a900423b4c0af85b90b4a02ac02b821f188d015e055893f015200840af8c670b7200942ea85a5166e2ccc59c8a5d14122cf426c85b505aa015c2d184430e1a1ca484c8aa080af3b4c2dc833900c61f6a010c02100ae02ae109902c80af057c2dc83390b4a015c273909102fe00e428580638156413c09a4057867217542d18455094202ac10f8bbd1ea2015c14580631e7900860af8025004217bc17540218b3e16e4010821303ee423c28b8143179a0b042658251079a122c04740a9967202a45998c67166902a659b85a5127e07142f78213043e08042ea815f04c6142c0fc82d301522cd20fcc025141230cc2918b35219a2b720e2c355166a08fc0e281f88413269449f8c390baa2c92085c5b90b7e126a007c827001e203c08541cb804a283a0b0c17522c5025604a8806811b0afc0468333025d023610b82dd0119043e2af8c5d0f1e1af407f863d0a550236087816103960b2c6848dab011a2b946d7855f234236c2087c161021e082410b8d188413043c106809703960b24165808d0492092c5728209043a083c7008e131b9a36fc0d3841501ba0a9210ecf4f0add08261048217885e33943bd420f885e305426442099c2638542af8e16821f08340b0815505960d6c8d0899b021e1aec35e86391d9e085c76581a7034a082468a410f859608348d0838902c205541ad899b0d761af431c8ecf041e085c76581a50412043c67f4209811a2b94104816f1b1d085e68e8e210492092c6e88eb31b81083e0aa8303041e3b2c68e8e21049210946e8420f860602ec0d28237041e02341248ae51bae3744104c55f0411083e67f83111a15043e23a810e841b058410682c90596346c70c808d15ca386c005855f0e6e38720b0c1550396083c7e286270c720d6c0b081cb041a36a40aa81cb041e3f143118f3318ea085c10e84330ef6026469d421d839636c210bc1550396083c7e286231e6631d410b8da71a7610bc04c877a842f05547e286211de6072c1c485131b5d043e38f810e842b)) (q (ReplayFast.packedGroup 6 0x37540aa8043004e342c6e880dd0ece11840008eb900be20346e68dcb040a0f9473188548087009c68581550086018a041cdcd1bae31742af883c80c70004031801f011e0fec6e68dd1082e03741f0805f1b9606dc02c8d4115260df2031c00100be372c7dc806307c20fec6e8820501ba01646a0804f029a029c01040639aba000402f81b71d1a00940cc8dd51b96053423b8dcd07ca19da02fc3fd00aa202412590ee8087009c685815501f200943a54027836e055403b815d1e0e357407c8b19004d00e60128128804f01dc0db8063040a37340ae8d5d1e0e03e406a8155029a118401291631b9636440218bdd0e410036012812a800b040c23b8a42800300046d080e7001a06aa000c00d1a8237440028dd3083200040af80cb036e06a401c8dc9004e35f402c8dcb00be12dc36e86471e46199c88581bf1aba03b4783405f800a374c061846108c62fac6e64059a18a453a01cc0051ba606a46e881b7001a350400080cb007206fc22f815506ba371c0748d0b1e0e040c0a684770392373201cc0051ba606a46e8841902be197c33386d90c8a12e435585eb0aba2f346eb400d9ba200146e984190002057c06580e101ca038c6858dc71b42019c0d4800d004e3724150835d0536117c32f86d9010630341df84b70f82365c230848f0ecd009e08181a90bda0c3c230814b096e05543238667037d00360718da101c2032c6be8f071cbe198c3128058800b00040af80cb000a02946d080d1001a372c02f800d1b9637440708d410072000400280a51b4203448a7862d0466009c2f681071afa1d446cb40279ba203846a0800d1b96453c319863901d2371c01c8001000a02946d080d10b3e16540af80cb18e231cc6e482a101fa0d74044891d037a009c0968d7d02722412043c3fb1b99017e68580bf0e1202d202bc639037d00e60068dcb1ba200e468580bf122e015a01cc00d1b96000400280a51b4203440af8dd1019603a40708dc71a82453c31986350c7219143048dd7043a37241ae81c2801b000400280a51b4203440af8dd1019600e468580e901c2371c6a080911f1a0ff46e6806d082e017c0768d5d0332011400680a30c5a020c3328dc9053a15bc6eb405f814a00e468583fd01d20014000815f01fa17b46be805f010e216a07ecdc71b423724150891881a3069c0d28dc90bda35f201cc00100ee02946d08f8d1b9a05240728dc700ce03446be81a51ba2105c06580bf00721894481905f1b89034603b80bf00ce02946d080050002057c6e880cb0bda040c0a98dc905ce03446ae803f1f1a01ec6e68621082e052407287bd1b8e373c04b84a481a30004002810302d2053205fc0a5000a00042cf859518e231cc0aa80271e0d029600280c3191d003600085950b4231c4135826f0149001605f800508e23732002c00d1b9603846a080491ba2118442a86b71e66001205fc461001a372c6e88d0b08e2373402181c0801b374400684171f1a3732052c1711b890166685803982be3f1a006c4610002374402c847108ea37346be805f001a342c01c8ccf1b4239c47e58d97020e073c1aa400d80be3734000815f0196030c07480e71b8e36840d2800d053a0a5c6eb8dc503f6099c1aa8b630aad017e000805f01ce048c6d0405f82aa0004685806302b2357407e805f024e04ac0e782e106a101666e480bf018603446d0873f1b8e0a6c0528d4101ce342c01e809102be032c23a80591af903466e484610002057c06581a701a2342c0748dc7053611c423a8dcd1afa0034091c1571aba03b601280fd02c1034601c8dd0814b374407080e31a16368401cc47101da3732002c0e1014a3502000cdd1019600e46e680d11a8207140748dc70002372c0248dd50aca03043648f33014900060e280e91b8e03446a08dd10072373420b815f019600046d980470c6a1914091843c800307140688d41007237340008c7118e607440738da11ba2105c0af80cb21ae10ec3648efb20b63ccc0528c6b1e3e00146e78d5d094605d40158d970d8a05f20e8c3fd00aa11cc23586d10762168a0e2c0d103573504685815f0196414c01e8888829335046858dd1082e0712052c0cb01490346000815f01c2038c6858da100c63f1c6e880391b9a105c0af80cb0c561914068844081db118423a864b1af903460728dc70117048c6e84083867a0d7425282a10f75018e6d080831a1500e601c805781a2350201cc0c300023754238815f1ba2032c02b8dc701d603a4685803900fa375c031861b1b9e46542ae855880fb106c10a40639ba200040af80cb18e231cc5b889551b9e105421d40399b421b2c36486251e6600e4031405780023e346e58dd1014231cc63880c31baa11c40af82ab0aca015c1fd8d0b01da06ac26884c50dea106c6e78dd70c36127c5b8405798aa378c572850d0ae900066e980011b9a03446a080571b42039c0454057812201b46e8841902be032c0d4807d02923d3402b8d0b01d2048c6e3407d9ba210640e48d0b01d2371c14b8dc500fa1b2479980471dea36ca0e4cdd1083207160af80cb00ae0676365843a80af01dc0db815f1ba202fc6388c731e9218941d381551e0e057402b8d5d01f200ac23085c308de21541dd8dcb0702017c3f1819c824715946ea40d181ca038412a40039a1603446d940019ba600040018dcf0726048c6a080e50389) (ReplayFast.packedGroup 6 0x35f40d2866080a700346ae800308c211dc09f8d7c80a3118423180490ece35f2024c463015100f6019838b007a01541fc83ae807b00cc1c58dd1001a35740018d0b007e03641fb83d7082637541fa878900160004220855f007342c46eb40339b96003422e8d5c802f2f647ed80f4801b00f401c800d0dfe372a006cdd1007200f400680171a1600cc20c84151ba646e46e7403d801a005c6858dcd1ba20ee420b80331b960364006800300022fa46a08061074d00e6010800d091e00e2019c00317b23f6c356401782ea00e2006c003000200f46a08193031e36846cb81a30066372c6e880dd037e198c3128bd91a16197400b800d1b9a35f420b80528067000402480331a15012601e8d41032636840c78d970346000c6e880dd037e198c3128fc71ba20fd46ea403d8092342c6e88dd5007a000c1fa8050809301246e580010065012602480d31ba10126000807f0cba01246e88dcd07c2105c02c407f8006342c48b8dd080a30e9c0668888801b03e40288167001901ce68580030db501b600580010d960324219807d1bad014e06e80031cbe2194333404982ea4402023c2d505ea3a3a01ac537200217d42198cf3185d00ce0ba805e804f0e0c35b8f490c1e1b2c7b68db30496371c06f85650181005e00083e307e2373432e8d0a800f2314001c0031ba10016012803b02a1000e0038005004e36846da81550002001c0138da10066076c01a80b7017617fc1ad8c7318e200141be80171b9a09ac7308287050a371c4d18002806b001c00280271b4236d46398c71000205540138da1000a001c019837d1a1603642ff835b002e373420b806d050e39846d98281050a00d2019c007004e36840aa800103b9001e00b8dcd082e01b400280271b4205540008c730326062c6ae8d970066342c1dc8159007e35f400381e10092011c6e58383007e065c0ec809902aa05440a3803a8093009c6d08155035e374c40b8475020a07c4263404786b6342c06c809318e231cc023836b06e237246e3829b10a1011e02d80010d8236cc5bf8c51050200d66e3876b1b89001e00280271b4200cc68580d90316365c0cb80171b9a105c036800118e231cc26884d31ba617a40d780071b96016c3608c510162000c6e382810c4a240c6e24007800a009c6d0818b1b2e064c6ae80331a1600fc00b83b901e6024c6e6838301b2105c0038534806700140138da1032e005c6e6841702aa00046388c731d1a013c1f08035006635f402f8dcb1baa011c26884d31ba617a423188551e921b2c3f28c511b8d011e0aa8001004e36840f08035800a013c0138da1002e31c4639802f18a20dc2017cdd51b42373420b806d1b8e062c6cb8093032e064c2b2802f06de37240d6829b00fd00be1278c7118e600ba019c0271b4200140aa8e8d07c2013c0c58d97032e005c6e6841700da00046388c730d5e017c05384d109a6372c6ea81511ba617a41c18011035e020c04482850ada0b4200bc00502aa005c1fd8e8c802f00140138da1002e02bc6ae40179a16005c6e583f101b2009c6d081591afa11dc52180351baa00cc30d884b1b9e375c7b790d900f900ce0138da11a1605646be8477002e372c019800501320f2c021c73f04a900ce317811d1b9d005e00280271b4205546388c73071602bc6ae81591afa11dc1fb8f8d02a21d9c0eb903f0c5e3e042578dd71baa00441fa855f15e63a6c5724005802e372c0238005006635f40138da102aa00046388c7300be342c0ac8d5d190e372402481db1e7a01cc0ca84d31b2e010c2f44049800205540138da1002e372c0238005006635f402f8d0b02b235746438049182a00e2024c047004e36841b980051afa31c40008155002e372c019805f1a1605646ae8c871b9231cc0ee81891cba365c021c3251b8a09f476a4033862e009c7778da0800b005c6e580431a1600141dc80328087009c3148da08067010c6a04005800a35040aa87671b2e053407780171b960fdc23e862f1ba609946e74005800a011c0138da102aa45346cb814b0066321c0298dc8800b118402380171b9635040138da102aa170c0f980491aba01146ea8011000a2df424184770146423c5a640059a82005c6e580491aba01140f98461004e36840aa86b905ce0014051cdd51b9a0fa47808dcf0eca015463b8d0a80a70c941348dc48093005c6e58155004a03e48b14047802e372c0138da10c520952021c03d0fe2188c7998fa2802f005c00ec3ef1ba9005e6a080170086011c012802d003a05543c2812b02263572023cd0b0092009c6d080a31d51010e00b8d0b1b8e35040bf86310d02011c13581b0802f3504021805300a236cc6ae8dd509e20124052866b0d66005c7b64087948635f2021cdd502aa000404780431a82092c6d980a50d663db41c18086814b18c48a740a3883610646eb87991ba5005e00b81130421010e6ea8d411b8e1594069800100860a3c21e8dcf083202463ef8dd280871b24799914e804f055400080271a16010c6be81571aba017c0288dcb004a232c6cb80f70122033c6a04091808635f40aa81571aba009c68580510002374432e8dcd004a232c6cb8417034a01a404480431afa05540ab8d5d004e342c000805f1b96374432e8dcd07060f8c06e8dd5082e092c6d98f6d0d660672044c0931baa371c127856500fe0a5c08f8dc48087))) (q (q (ReplayFast.packedGroup 6 0x12fc81587e0803b003c29b8c230342129c25f902b0bf61f841db4013801e000c29b85fb09aa12fc617400f801e17ec00184d4801f14dc2fd801300ca01bc219855b210e13841229083001e031426640138a6e17ec2b8857b0e0a10cc01a87e1022e30bc7be804b0ec5003e86b8734800717ec29b8571000610b47e940038006089c29b90330d1e1344303893d0d1e004c00185fb0a6e15ec125818719ce0b2c13c8571001e063439c83550aa22d340088d7e802717ec29b857b05961a3c2b8800f0096004c39c85511699004e2fd85370af6000c125818719ce09e427482cb004a0cea007c537001e13f42fd90010af600747778013085a469a00ec4910a6e003c27e862909a212342fd857b01d6400424180030b4e411c0c886e3201233cc0a88c2f06ae02b40ed842d05ba063442681d4801f17ec38540038a6e169c2fd801d22a6124426885970af6064407581db003a454c2cb85fb0a6e411c241848d09a215ec2d38191003e0aac800853f210a18a484388730b3a0634254800f14b616dc5988003153d003e1a98ad9063a003a00fc119003b00740e6809b129100762fd91ad0a6e17ec0378131061a03ac8438c2f03b610cc216818d095601c459740159d1a03ea007c275010a38ac1f68d2a801b12340104007806e008c11640058682080a001c3451dc5000600683e1000e342c002800300020fdc6e88dd51b9603645ec800b0c56191403e8038801b374400a8dcf001a372c0038d0b0006005a006c0050716003c23083d7085e374481f80071a1600746d08015000631c4639800d02da1d9c0a881d7095e37541fa88a4801b00142178dd3000e342c6e880d91bae104c0068d5d007e00546e78097000635f40d9801f1b8e0a74794401f800a10bc6e98d7d0366001c68580d91bae019c00e8da1002a373c04b800d1aba000c00f86210c4a3c4415481bb1b920c0c643401f800e342c06c800d1aba00fc0018078801f37446ea80071a1600141fa8ad9001e11dc6be400f8006001c6858dd507ea00346ae803f01b201ec3108f110016001400e8da1228e06cc6e9842f0085001e002801d1b420fec0bb8e8d00b100160028dcd002a373c0068d5d0006374409e91731f6a18ac0038d0b007e0c22003c01d1b4200146e68dd10c52017c6ea4005800e118400e8da1004e00340008c73148605b4016810502060014007400788c200746d08027001a3574001801f1a1600fc521816d009e01540828d97000e13446e98dd1077206bc06c8c34800f0bbc003401f88c200746d08027002a00340008c7118e605ac0a88767029a075c629802d003e023c01d86af091a12b40018dd50022231a013c0151b9e37341c4841d003a36840008c731afa009c019846108c6374c0bb84d106ea078402c80991d1a0f84012803b1ba23754017810f0f32375a019c0151b9e37346be8033071210741e04033801a357400186bb1ce205048e383030285009e6858dcd06ee00346ae803f002a373c6e680031ba2036403d86211de6266a00ec0331a82014400e806900ce35f402b8d0a803b009c6e880dd002a373c20f81a9012e000c770801d1b9601440268d7d009200f40298dd7053a01146e3403d80a200cc6a08dcd007a0ee402bc16f1d1900f600a8dcf071218947a48dd101ba00346ae8003077600f489d8d0a80a70e2c23b903e8093009c6e880dd0352000c024404d804e374406e81a90006014c6e380451bae01347918048809b00346ae80f1003a372c028802700060132022c0331a8200746e5805b05460112029c00d1aba03c400e8dcb00a2009c6e880dd002a373c20f81a9012e000c05e8dd7011610fc3658f23009b442c7ad8461009a373200ec0271ba200546e7841f0352000c00e80dd0876015c36640519ba200546e7800300a637340288dcb002e0fec685405387c2014c0288dca80a700546e78389004e374406e841f0006005c21d8d0b0d9600f47a483ba80a30f840138dd101ba06a400183fd00e6012633181be807b009c006805108c6012403140279ba6009c6e6803d0156374201ec03d1ba5011613d8dc4807b374406e80151b9e009c6e68dd513363d24036402788e200f200ac0271b42000c6e880dd008a10ac6e980150221011604f8001019100560228dcb0006198c32f862500a62f6468580151b9a0fec31740158cbe014c0308003008a372c331862517b2342c7a48dd3004e3684006885500a2012400a806380c635f2030c0451b960f841f1862f1b99009e04f8dd1004e01846e684290085018600180451b96009c6858bd90c4a036403380610066350403f8d7d1486015400f8d970126020c0d78dd30856323a041c417013e00047a680c9085a375c04a829d1b8a09ec6e3407f80c2013c00180451b96009c6858bd90c423c440008f5b0121013e0068d5d01de03c40434027806635040228dcb0002013c0bb808f07c20fec6e68dd50706105c01383bc80bf017c6e54061808a372c00180530c422f64685817700c1014e23080451b963bcc78888551b9a11c40298dd280c311840198d41008a372c74683fb1b9a375402fc02710a9011602280598066350202ac101148501161c6805b076a00045bf821b0f7a415c02d80011e0610ac7698b0c80673744069800d1aba011400180331a161b5463a4033806600346ae8003000218a402f8da102de) (ReplayFast.packedGroup 6 0x1c44728888d00b6226a01bca830e9a234a015c01f0e261a3440c401f9d321e5200dc01b003b0cb4010401b803603fc00c812504021b94487401b803603fc5054017802e2a7c0128a07003e013c00e401f803e00846dd801c803f008400f8a5b003a22bc0898b31217e011c345868d00d639443538483006e019a00fc035003b2cc400b8b2f00962cbc00f801d03d6014200ec01d001e007c015825f165e004400b8ab5004a3f5450d401f804a24f401f8339140e2cbc017871300221a74346801f127900fe00b8993165e0044163802f0e3a195c7cf80db0ede1c4472885f1035200742ae8005053a00ac2a48058805700ac597802f0e3a195c3888e510e261a743468011003a157400b8ab9136e0b1c7cf80050be206a41568427004a00fc507826d1f2900ae01581ca807f0d0488a832b05be05f432d863f0a9900ae49e8339165e00bc389869d0d1a004400fc017003d00760288b2f1662005c49e801d0672012c01787130d3a1a3400c801f80da2a7a00ecb2f002e012c00e802b007e007c4c989b716621504002401f965e005c3988ab5003e2dda01fc03f165e005c025802f0e261a347ca802a807f0794597402b803a2cbc00b802513da283c4bd801f8562078c598401d803a009450e401d965e0064176805303ca005c597804b199a00ba00bc93d0666008434c80b880170e8c01640098606012a003c0090b4e32d4003802d19760fbc1f48cab0da632b2003ccbb000e325465a800b0012169c2d2856507f60ff46568cab0e1e00041238c6109e200645d640098012002e0038f6a8013001c12a8009197600642d28078801332ec0038c950012159465a4009803a0a745e7800b07c232d400b8cbf0dde19242888ef30c5632b43f880090d2500765e7800b07c208f42d4800701ae169c65a8257002e19b432486850c560ae43f8905304d600fc02e401787c20064295400b8b4e00b403d83f50085001e65a802b0016001c00b843118c632ec03f802c802f32ec015806f00e1001e00b8007005600b42d385a519762bf41618b4d0a4a271a00bc58b0b0e145c01580170b4e16941248bdf00320eb40638bd4802f169c01583ad001600743178077005a01340aa801707ea01ec669401799d233c400b8cd4803b00ac01685a7075a01dc024801c800f00ac016800b0b4e162c2c385a904d60104003824b2046091482083db003e01260248f5317ad01261f283ed17a9010665a8041009209ac015802d005201cc3bf404d8056002c026407381ca00ac00585a5016202cc0118707093600ac00585dd0b4a2bfa024c02b0b4e2fdc02483ad17e50126015802d07de2fea020c26b005600b42d38041075a01cc03d804917a901ee1f983ef17b501ce2d3802b00160284135806f008201c41d6802d0b16161c2f285a5049232ac49480c72082049424d817507a205ca038c02d0b4e336c1f78cd0808300ac016800b0b4e17942d28cf1075a33541f880c717be0104092406f997600ac01685a707ca0fa4021c3ad19a50106097849a8057020c2d2806f00e216940398c4f19760f840058041179e00ac06a88bb1f8a004431381510c72397c60f40418b16161c12490cb104900ae62785e50bba178c5e7804102ba00ac02140718b16161c0758cbb019201c41e58cad0a36407c1228249085a31845e78cb5069232c2039c48f004101060398c1e801701ec03882c9010a01f41228c61179e32ec020800b207611841ea8cad18ee32d203ec0710b16161c03e813300f5021603d80710b16161c124851b19760f54005877a80ff0fbc655407b80f60d5c03f4083801632ea03fc07b194e169c3df8021090200b41d683a3195501ee038858b0b0e16342f285a900f603ac11f8ea703b6437c064807d87aa146a03dc0210bba1354038823f0b16161c80640798aa6240465f4073979e056c62740718b4a01be65d801916990196240802c80930fd4669402d805a2b8201bc34505aa0bcc34686a7006e0d82016c065005900ee012803a806f0d1434b86a70e523a1c65b803706be3e6c7ec82a701b612cc024405581be060a016cae7004a00640168adf036a00bc38986e700de283c02a8e4880df2b9c0168ae915be06d400c8ae3005e16b40dc8710805b2b9c010806f09da00640fe802c80df00944798025141e000c572801900de17fc19981d3024101be01281f512ee283c0018ae513ce0ac40f18a0280db0b1c0db8341021101767c8805d1a71004e0098f9480d302340a7405b9fb23e6c213834505aa195c327861d06be0d848018e8701b606a402d4067900a2dac7cd83451b3e3f64213835f01b606a414e806280cb36ec010404980923b82031c04921810186024823080bf0124778405b80923b0a02cc0491d7d015e2bb8179117501561d189f680a728744dc90e916f101460128a06809f1244010404d8b4a126a024c049009a1c4c017879d009a1c4c7268048809b009434e8f8f0f0501263ff8021004a1e0c248873d022630647c740458a4200f2021cc09181617a201ec025142100e65078019199100de2db813a805b293456f802d006b0464010402d95ce00b4017403381360804883402f8022173a016c7130d1a009e0f28f94803f2f7c00ecce107ce3352009c2010249003e0108003803a01bc009908709c23d2c1fb80030b26091428d40038006003c03785fb09aa)) (q (ReplayFast.packedGroup 6 0x440028593002d001e003800f002a00240008075001a0d6470080491c11001e00080068007002400a800f0026012c00140178c5e31540184007800e11a2000cdbb000100562488000802717dc00040118ba60002006c001001a00040278001000e00842fb801120120d542348e04802300042418144801f1234000400b806a0002004c4830001001e010800109220052001c02b1466000a002c005008600f40248d30800b0014699802d1a69001602280471c6d000e68c802b1c2a010c7094001803a000401085ff005201a409b4001803a001401280110012002c0018541001e000426c801900360b5c1a083390a620984010800710c21a940bd810d0226114c01340078682001c26c8541036e067c35387291f3e30f42f982b50b6606a400980630902106420f80390a5d003e005801f0035002e004800300460d0416b81350021000e0178021004a006400580030002007400b803f00360614008400b8012008c00e800b0042005c01f400b8066006c0078001000a0084005802702263fec348864d006e0aac35440378aea004429f883e80670e7c100908500660002005c003091e002a015c02b0082012468e402b809a3482014c029002a071c00e4029802a00ac16582c9003a00dc60a817b00520d62015c01500a217fc26a400b80160002011c02500310056241848d004a008c0e98333198a005460a818700760d62011c483091a35dc0128023025235bc0158d651466359c0248d6a805700f46b540238046009401584911aee1dda015c01d004717fc0e984d50cea04340e98333033605ec01180298bfe01a434c8cc5038e1dec21584c1007604546608f271e59008e08681d30666066c01185ff00d2453434c8479005200aa011c5ff00d21a6423c848d09063f3474680b116fe008a028c1d3003901360238e1e8097126c08585d2805b0f8c016404987d200b2023c3eb005901161f8802c80870fd4016404187da00b201ec3ef005900e6291802c802f175400b40378d320602019c2070035007e633801e800300045a2402f80022d5a015c00100ad009e00088ba803f00045a6401d8002252200dc001135900660008a1280270004590401180022d4a004c0011555001e00087fa800b2d6c000c021000a00440008007013608040048f950c9e1c742e685cf1276149c03240118002001c04d82010012000c3218a8c800f000401787130d1a009c00440058002002400c8032800300140048001000e007c01080050035001e002801d002500160098021001200bc3898005066630540e9833d033d00160158009000e00bc389868d0e3a195c3888e510d3a0044002402b80022a8a009c0011281002608d8025142a00840098009004a28445078e990e3a195c3888e510b5a07d401281e3187a0aac19e837b0085004e0128001141500260008021000600aa003c001168d00160228f94800306d40038001002600dc0048011005e1c4c3738e4907420e9466485ad0e22394437c845903d20b7c0028aa9187a0c8c6cd4005805e1c7432b87111ca200442f891451f3e001432c842701b606a414e87f700bd00264a28339004a002201bcb55002200bc38986e70d1a392422e8605004a2852009c02f0e261a343738001007a004c1008f950072000410c8a1f05c2004401787130dce080427a84d70fea2d242e08037002d00f601787130dce00440008cc90402004e09286990041001e012802f0e26001c10080110dce3324507801102c9001e00b8001024a0ce429c80070041002601787130d3a1a340088a0f154e01b45aa40018002002407f803d0042009401787130d1a19d40098a0e807b00840008009059603fc008802f0e261b9c6648201038e0492000c009007a03fc01787130d1a1b9c008802500020104724845d0ed9010601e89d50003010400480ff007a00bc389868d0dce0044302804d0082002407f802f0e261a347ca820b007a181434e86e70e22004418185ad0092011c00089ce808f16b401787130df21c4426c85411f52452c87884b108861004018c4a7002d000611f800100622fe438180f300c1010600480ff004a00f44c1897f047e000450780ff005e1c6430c87130df20044181835b2102366c02a81e2807b002407f802f0e261be437380110b02010401e8025141e00e472485410a8628c411f80011d6620e4337838520b6100a01ec00901fe004401787130b0200f2020c009004a03fc01780110e26160437c883f141d002602380410096004487480088097011c020804b0e6243e410382d704b5012e0208008808f26440208009008e26ba024c4db0de6452a023c1b500223f44017871d0cae1c4472887130d3a01161a082c71d3e3f548b685f11f3e036c0798f150cb619f434381e70cb21f5a020c047008200840da8011005e1c44012804b0d1a1b9c02480450c0a01364eb845d1c91012e4cc8975132a16b40dc40498092260a020c1b50022011c0108581008101260da804512e9011e389802f0369010601289e9142a0d04020801114aa277a022c01106820102004c009005e1c7432b80251422010e4bc89e902c62852004c04506a60094004809d1c11006e247801a801300244f2404190ae3fe479c4023891a00b4011870705fd001e0038080807f001c79b4037800e115200dc01b009500ae0128a0a803f00dc015801f0e3a) (ReplayFast.packedGroup 0 0xb0042001c0018007001a0004004800f0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30541 : (runProg 6 (evenMask 217) (s30541,get4 s30541 0) p30541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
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
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h51 h64 h79 h84 h87 h92 h93 h102 h104 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s30541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4548 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z5361,Z864,Z864⟩,⟨Z1871,Z6112,Z1871,Z1871⟩,⟨(R Z3315 u127 127),(R (R Z7734 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u84 Z179 84),Z4796,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1112,Z5496,Z1112,Z1112⟩,⟨(R u108 Z2273 108),Z6448,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3545⟩,⟨⟨(R u65 Z424 65),(R Z4950 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1340 u92 92),Z5696,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2610 u116 116),Z6755,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3823⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5205,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1659,(R (R (R Z5831 u45 45) u51 51) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2946 57),(R (R Z7248 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4270 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4656 u48 48) u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R Z5397 u48 48),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1993 7),(R (R Z6196 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3351,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z247,Z4836,Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2334,(R Z6516 u104 104),Z2334,Z2334⟩,Z3594⟩,⟨⟨Z480,(R (R Z4986 u14 14) u51 51),Z480,Z480⟩,⟨Z1393,(R (R Z5723 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2677,(R (R (R Z6846 u28 28) u92 92) u116 116),Z2677,Z2677⟩,Z3868⟩,⟨⟨(R Z704 u110 110),(R Z5257 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u42 Z1720 42),(R Z5854 u51 51),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 Z2963 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4340 u45 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4707 u51 51) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z5437,Z958,Z958⟩,⟨(R Z2055 u48 48),Z6272,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3390,(R (R Z7825 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z319 71),(R Z4871 u51 51),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),(R Z5635 u48 48),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2432,(R (R Z6568 u28 28) u92 92),Z2432,Z2432⟩,Z3663⟩,⟨⟨Z517,(R (R (R Z5006 u14 14) u38 38) u102 102),Z517,Z517⟩,⟨(R u29 Z1557 29),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2827,(R (R Z6961 u28 28) u92 92),Z2827,Z2827⟩,(R Z4030 u51 51)⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R Z5294 u48 48) u117 117),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R Z1791 u51 51),(R (R Z5871 u117 117) u127 127),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u121 Z3059 121),(R (R (R Z7526 u28 28) u92 92) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4443 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4743 u14 14) u45 45),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1038 29),(R (R (R Z5459 u38 38) u51 51) u102 102),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2189,(R (R Z6362 u28 28) u92 92),Z2189,Z2189⟩,Z3470⟩,⟨⟨(R u71 Z361 71),Z4901,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5658 u38 38) u51 51) u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2535 121),(R Z6646 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5042 u14 14) u51 51),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5792 u45 45) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2885,(R (R Z7118 u28 28) u92 92),Z2885,Z2885⟩,(R Z4114 u14 14)⟩,⟨⟨(R Z809 u79 79),Z5321,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1818,(R Z6024 u116 116),Z1818,Z1818⟩,⟨(R u126 Z3203 126),Z7634,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,(R (R (R Z5366 u38 38) u48 48) u102 102),Z883,Z883⟩,⟨Z1908,(R (R Z6130 u28 28) u92 92),Z1908,Z1908⟩,⟨Z3320,(R (R (R Z7739 u28 28) u92 92) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z185,Z4801,Z185,Z185⟩,⟨Z1121,(R Z5503 u117 117),Z1121,Z1121⟩,⟨(R u108 Z2277 108),Z6468,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3551⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4955 u14 14) u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R Z5700 u51 51),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2652,(R (R Z6783 u28 28) u92 92),Z2652,Z2652⟩,Z3830⟩,⟨⟨Z679,Z5216,Z679,Z679⟩,⟨(R u1 Z1672 1),(R (R Z5838 u48 48) u51 51),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2950 121),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4284 u45 45)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4681,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5405,Z908,Z908⟩,⟨(R u71 Z2016 71),(R Z6216 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3357,(R Z7774 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z287,Z4846,Z287,Z287⟩,⟨(R u7 Z1149 7),(R (R Z5605 u38 38) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2344 u110 110),(R (R Z6536 u28 28) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3616⟩,⟨⟨(R Z489 u106 106),(R (R Z4990 u14 14) u127 127),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R (R Z5727 u38 38) u45 45) u51 51) u102 102),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R (R Z2689 u20 20) u51 51),Z6850,(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,Z3882⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5263 u38 38) u51 51) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,(R Z5858 u117 117),Z1741,Z1741⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7447 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4352 u51 51)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4716 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1002 84),Z5441,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2097 57),Z6292,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3425⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4883 u48 48),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u84 Z1225 84),(R Z5642 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6584 u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3690⟩,⟨⟨Z535,(R (R (R Z5010 u14 14) u38 38) u102 102),Z535,Z535⟩,⟨(R u29 Z1568 29),(R (R (R (R Z5743 u38 38) u51 51) u102 102) u117 117),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2839,(R Z6990 u116 116),Z2839,Z2839⟩,(R Z4057 u14 14)⟩,⟨⟨Z795,(R Z5299 u117 117),Z795,Z795⟩,⟨Z1796,Z5980,Z1796,Z1796⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7588 u28 28) u92 92),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4748 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5473 u45 45),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2213 u44 44),Z6392,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3488⟩,⟨⟨(R u71 Z366 71),(R Z4922 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2548 121),(R Z6666 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨(R u108 Z576 108),(R (R (R Z5050 u14 14) u51 51) u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1634,(R Z5806 u127 127),Z1634,Z1634⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7131 u28 28) u92 92),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4210 u38 38) u102 102)⟩,⟨⟨(R u1 Z819 1),(R (R Z5341 u38 38) u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1824,Z6052,Z1824,Z1824⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7653,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R (R (R Z4526 u38 38) u48 48) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4633 u45 45) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z888 u20 20),(R (R Z5370 u38 38) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1923 u117 117),Z6148,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3325,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4812 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R (R Z5587 u38 38) u102 102),Z1126,Z1126⟩,⟨(R u108 Z2287 108),(R Z6488 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3568⟩,⟨⟨(R u42 Z455 42),(R (R Z4961 u14 14) u51 51),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨Z1384,(R (R Z5704 u117 117) u127 127),Z1384,Z1384⟩,⟨Z2658,Z6822,Z2658,Z2658⟩,Z3858⟩,⟨⟨Z684,(R (R Z5236 u38 38) u102 102),Z684,Z684⟩,⟨(R u65 Z1695 65),(R (R Z5842 u48 48) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2955 121),Z7262,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R (R Z5411 u51 51) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2022 71),Z6240,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,(R (R Z7789 u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4852 u38 38) u48 48) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1197,Z5622,Z1197,Z1197⟩,⟨Z2401,(R (R Z6546 u28 28) u92 92),Z2401,Z2401⟩,Z3633⟩,⟨⟨Z493,(R (R Z4995 u14 14) u48 48),Z493,Z493⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6856,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3974 u14 14)⟩,⟨⟨(R u7 Z722 7),(R Z5281 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u102 102),(R (R Z5863 u51 51) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3022 57),(R (R Z7452 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4728 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5449 u51 51),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2125 121),(R (R Z6312 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3434⟩,⟨⟨(R u7 Z337 7),Z4891,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u87 87),(R Z5647 u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u108 Z2487 108),Z6602,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3696⟩,⟨⟨(R Z544 u79 79),(R Z5026 u14 14),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z5747 u38 38) u102 102) u117 117),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2857,(R Z7020 u116 116),Z2857,Z2857⟩,(R Z4064 u14 14)⟩,⟨⟨Z799,(R Z5304 u51 51),Z799,Z799⟩,⟨Z1803,(R (R Z5992 u28 28) u92 92),Z1803,Z1803⟩,⟨(R u108 Z3103 108),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u108 Z3103 108),(R u108 Z3103 108)⟩,Z4477⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4769,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5481 u45 45) u48 48),Z1082,Z1082⟩,⟨(R u108 Z2220 108),(R (R Z6410 u28 28) u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3501⟩,⟨⟨(R u1 Z389 1),(R Z4939 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5684 u45 45),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2576,(R (R Z6682 u104 104) u116 116),Z2576,Z2576⟩,Z3794⟩,⟨⟨Z583,(R (R Z5055 u14 14) u127 127),Z583,Z583⟩,⟨Z1646,(R (R Z5820 u45 45) u48 48),Z1646,Z1646⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7136 u28 28) u92 92),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4224 u45 45)⟩,⟨⟨(R u65 Z845 65),Z5346,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z6068,Z1831,Z1831⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7671 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4532 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4646 u45 45) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,Z5387,Z895,Z895⟩,⟨(R u7 Z1986 7),Z6184,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3335,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4831 u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5593 u51 51),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6500,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3579⟩,⟨⟨Z469,(R Z4979 u14 14),Z469,Z469⟩,⟨(R Z1389 u92 92),(R (R (R Z5717 u38 38) u45 45) u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2662 u116 116),(R (R Z6841 u28 28) u92 92),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3862⟩,⟨⟨(R Z700 u110 110),(R Z5246 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5847 u48 48) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2959 121),(R (R Z7353 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4700 u51 51),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u51 51),(R (R Z5432 u38 38) u102 102),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z2049,(R (R Z6256 u28 28) u92 92),Z2049,Z2049⟩,⟨Z3384,(R Z7806 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4856 u38 38) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),(R (R Z5628 u45 45) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z6560 u28 28) u92 92),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3645⟩,⟨⟨Z503,(R Z5000 u14 14),Z503,Z503⟩,⟨(R u126 Z1546 126),(R (R (R Z5735 u38 38) u48 48) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2813 126),(R (R Z6891 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4002⟩,⟨⟨Z764,(R Z5289 u45 45),Z764,Z764⟩,⟨Z1765,(R (R Z5867 u51 51) u127 127),Z1765,Z1765⟩,⟨(R u121 Z3046 121),Z7513,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4738 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5455 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6348,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3446⟩,⟨⟨(R u7 Z341 7),(R (R Z4897 u51 51) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),(R (R Z5654 u38 38) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2512 57),Z6632,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3750⟩,⟨⟨Z548,(R (R Z5034 u14 14) u45 45),Z548,Z548⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R Z5751 u38 38) u102 102) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R Z7072 u28 28) u92 92),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4097 u14 14)⟩,⟨⟨Z804,(R Z5311 u127 127),Z804,Z804⟩,⟨Z1814,Z6008,Z1814,Z1814⟩,⟨(R u126 Z3197 126),(R Z7610 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4490⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4783 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1103,(R (R Z5487 u45 45) u127 127),Z1103,Z1103⟩,⟨(R u108 Z2225 108),Z6428,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3519⟩,⟨⟨(R u65 Z415 65),(R (R Z4945 u14 14) u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u92 92),(R (R Z5688 u48 48) u51 51),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6712 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3803⟩,⟨⟨(R Z593 u92 92),(R (R Z5197 u38 38) u102 102),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1655 u92 92),(R Z5825 u45 45),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7189,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,Z4248⟩,⟨⟨(R u65 Z853 65),(R Z5356 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R Z6084 u104 104),Z1848,Z1848⟩,⟨(R u126 Z3303 126),(R Z7703 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4544 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4552 u38 38) u102 102) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z871,(R Z5362 u127 127),Z871,Z871⟩,⟨(R (R Z1893 u38 38) u45 45),Z6120,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z3317,(R (R Z7735 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z181 84),Z4797,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,(R Z5498 u127 127),Z1114,Z1114⟩,⟨(R u108 Z2274 108),Z6452,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3546⟩,⟨⟨(R u65 Z427 65),(R (R Z4951 u14 14) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5697 u127 127),Z1341,Z1341⟩,⟨Z2611,Z6758,Z2611,Z2611⟩,Z3824⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5207 u127 127),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u1 Z1663 1),(R (R Z5832 u45 45) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2947 57),(R (R Z7249 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4271 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4660 u48 48) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R (R Z5398 u48 48) u51 51),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1995 7),Z6200,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3352,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z268 u14 14),(R Z4837 u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1145 7),(R (R Z5602 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2336,Z6524,Z2336,Z2336⟩,Z3596⟩,⟨⟨Z483,(R (R Z4987 u14 14) u117 117),Z483,Z483⟩,⟨(R u29 Z1458 29),(R (R (R Z5724 u38 38) u102 102) u127 127),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2678,(R (R Z6847 u28 28) u92 92),Z2678,Z2678⟩,Z3875⟩,⟨⟨(R u7 Z707 7),(R (R Z5259 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u42 Z1726 42),(R Z5855 u51 51),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 Z2964 121),(R Z7418 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4345⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4708 u51 51) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u87 87),(R Z5438 u51 51),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2083,(R Z6276 u104 104),Z2083,Z2083⟩,⟨Z3412,(R Z7832 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z322 71),Z4873,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),(R Z5638 u51 51),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2438,Z6572,Z2438,Z2438⟩,Z3665⟩,⟨⟨Z519,(R (R (R (R Z5007 u14 14) u38 38) u51 51) u102 102),Z519,Z519⟩,⟨Z1559,(R (R Z5740 u38 38) u102 102),Z1559,Z1559⟩,⟨Z2828,Z6973,Z2828,Z2828⟩,Z4042⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5295 u48 48),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1792,Z5956,Z1792,Z1792⟩,⟨(R u121 Z3060 121),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4452 u51 51)⟩⟩,⟨⟨⟨Z87,(R Z4745 u14 14),Z87,Z87⟩,⟨Z1046,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1046,Z1046⟩,⟨Z2207,(R (R Z6364 u28 28) u92 92),Z2207,Z2207⟩,Z3471⟩,⟨⟨(R u71 Z362 71),(R Z4902 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2541 121),Z6652,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3757⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5044 u14 14),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5795 u45 45) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2888,(R (R Z7128 u28 28) u92 92),Z2888,Z2888⟩,(R Z4116 u14 14)⟩,⟨⟨Z811,Z5324,Z811,Z811⟩,⟨Z1819,Z6028,Z1819,Z1819⟩,⟨(R u126 Z3204 126),(R Z7641 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4518 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,(R (R Z5367 u38 38) u102 102),Z884,Z884⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z6132 u28 28) u92 92),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3321,(R (R Z7740 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4802 u38 38) u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1123,(R (R Z5505 u117 117) u127 127),Z1123,Z1123⟩,⟨(R u108 Z2278 108),Z6472,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3563⟩,⟨⟨Z436,(R (R Z4958 u14 14) u45 45),Z436,Z436⟩,⟨(R Z1365 u28 28),(R (R Z5701 u51 51) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2655,(R (R Z6808 u28 28) u92 92),Z2655,Z2655⟩,Z3833⟩,⟨⟨Z680,(R Z5218 u117 117),Z680,Z680⟩,⟨(R u65 Z1689 65),(R (R Z5839 u48 48) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2951 121),(R (R Z7254 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4289⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R Z5407 u127 127),Z910,Z910⟩,⟨(R u71 Z2018 71),Z6224,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3359,(R Z7777 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z290,(R Z4848 u127 127),Z290,Z290⟩,⟨Z1182,(R (R Z5606 u38 38) u102 102),Z1182,Z1182⟩,⟨(R Z2345 u110 110),(R (R Z6538 u28 28) u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3619⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4991 u14 14) u38 38) u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R (R Z5728 u38 38) u45 45) u102 102) u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R Z2691 u20 20) u51 51),(R Z6851 u104 104),(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,Z3883⟩,⟨⟨(R u7 Z716 7),(R (R Z5265 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R (R Z5859 u117 117) u127 127),Z1754,Z1754⟩,⟨Z3018,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3018,Z3018⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4720 u117 117) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),(R Z5442 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2099 57),Z6304,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3427⟩,⟨⟨Z334,(R Z4886 u48 48),Z334,Z334⟩,⟨(R u84 Z1226 84),(R (R Z5643 u51 51) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6592,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3691⟩,⟨⟨(R Z540 u79 79),(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u29 Z1569 29),(R (R (R Z5744 u38 38) u51 51) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2840,(R (R Z6992 u28 28) u92 92),Z2840,Z2840⟩,(R Z4058 u14 14)⟩,⟨⟨Z796,Z5300,Z796,Z796⟩,⟨Z1797,Z5984,Z1797,Z1797⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7589 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4749 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5476 u51 51),Z1076,Z1076⟩,⟨(R u108 Z2216 108),Z6400,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3491⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u93 93),Z5674,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2556 u117 117),(R Z6668 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3780⟩,⟨⟨Z577,(R (R Z5051 u14 14) u117 117),Z577,Z577⟩,⟨Z1635,(R (R Z5810 u51 51) u127 127),Z1635,Z1635⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R (R Z7132 u28 28) u92 92) u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4211 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),Z5343,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z6056,Z1825,Z1825⟩,⟨Z3231,Z7654,Z3231,Z3231⟩,(R (R (R Z4528 u38 38) u48 48) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4636 u45 45) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R (R Z5371 u38 38) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1977,Z6168,Z1977,Z1977⟩,⟨Z3326,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4827 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R Z5590 u45 45),Z1127,Z1127⟩,⟨(R u108 Z2288 108),Z6492,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3570⟩,⟨⟨(R u42 Z456 42),(R (R Z4962 u14 14) u117 117),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1385,Z5705,Z1385,Z1385⟩,⟨Z2659,Z6830,Z2659,Z2659⟩,Z3859⟩,⟨⟨Z689,(R Z5239 u45 45),Z689,Z689⟩,⟨(R u65 Z1698 65),(R (R (R Z5843 u48 48) u51 51) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2956 121),(R Z7263 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4696 u51 51) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z5415,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u71 Z2023 71),Z6244,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,(R Z7796 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4853 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1198,(R Z5624 u127 127),Z1198,Z1198⟩,⟨Z2418,(R (R Z6548 u28 28) u92 92),Z2418,Z2418⟩,Z3635⟩,⟨⟨Z497,(R Z4996 u14 14),Z497,Z497⟩,⟨(R u126 Z1542 126),(R (R (R Z5732 u38 38) u48 48) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6861 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3976 u14 14)⟩,⟨⟨(R u7 Z723 7),(R Z5284 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u106 106),(R (R Z5864 u51 51) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z3030 57),(R (R Z7491 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4732 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5451,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u121 Z2126 121),Z6316,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3437⟩,⟨⟨(R u7 Z338 7),(R Z4893 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5649 u117 117) u127 127),Z1235,Z1235⟩,⟨(R u108 Z2499 108),(R Z6610 u104 104),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3708⟩,⟨⟨(R Z545 u79 79),(R (R Z5028 u14 14) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z5748 u38 38) u102 102) u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7039,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4074 u14 14)⟩,⟨⟨Z800,(R (R Z5306 u51 51) u127 127),Z800,Z800⟩,⟨Z1805,Z5996,Z1805,Z1805⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7594 u28 28) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R Z4482 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4773 u38 38) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R Z5483 u45 45) u51 51),Z1088,Z1088⟩,⟨(R u108 Z2221 108),(R (R Z6412 u28 28) u92 92),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3503⟩,⟨⟨(R u1 Z392 1),(R Z4940 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5685 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6684 u104 104) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3795⟩,⟨⟨(R u108 Z585 108),(R (R Z5056 u14 14) u127 127),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1652,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1652,Z1652⟩,⟨(R Z2926 u116 116),Z7175,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4228 u48 48)⟩,⟨⟨(R u65 Z847 65),(R Z5347 u51 51),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,Z6070,Z1834,Z1834⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7687 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R (R Z4535 u38 38) u51 51) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4648 u45 45) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R Z5391 u45 45),Z897,Z897⟩,⟨(R u7 Z1987 7),Z6188,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3337,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4832,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5597 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R Z2292 u106 106) 108),Z6508,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,Z3589⟩,⟨⟨Z472,(R (R (R Z4980 u14 14) u38 38) u102 102),Z472,Z472⟩,⟨(R Z1390 u92 92),(R (R (R Z5720 u38 38) u51 51) u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2663 u116 116),(R (R Z6842 u28 28) u92 92),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3863⟩,⟨⟨(R Z701 u110 110),(R (R Z5247 u38 38) u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1704 65),(R (R (R Z5849 u48 48) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2960 121),(R (R (R Z7360 u28 28) u92 92) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4326 u38 38) u102 102)⟩⟩,⟨⟨⟨Z35,(R Z4702 u51 51),Z35,Z35⟩,⟨(R u84 Z945 84),Z5434,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6260,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3385,(R (R Z7810 u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4857 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u20 20),(R Z5629 u45 45),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2427 u45 45),(R (R (R Z6562 u28 28) u92 92) u116 116),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3647⟩,⟨⟨Z512,(R (R Z5001 u14 14) u127 127),Z512,Z512⟩,⟨(R Z1547 u93 93),(R (R (R Z5736 u38 38) u48 48) u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u126 Z2816 126),(R (R Z6936 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4006 u38 38) u102 102)⟩,⟨⟨Z775,(R Z5290 u45 45),Z775,Z775⟩,⟨Z1787,(R (R Z5868 u51 51) u127 127),Z1787,Z1787⟩,⟨(R u121 Z3047 121),(R Z7520 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4423⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4739 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1025 29),(R (R (R Z5456 u38 38) u45 45) u102 102),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6352,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3447⟩,⟨⟨(R u7 Z342 7),(R Z4898 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5655 u38 38) u45 45) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2515 57),(R Z6634 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3752⟩,⟨⟨Z551,(R (R (R Z5035 u14 14) u45 45) u127 127),Z551,Z551⟩,⟨Z1606,(R (R (R Z5752 u38 38) u102 102) u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z7085 u28 28) u92 92),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4099 u14 14)⟩,⟨⟨(R Z805 u79 79),(R Z5312 u127 127),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1815,(R Z6010 u104 104),Z1815,Z1815⟩,⟨(R u126 Z3199 126),(R Z7616 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4494 u51 51)⟩⟩,⟨⟨⟨Z163,(R (R Z4788 u38 38) u102 102),Z163,Z163⟩,⟨Z1105,(R Z5488 u48 48),Z1105,Z1105⟩,⟨Z2230,(R Z6432 u104 104),Z2230,Z2230⟩,Z3521⟩,⟨⟨(R u65 Z418 65),(R Z4946 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u92 92),(R Z5690 u48 48),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2596,Z6722,Z2596,Z2596⟩,Z3805⟩,⟨⟨Z599,(R Z5200 u45 45),Z599,Z599⟩,⟨Z1656,(R (R Z5827 u45 45) u127 127),Z1656,Z1656⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7192 u28 28) u92 92),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u65 Z854 65),Z5357,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1853 108),(R Z6094 u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z3304 126),(R Z7716 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R (R Z4545 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4601 u51 51),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R (R Z5364 u38 38) u102 102),Z873,Z873⟩,⟨(R (R Z1895 u38 38) u45 45),Z6124,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z3318,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z183 84),(R Z4798 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1118,(R Z5500 u51 51),Z1118,Z1118⟩,⟨(R u108 Z2275 108),(R (R Z6456 u28 28) u92 92),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3547⟩,⟨⟨(R u65 Z428 65),(R Z4953 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R (R Z5698 u51 51) u117 117),Z1358,Z1358⟩,⟨(R Z2612 u116 116),Z6770,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3827⟩,⟨⟨(R Z650 u93 93),Z5209,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),(R (R (R Z5834 u45 45) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7250 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4272 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4668 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z905 84),(R Z5400 u48 48),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1996 7),Z6208,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,Z7769,Z3353,Z3353⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4841 u45 45),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1146 7),(R (R (R Z5603 u38 38) u51 51) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2339,Z6532,Z2339,Z2339⟩,Z3613⟩,⟨⟨Z487,(R Z4988 u14 14),Z487,Z487⟩,⟨(R u29 Z1461 29),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2680,Z6848,Z2680,Z2680⟩,Z3880⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u42 Z1732 42),(R (R Z5856 u51 51) u127 127),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7444 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4347⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4711 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R Z5439 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6284,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3413,(R (R Z7835 u104 104) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4876 u45 45) u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,(R Z5639 u117 117),Z1223,Z1223⟩,⟨(R Z2449 u79 79),Z6576,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3670⟩,⟨⟨Z522,(R (R (R (R Z5008 u14 14) u38 38) u102 102) u117 117),Z522,Z522⟩,⟨Z1560,(R (R Z5741 u38 38) u102 102),Z1560,Z1560⟩,⟨Z2829,(R Z6980 u116 116),Z2829,Z2829⟩,Z4044⟩,⟨⟨(R Z783 u48 48),(R (R Z5297 u48 48) u127 127),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1793,Z5968,Z1793,Z1793⟩,⟨(R Z3069 u127 127),(R (R Z7568 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨Z88,(R (R Z4746 u14 14) u51 51),Z88,Z88⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5461 u38 38) u102 102),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2210 u44 44),Z6368,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3472⟩,⟨⟨(R u71 Z363 71),(R Z4903 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),(R (R Z5660 u38 38) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2542 121),(R Z6656 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨Z573,(R (R Z5046 u14 14) u127 127),Z573,Z573⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5799 u48 48),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2897,(R (R Z7129 u28 28) u92 92),Z2897,Z2897⟩,Z4204⟩,⟨⟨(R u1 Z814 1),(R Z5326 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,Z6032,Z1821,Z1821⟩,⟨(R u126 Z3206 126),(R (R Z7643 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4520 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4624 u45 45) u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5368 u38 38) u51 51) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6136,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3322,(R (R Z7741 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u84 Z187 84),Z4807,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1124,(R Z5507 u127 127),Z1124,Z1124⟩,⟨(R u108 Z2285 108),(R Z6476 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3564⟩,⟨⟨Z440,(R (R Z4959 u14 14) u48 48),Z440,Z440⟩,⟨Z1378,(R Z5702 u117 117),Z1378,Z1378⟩,⟨Z2656,Z6812,Z2656,Z2656⟩,Z3835⟩,⟨⟨Z681,Z5219,Z681,Z681⟩,⟨(R u65 Z1692 65),(R Z5840 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2953 121),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R (R Z5408 u51 51) u117 117),Z915,Z915⟩,⟨(R u71 Z2019 71),Z6232,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,(R Z7780 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z294,(R (R Z4850 u38 38) u102 102),Z294,Z294⟩,⟨Z1184,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1184,Z1184⟩,⟨(R Z2346 u110 110),(R (R Z6542 u28 28) u92 92),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3620⟩,⟨⟨(R Z491 u106 106),(R Z4993 u14 14),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R Z5729 u38 38) u45 45) u102 102),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2735,(R Z6854 u116 116),Z2735,Z2735⟩,Z3886⟩,⟨⟨(R u7 Z719 7),(R (R Z5266 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5860,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u57 Z3019 57),(R (R Z7450 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5443 u38 38) u102 102),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2121 121),Z6308,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3428⟩,⟨⟨(R u7 Z335 7),(R Z4889 u51 51),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1227 84),(R Z5644 u51 51),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6596 u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3692⟩,⟨⟨(R Z541 u79 79),(R Z5023 u14 14),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1571,(R (R (R Z5745 u38 38) u51 51) u102 102),Z1571,Z1571⟩,⟨(R Z2848 u51 51),(R (R (R Z6999 u28 28) u92 92) u116 116),(R Z2848 u51 51),(R Z2848 u51 51)⟩,(R Z4059 u14 14)⟩,⟨⟨Z797,(R Z5302 u127 127),Z797,Z797⟩,⟨Z1799,Z5988,Z1799,Z1799⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7590 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4470 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4750 u14 14) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5478,Z1077,Z1077⟩,⟨(R u108 Z2217 108),Z6404,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3498⟩,⟨⟨(R Z386 u104 104),(R (R Z4932 u14 14) u51 51),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1288,Z5677,Z1288,Z1288⟩,⟨Z2560,Z6672,Z2560,Z2560⟩,Z3783⟩,⟨⟨(R u108 Z579 108),(R (R (R Z5053 u14 14) u117 117) u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1640,(R Z5815 u127 127),Z1640,Z1640⟩,⟨Z2908,(R (R Z7134 u28 28) u92 92),Z2908,Z2908⟩,(R (R Z4212 u38 38) u102 102)⟩,⟨⟨(R u65 Z840 65),(R Z5344 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,Z6060,Z1828,Z1828⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7658 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4529 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4640 u45 45),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R (R (R Z5372 u38 38) u102 102) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1981 7),Z6172,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3328,(R (R (R Z7752 u28 28) u92 92) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4829,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R Z5591 u48 48),Z1128,Z1128⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R Z6494 u28 28) u92 92),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,Z3572⟩,⟨⟨(R Z461 u14 14),(R Z4963 u14 14),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1386,(R Z5706 u127 127),Z1386,Z1386⟩,⟨(R Z2660 u116 116),(R (R Z6839 u28 28) u92 92),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3860⟩,⟨⟨Z690,(R Z5243 u117 117),Z690,Z690⟩,⟨(R u65 Z1700 65),(R (R Z5844 u48 48) u51 51),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2957 121),Z7294,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4697 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z941 u20 20) u51 51),(R Z5416 u127 127),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R Z2024 u104 104),Z6248,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3380,(R Z7798 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4854 u38 38) u51 51) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1202,(R Z5626 u45 45),Z1202,Z1202⟩,⟨Z2420,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2420,Z2420⟩,Z3642⟩,⟨⟨Z499,(R (R Z4997 u14 14) u51 51),Z499,Z499⟩,⟨(R u126 Z1544 126),(R (R (R (R Z5733 u38 38) u48 48) u51 51) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6867 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3986⟩,⟨⟨(R u7 Z725 7),(R (R Z5285 u45 45) u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5865 u51 51) u117 117) u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u57 Z3031 57),Z7503,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4365 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4734 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5452,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u121 Z2128 121),Z6328,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441⟩,⟨⟨(R u7 Z339 7),(R Z4895 u51 51),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5651 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6622 u116 116),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3713⟩,⟨⟨Z546,(R (R (R Z5029 u14 14) u45 45) u48 48),Z546,Z546⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R Z7043 u28 28) u92 92),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R (R (R Z4080 u14 14) u38 38) u102 102)⟩,⟨⟨Z801,(R Z5307 u117 117),Z801,Z801⟩,⟨Z1808,Z5998,Z1808,Z1808⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4486 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4780 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5484 u45 45) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2222 108),Z6416,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3505⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4941 u14 14) u38 38) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5686 u45 45) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6688 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3799⟩,⟨⟨(R u108 Z587 108),Z5195,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1653 u92 92),(R (R Z5823 u45 45) u51 51),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R Z2927 u104 104) u116 116),Z7179,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,(R Z4236 u51 51)⟩,⟨⟨(R u65 Z849 65),Z5349,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,Z6076,Z1837,Z1837⟩,⟨(R u126 Z3301 126),(R (R Z7688 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R (R (R Z4540 u38 38) u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4649 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R Z5394 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1990 7),Z6192,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3339,(R (R Z7758 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4834 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5599 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R Z2294 u106 106) 108),Z6512,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,Z3591⟩,⟨⟨Z477,(R Z4982 u14 14),Z477,Z477⟩,⟨(R Z1391 u92 92),(R (R (R Z5721 u38 38) u102 102) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2664 u116 116),(R (R (R Z6843 u28 28) u92 92) u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3864⟩,⟨⟨(R Z702 u110 110),(R Z5253 u51 51),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1706,(R (R Z5851 u48 48) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2961 121),Z7367,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4327 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4704 u51 51),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R Z5435 u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2053 u38 38),Z6264,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3386,(R Z7817 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4858 u38 38) u102 102) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1208 u20 20),(R (R Z5631 u45 45) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2428,(R (R (R Z6564 u28 28) u92 92) u116 116),Z2428,Z2428⟩,Z3649⟩,⟨⟨Z514,(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),Z514,Z514⟩,⟨Z1553,(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),Z1553,Z1553⟩,⟨(R (R Z2821 u102 102) u117 117),Z6950,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R (R Z4007 u38 38) u102 102)⟩,⟨⟨(R Z779 u14 14),(R (R Z5291 u45 45) u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1788 u51 51),(R Z5869 u117 117),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u121 Z3048 121),(R (R Z7522 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4426 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4740 u14 14) u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1027,Z1027⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6356,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3449⟩,⟨⟨(R u7 Z343 7),(R Z4899 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R Z5656 u38 38) u48 48) u102 102),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u57 Z2524 57),(R Z6636 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3753⟩,⟨⟨Z557,(R (R (R Z5037 u14 14) u48 48) u51 51),Z557,Z557⟩,⟨Z1614,(R (R Z5789 u45 45) u48 48),Z1614,Z1614⟩,⟨Z2878,(R (R Z7097 u28 28) u92 92),Z2878,Z2878⟩,(R Z4100 u14 14)⟩,⟨⟨(R Z806 u79 79),Z5314,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1816,(R Z6012 u104 104),Z1816,Z1816⟩,⟨(R u126 Z3200 126),(R (R Z7625 u104 104) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4502⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4793,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1106,(R Z5491 u48 48),Z1106,Z1106⟩,⟨Z2233,Z6440,Z2233,Z2233⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R (R Z4947 u14 14) u51 51),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1338 u92 92),(R Z5693 u51 51),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2607 u116 116),(R (R Z6738 u28 28) u92 92),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3806⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z5202,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1657 u92 92),(R (R (R Z5828 u45 45) u51 51) u117 117),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u57 Z2939 57),(R (R Z7217 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4254⟩,⟨⟨(R u65 Z856 65),(R Z5358 u51 51),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1859 108),Z6100,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z3305 126),(R Z7732 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R (R Z4546 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4603 u51 51),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R (R Z5365 u38 38) u45 45) u102 102),Z882,Z882⟩,⟨(R Z1897 u45 45),Z6128,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3319,(R (R Z7738 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z184 84),Z4800,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1119,(R (R Z5502 u51 51) u127 127),Z1119,Z1119⟩,⟨(R u108 Z2276 108),Z6460,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3550⟩,⟨⟨(R u65 Z430 65),(R Z4954 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R Z5699 u51 51),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2651,Z6772,Z2651,Z2651⟩,Z3829⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5211 u38 38) u102 102),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u1 Z1668 1),(R (R Z5836 u45 45) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2949 121),(R (R Z7251 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4674 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R (R Z5402 u48 48) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1997 7),Z6212,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3355,(R Z7771 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z270 u38 38),Z4843,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1148 7),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2342 u110 110),(R (R Z6534 u28 28) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3615⟩,⟨⟨(R Z488 u106 106),(R Z4989 u14 14),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R Z5726 u38 38) u45 45) u102 102),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2683,Z6849,Z2683,Z2683⟩,Z3881⟩,⟨⟨(R u7 Z713 7),(R (R Z5262 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u38 38),(R Z5857 u117 117),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7446 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4350 u51 51)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4712 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),Z5440,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6288 u116 116),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3422,(R (R Z7848 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z329 71),(R Z4881 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,Z5640,Z1224,Z1224⟩,⟨(R (R Z2450 u79 79) u127 127),Z6580,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3689⟩,⟨⟨Z529,(R (R (R Z5009 u14 14) u38 38) u102 102),Z529,Z529⟩,⟨(R u29 Z1566 29),(R (R (R Z5742 u38 38) u102 102) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2834,Z6983,Z2834,Z2834⟩,(R Z4056 u14 14)⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z5298 u51 51),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1794,Z5976,Z1794,Z1794⟩,⟨Z3071,(R (R Z7578 u28 28) u92 92),Z3071,Z3071⟩,Z4460⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4747 u14 14) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5463 u38 38) u102 102) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2212 u44 44),Z6380,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3475⟩,⟨⟨(R u71 Z365 71),(R Z4921 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R (R Z5661 u38 38) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2547 121),Z6664,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨Z574,(R (R Z5048 u14 14) u51 51),Z574,Z574⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5804,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7130 u28 28) u92 92),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4209 u38 38) u102 102)⟩,⟨⟨(R u1 Z817 1),Z5340,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6040,Z1822,Z1822⟩,⟨(R u126 Z3208 126),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R (R Z4524 u38 38) u45 45) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4630 u45 45) u51 51),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5369 u38 38) u102 102) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6144,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3323,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z189,Z4810,Z189,Z189⟩,⟨Z1125,(R Z5508 u127 127),Z1125,Z1125⟩,⟨(R u108 Z2286 108),Z6484,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3566⟩,⟨⟨(R u42 Z450 42),(R Z4960 u14 14),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1379,(R Z5703 u117 117),Z1379,Z1379⟩,⟨Z2657,Z6820,Z2657,Z2657⟩,Z3854⟩,⟨⟨Z683,(R Z5221 u127 127),Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z5841 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2954 121),(R (R Z7256 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4296 u51 51)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5409 u51 51),Z917,Z917⟩,⟨(R u71 Z2021 71),Z6236,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,(R Z7785 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4851 u38 38) u45 45) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1196,(R Z5621 u117 117),Z1196,Z1196⟩,⟨Z2347,(R (R Z6544 u28 28) u92 92),Z2347,Z2347⟩,Z3632⟩,⟨⟨(R Z492 u106 106),(R (R Z4994 u14 14) u45 45),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u126 Z1539 126),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6855,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3915⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5861 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u57 Z3021 57),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4724,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5448,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u121 Z2123 121),(R (R Z6310 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3430⟩,⟨⟨(R u7 Z336 7),(R Z4890 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1228,(R (R Z5646 u51 51) u127 127),Z1228,Z1228⟩,⟨(R u108 Z2486 108),Z6600,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3694⟩,⟨⟨Z543,(R (R Z5024 u14 14) u51 51),Z543,Z543⟩,⟨Z1572,(R (R (R (R Z5746 u38 38) u51 51) u102 102) u127 127),Z1572,Z1572⟩,⟨(R Z2850 u51 51),(R Z7007 u116 116),(R Z2850 u51 51),(R Z2850 u51 51)⟩,(R Z4060 u14 14)⟩,⟨⟨Z798,(R (R Z5303 u51 51) u117 117),Z798,Z798⟩,⟨Z1802,(R (R Z5990 u28 28) u92 92),Z1802,Z1802⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7591 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4472 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4768,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5480 u127 127),Z1079,Z1079⟩,⟨(R u108 Z2219 108),Z6408,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3500⟩,⟨⟨Z387,(R Z4934 u14 14),Z387,Z387⟩,⟨Z1296,(R Z5681 u45 45),Z1296,Z1296⟩,⟨Z2564,(R Z6680 u104 104),Z2564,Z2564⟩,Z3793⟩,⟨⟨(R u108 Z581 108),(R Z5054 u14 14),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1642,(R (R (R Z5819 u45 45) u48 48) u117 117),Z1642,Z1642⟩,⟨Z2913,(R (R (R Z7135 u28 28) u92 92) u116 116),Z2913,Z2913⟩,(R Z4221 u45 45)⟩,⟨⟨(R u65 Z843 65),(R Z5345 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,(R (R Z6064 u28 28) u92 92),Z1830,Z1830⟩,⟨(R (R Z3233 u61 61) u64 64),Z7659,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4531 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4644 u45 45),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z5384,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1984 7),Z6176,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3333,(R (R Z7753 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4830 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5592,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R Z6496 u28 28) u92 92),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,Z3574⟩,⟨⟨Z467,(R (R Z4965 u14 14) u127 127),Z467,Z467⟩,⟨(R Z1388 u92 92),(R Z5707 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2661 u116 116),(R (R Z6840 u28 28) u92 92),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3861⟩,⟨⟨Z692,Z5244,Z692,Z692⟩,⟨(R u65 Z1701 65),(R (R (R Z5846 u48 48) u51 51) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2958 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4698 u51 51),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z942 u20 20) u51 51),Z5431,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z2036,Z6252,Z2036,Z2036⟩,⟨Z3382,(R Z7801 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4855 u38 38) u102 102) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),(R (R Z5627 u45 45) u51 51),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R (R Z6552 u28 28) u92 92) u104 104),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3644⟩,⟨⟨Z500,(R Z4999 u14 14),Z500,Z500⟩,⟨(R u126 Z1545 126),(R (R (R (R Z5734 u38 38) u48 48) u102 102) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2809 126),(R (R Z6876 u104 104) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3990⟩,⟨⟨Z758,(R (R Z5288 u45 45) u117 117),Z758,Z758⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5866 u51 51),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u57 Z3034 57),(R Z7510 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4735 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5453 u127 127),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R Z2131 u106 106),Z6340,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3443⟩,⟨⟨(R u7 Z340 7),(R Z4896 u51 51),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5652 u127 127),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2507,Z6628,Z2507,Z2507⟩,Z3716⟩,⟨⟨Z547,(R (R (R Z5032 u14 14) u45 45) u117 117),Z547,Z547⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5750 u38 38) u102 102),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z7058 u28 28) u92 92),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4088 u14 14)⟩,⟨⟨Z803,(R (R Z5309 u117 117) u127 127),Z803,Z803⟩,⟨Z1813,Z6002,Z1813,Z1813⟩,⟨(R u126 Z3195 126),(R (R Z7596 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4488 u48 48)⟩⟩,⟨⟨⟨Z141,Z4782,Z141,Z141⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5485 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z2224 108),Z6424,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3517⟩,⟨⟨(R u1 Z398 1),(R (R Z4944 u14 14) u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R Z5687 u48 48),Z1322,Z1322⟩,⟨(R (R Z2585 u54 54) u58 58),Z6708,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3800⟩,⟨⟨(R u108 Z590 108),Z5196,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1654 u92 92),(R (R Z5824 u45 45) u117 117),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2928 u104 104),Z7185,(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z5352 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1846 108),(R Z6082 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 Z3302 126),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4541 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4651 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R (R Z5396 u45 45) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1992 7),(R (R Z6194 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3341,(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2332,(R Z6514 u104 104),Z2332,Z2332⟩,Z3593⟩,⟨⟨Z478,(R Z4985 u14 14),Z478,Z478⟩,⟨(R Z1392 u92 92),(R (R Z5722 u38 38) u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2665,(R (R Z6845 u28 28) u92 92),Z2665,Z2665⟩,Z3866⟩,⟨⟨(R Z703 u110 110),Z5255,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1712,(R (R Z5853 u51 51) u117 117),Z1712,Z1712⟩,⟨(R u121 Z2962 121),Z7369,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4706 u51 51) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R Z5436 u48 48),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6268,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3388,(R Z7821 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z318 71),Z4870,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),(R Z5632 u48 48),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2429,(R (R Z6566 u28 28) u92 92),Z2429,Z2429⟩,Z3651⟩,⟨⟨Z515,(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),Z515,Z515⟩,⟨(R u29 Z1554 29),(R (R (R Z5738 u38 38) u51 51) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2825,(R Z6957 u116 116),Z2825,Z2825⟩,Z4014⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5292 u48 48),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1790 u51 51),(R (R Z5870 u117 117) u127 127),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u121 Z3058 121),(R (R Z7524 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4742 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1032 29),(R (R Z5458 u38 38) u102 102),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),Z6360,(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,Z3469⟩,⟨⟨(R u7 Z344 7),(R (R Z4900 u117 117) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5657 u38 38) u102 102),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u57 Z2525 57),Z6644,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3754⟩,⟨⟨(R Z567 u28 28),(R (R Z5039 u14 14) u48 48),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5791 u45 45) u51 51),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2884,(R (R Z7108 u28 28) u92 92),Z2884,Z2884⟩,(R (R Z4104 u14 14) u51 51)⟩,⟨⟨(R Z808 u79 79),(R (R Z5316 u38 38) u102 102),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1817,(R Z6022 u116 116),Z1817,Z1817⟩,⟨(R u126 Z3201 126),(R Z7632 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4506⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4794 u51 51),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1108,(R Z5495 u117 117),Z1108,Z1108⟩,⟨Z2241,(R Z6444 u116 116),Z2241,Z2241⟩,Z3528⟩,⟨⟨(R u65 Z422 65),(R Z4949 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,(R Z5694 u117 117),Z1339,Z1339⟩,⟨(R Z2608 u116 116),(R (R Z6754 u28 28) u92 92),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3818⟩,⟨⟨Z632,(R Z5203 u51 51),Z632,Z632⟩,⟨(R Z1658 u92 92),(R (R Z5829 u45 45) u51 51),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u57 Z2941 57),Z7229,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4266⟩,⟨⟨Z859,Z5360,Z859,Z859⟩,⟨(R (R Z1867 u104 104) u116 116),Z6104,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z3306 126),(R (R Z7733 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4547 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30541 ok30541)
