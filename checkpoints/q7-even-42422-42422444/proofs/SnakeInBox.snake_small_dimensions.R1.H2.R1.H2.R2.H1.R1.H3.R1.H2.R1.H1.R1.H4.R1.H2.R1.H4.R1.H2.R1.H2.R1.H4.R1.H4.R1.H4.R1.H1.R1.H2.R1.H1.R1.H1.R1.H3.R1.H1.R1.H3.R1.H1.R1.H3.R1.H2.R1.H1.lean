import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s38785 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10470088732) (lf 8191327239711350259754) (lf 155653)) (node (lf 10773132750418740527108) (lf 131953475846196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 9150503897146556252218) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16108085478) (lf 1130534361105285182) (lf 16108085478) (lf 16108085478))) (node (node (lf 1155085) (lf 864790093561856052) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 16107044970) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1117004865827717196) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 7674728314962298044424) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 1035945571099918422) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362526773) (lf 9150593961442522431532) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930389) (lf 138000521404464) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 8191210134026410508308) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 7822239228152575868956) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644392003) (lf 7084387493895012302902) (lf 6644392003) (lf 6644392003)) (node (lf 15570862244) (lf 1130507970409906202) (lf 15570862244) (lf 15570862244)) (node (lf 3391829) (lf 7674755346455666966554) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 8560262124484747264048) (lf 1204363)) (node (lf 127005875298467) (lf 12482986042) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 1116994970223198266) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074449) (lf 1130534361910591562) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7527046286980976582794) (lf 963870385144250422) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131954281685136) (lf 7822239236948668891180) (lf 131954281685136) (lf 131954281685136)) (node (lf 990910679573217476) (lf 1008922871206723668) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2048220) (lf 8781623031379431981064) (lf 2048220) (lf 2048220))) (node (node (lf 117110136348821) (lf 1117015860944044039) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584825526706189451290) (lf 9150404814656219037748) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832738461) (lf 1130514566271811592) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 7305658333195195957270) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 864776896402423836) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 864791191127326774) (lf 13758931139) (lf 13758931139)) (node (lf 135805324288199) (lf 1130512369127571492) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440993) (lf 7674701308757696561188) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 14228217940) (lf 8560262132181328658494) (lf 4630683653)) (node (lf 837764100167843978) (lf 117661435084876) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989323) (lf 9150539929242110165056) (lf 6375989323) (lf 6375989323)) (node (lf 13651122103079349665842) (lf 7453160220494521352200) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957261) (lf 1008908580441292858) (lf 5435957261) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 7822284272944942678060) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 1080981565830021206) (lf 119311441748167) (lf 119311441748167)) (node (lf 3285391) (lf 7453250294686092181516) (lf 3285391) (lf 3285391))) (node (node (lf 7896026205551422750854) (lf 116558702215196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 9150449850652492824628) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1130514566540247052) (lf 1843297) (lf 1843297)) (node (lf 3227961) (lf 8560145016600784257046) (lf 3227961) (lf 3227961))) (node (node (lf 15100797085) (lf 1116978477548650524) (lf 15100797085) (lf 15100797085)) (node (lf 126457193447558) (lf 8855392018564662329398) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121098345) (lf 1130534359494672422) (lf 8121098345) (lf 8121098345)) (node (lf 3482023) (lf 7969849215037097885734) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 837764092583575559) (lf 8781623065464292442182) (lf 1122439)) (node (lf 97318390243469) (lf 126458199326806) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 8855473088855513284672) (lf 132506252353681) (lf 132506252353681)) (node (lf 991351) (lf 7453250292487068925960) (lf 991351) (lf 991351))) (node (node (lf 1812111379) (lf 112159514902604) (lf 1812111379) (lf 1812111379)) (node (lf 3691307031) (lf 954857685043019820) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348821) (lf 1117019159478976602) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293453) (lf 7969903243938975268876) (lf 3293453) (lf 3293453))) (node (node (lf 32437673615379) (lf 8486276978811053899804) (lf 32437673615379) (lf 32437673615379)) (node (lf 105565935583414) (lf 8265105214304626065460) (lf 105565935583414) (lf 105565935583414)) (node (lf 6913024067) (lf 1130494776001740822) (lf 6913024067) (lf 6913024067)) (node (lf 3457347) (lf 7674593216869081333786) (lf 3457347) (lf 3457347))) (node (node (lf 2617548835) (lf 11543461932) (lf 2617548835) (lf 2617548835)) (node (lf 7047159877) (lf 1035927976967716918) (lf 7047159877) (lf 7047159877)) (node (lf 13355929156955920744490) (lf 936845487368699952) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3219847) (lf 8191327237512327004198) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 819740903416971292) (lf 8560145030894435418160) (lf 548883)) (node (lf 12148056227) (lf 112162400469046) (lf 12148056227) (lf 12148056227)) (node (lf 112163810721930) (lf 963872580879171642) (lf 112163810721930) (lf 112163810721930)) (node (lf 16108085478) (lf 1130525565414785092) (lf 16108085478) (lf 16108085478))) (node (node (lf 42334217805837) (lf 1035926879402246196) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333678124) (lf 7084360466799689891884) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544308436063486623812) (lf 9150593979034708475980) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466164312) (lf 7453376393276635529224) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10537312403) (lf 1117010364392734806) (lf 10537312403) (lf 10537312403)) (node (lf 171528109342772) (lf 1080958476085968940) (lf 171528109342772) (lf 171528109342772)) (node (lf 1117015867454570708) (lf 138004682154094) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3440925) (lf 7674755343157132083220) (lf 3440925) (lf 3440925))) (node (node (lf 10537361557) (lf 819740901202378780) (lf 10537361557) (lf 10537361557)) (node (lf 14161584323) (lf 837769592289312822) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1130514567479771162) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 8781559990880253329434) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 12080021511) (lf 7674728344649111994430) (lf 1597587)) (node (lf 126456052375686) (lf 131953878499386) (lf 126456052375686) (lf 126456052375686)) (node (lf 121510062301325) (lf 918839883140268096) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507124957392) (lf 1130531063778312272) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 385055) (lf 1008906381418037302) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 8855256905078282829868) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573102740) (lf 1117009263874228308) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7449862207) (lf 6272568601973985820684) (lf 7449862207) (lf 7449862207))) (node (node (lf 10256632915856606773254) (lf 126453166194790) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1126004372998078634) (lf 8486340042399976734772) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338139) (lf 1130531058946473992) (lf 6510338139) (lf 6510338139)) (node (lf 3375405) (lf 8560036930209727168534) (lf 3375405) (lf 3375405))) (node (node (lf 6375858207) (lf 8855301932278463594524) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 7896125297933001785398) (lf 13758931077) (lf 13758931077)) (node (lf 131407143297191) (lf 1130534359360454692) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 8191246171619522560036) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 8560181070686570725444) (lf 13221568645)) (node (lf 33538393350187) (lf 13691076684) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449862223) (lf 963875880487796800) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 6272586614173472079880) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 918839886428602432) (lf 9731940489) (lf 9731940489)) (node (lf 3557072917) (lf 864785693569187884) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 7969786150348663422988) (lf 3482023) (lf 3482023))) (node (node (lf 1237129) (lf 126454307012636) (lf 1237129) (lf 1237129)) (node (lf 35738356244535) (lf 8486421107193269551156) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818512) (lf 1130525561656688652) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391803) (lf 7674737329858134196246) (lf 3391803) (lf 3391803))) (node (node (lf 1286289) (lf 1035913683316555804) (lf 1286289) (lf 1286289)) (node (lf 5973270597) (lf 8486466144289054965814) (lf 5973270597) (lf 5973270597)) (node (lf 16712081641) (lf 1130512369530224682) (lf 16712081641) (lf 16712081641)) (node (lf 3424627) (lf 7453367402570055188518) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122313) (lf 963864887586111532) (lf 8560226109981379395658) (lf 1122313)) (node (lf 95119165653132) (lf 15033172058) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080987069898653840) (lf 8265096220299510841420) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974951) (lf 7453277314084833198088) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 1117004867103031372) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8855392013067104190508) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1035951066711900256) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 8560262104693537964044) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 6715425576528734748700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 1008905279020679220) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 1130512368188047382) (lf 1859779) (lf 1859779)) (node (lf 3293511) (lf 7453250302382673575962) (lf 3293511) (lf 3293511))) (node (node (lf 6644129827) (lf 131952938975276) (lf 6644129827) (lf 6644129827)) (node (lf 5973352457) (lf 9150666024534118629430) (lf 5973352457) (lf 5973352457)) (node (lf 7315742765) (lf 1044931878425788464) (lf 7315742765) (lf 7315742765)) (node (lf 3441021) (lf 7969786166841337839658) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 7969876242132420296752) (lf 1138821)) (node (lf 12148056197) (lf 123157516910646) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 102261695660090) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 1130522267014070342) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95118293082253) (lf 837769590141796359) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 8264952087519248678956) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237843) (lf 1080976068272013388) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712122584) (lf 8560181037701221892104) (lf 16712122584) (lf 16712122584))) (node (node (lf 117108525670547) (lf 126453166162010) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638710399003) (lf 7084369478396991160372) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558297154224275482) (lf 1130488177992351752) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227941) (lf 8560262109091584475156) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230797) (lf 7822257242551085383708) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 8855274924974350483510) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 1130525562596212762) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 8781623041275036631066) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 12214919222) (lf 7674737351848366751806) (lf 872488965)) (node (lf 32438747488291) (lf 117660629778496) (lf 32438747488291) (lf 32438747488291)) (node (lf 990906280989769868) (lf 8855355995265201438784) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132506722107568) (lf 1130534363252768862) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 7896044227642150830124) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 9150593983432754987092) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014103650366) (lf 7010456379322219577356) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 84023517546408279781031942) (lf 136348770959466) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9224227823600260169882) (lf 7527136372163099492404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087583) (lf 1130493675819008012) (lf 6376087583) (lf 6376087583)) (node (lf 3178801) (lf 7305703369191469744150) (lf 3178801) (lf 3178801))) (node (node (lf 1826975) (lf 8486457122796149047324) (lf 1826975) (lf 1826975)) (node (lf 6912860231) (lf 918834386655871030) (lf 6912860231) (lf 6912860231)) (node (lf 8781695141208057757862) (lf 1130511269750145062) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359083) (lf 7010528451209908797478) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074183301) (lf 1106026) (lf 8560226106682844512324) (lf 11074183301)) (node (lf 59926403964941) (lf 14227816532) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965261) (lf 105560230543424) (lf 7583965261) (lf 7583965261)) (node (lf 1859795) (lf 7453223270889304653832) (lf 1859795) (lf 1859795))) (node (node (lf 1187977) (lf 105562445135936) (lf 1187977) (lf 1187977)) (node (lf 12148162708) (lf 7896125292435443646508) (lf 12148162708) (lf 12148162708)) (node (lf 135804116066455) (lf 1117010363385987158) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 8191210129628363997196) (lf 3211529) (lf 3211529))) (node (node (lf 14563844233) (lf 6641602571436743295004) (lf 14563844233) (lf 14563844233)) (node (lf 4228341815) (lf 7896161325630509187124) (lf 4228341815) (lf 4228341815)) (node (lf 15101321433) (lf 1130494775867523092) (lf 15101321433) (lf 15101321433)) (node (lf 3162431) (lf 7969903249436533407766) (lf 3162431) (lf 3162431))) (node (node (lf 15100780689) (lf 9150666010240467468316) (lf 15100780689) (lf 15100780689)) (node (lf 7047094343) (lf 1035927976699183158) (lf 7047094343) (lf 7047094343)) (node (lf 61030211084331) (lf 1130522265135022122) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375481) (lf 7969885243834116915238) (lf 3375481) (lf 3375481)))) (node (node (node (lf 106507) (lf 94567328989228) (lf 8781623070961850581072) (lf 106507)) (node (lf 4228259887) (lf 16643981402) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 963882476483821644) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7305766411889671651336) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1008922874092453972) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 1008900880974168108) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 1117015860944126048) (lf 8120901717) (lf 8120901717)) (node (lf 3227925) (lf 8781343814799604269076) (lf 3227925) (lf 3227925))) (node (node (lf 102815008792731) (lf 7822230220953321111580) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441187619047702576) (lf 1116991671688183860) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638225093) (lf 1130525562327777302) (lf 15638225093) (lf 15638225093)) (node (lf 3195211) (lf 7453277323980437848090) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 105565196386356) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535097922191368) (lf 8265006138411358617658) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1957999) (lf 1130511271360757822) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 8781505956480817807402) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 1035913685262712860) (lf 7969930285327948841008) (lf 1138823)) (node (lf 10847144907794593103878) (lf 136351656640566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124497688531386436) (lf 1035930175990972474) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992464) (lf 1130517869235929162) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112711552966797) (lf 918834388870463542) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995944592) (lf 9150395803058917769260) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510599237829) (lf 8265105231896812109908) (lf 121510599237829) (lf 121510599237829)) (node (lf 958573) (lf 8191291192222633558024) (lf 958573) (lf 958573))) (node (node (lf 12147925125) (lf 136348770959450) (lf 12147925125) (lf 12147925125)) (node (lf 32439015923739) (lf 819754094268170292) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 1130500272620437512) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 7674539171474529533974) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 8855274910680699322396) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118569510) (lf 1130496975964553252) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490139) (lf 7453277329477995986980) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 7674755366246876266558) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 12885770304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 8265096213702441074752) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 7453151213295266594824) (lf 974931) (lf 974931))) (node (node (lf 86871083401350) (lf 918836587893719098) (lf 86871083401350) (lf 86871083401350)) (node (lf 12282388643) (lf 837764095804915756) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1080980466318524500) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 7969732107153134878732) (lf 3219847) (lf 3219847))) (node (node (lf 14429708439) (lf 100066027552796) (lf 14429708439) (lf 14429708439)) (node (lf 4094124061) (lf 8265006135112823734324) (lf 4094124061) (lf 4094124061)) (node (lf 123160269340830) (lf 1130500272888872972) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326257) (lf 7453340372176197894166) (lf 3326257) (lf 3326257))) (node (node (lf 14966579351) (lf 9150548916650155622428) (lf 14966579351) (lf 14966579351)) (node (lf 56630687948871) (lf 954863182601158710) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 1130517866820010022) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 7453277330577507614758) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 16644104312) (lf 8191291226307494019142) (lf 73735)) (node (lf 90673421238059478307602444) (lf 131955623329876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901350691461298487312) (lf 1008911876761583680) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 991349) (lf 7305658325498614562824) (lf 991349) (lf 991349))) (node (node (lf 1712273) (lf 1035933476472012864) (lf 1712273) (lf 1712273)) (node (lf 3691405351) (lf 918828889097732140) (lf 3691405351) (lf 3691405351)) (node (lf 9076770979996205891734) (lf 1080987063388209242) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178765) (lf 7453376395475658784780) (lf 3178765) (lf 3178765))) (node (node (lf 32437673631771) (lf 7527046286976412385308) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405471) (lf 954862084163272756) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272273) (lf 1130525562193559572) (lf 15101272273) (lf 15101272273)) (node (lf 3375425) (lf 7453223280784909303834) (lf 3375425) (lf 3375425))) (node (node (lf 1843393) (lf 105564659515436) (lf 1843393) (lf 1843393)) (node (lf 7047012361) (lf 8486511180285328752694) (lf 7047012361) (lf 7047012361)) (node (lf 58830516477995) (lf 855780694075883568) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473785) (lf 8560199068592405823526) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1155211) (lf 819754097288069172) (lf 8560289168072744091736) (lf 1155211)) (node (lf 7449468971) (lf 136354475212896) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 1008918473160212556) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 8560145008904202862600) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 117656804606038) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161174) (lf 1116987273641672748) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384981) (lf 9150666050922397696102) (lf 14564384981) (lf 14564384981)) (node (lf 3277079) (lf 7453277320681902964756) (lf 3277079) (lf 3277079))) (node (node (lf 837756402579759242) (lf 8855247889082935050268) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4765294659) (lf 9150593965840568942644) (lf 4765294659) (lf 4765294659)) (node (lf 15571108036) (lf 1130494776270176282) (lf 15571108036) (lf 15571108036)) (node (lf 3457357) (lf 7969849208440028119066) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 12080332852) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 9150449853951027707962) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960551) (lf 1130517868430622782) (lf 7449960551) (lf 7449960551)) (node (lf 3473791) (lf 7969903260431649685546) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 8560262121186212380714) (lf 286725)) (node (lf 1315079680977813508) (lf 136351522422836) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 99740291179273090748661770) (lf 8265096210403906191418) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16108085478) (lf 1130512371275055172) (lf 16108085478) (lf 16108085478))) (node (node (lf 24740152582149) (lf 963869285364187188) (lf 24740152582149) (lf 24740152582149)) (node (lf 62126769446957) (lf 16643981418) (lf 62126769446957) (lf 62126769446957)) (node (lf 963886882651390098) (lf 8486511192379956658252) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121147497) (lf 7969876220142187741192) (lf 8121147497) (lf 8121147497))) (node (node (lf 10182836931262867980292) (lf 1035945568885194763) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120623157) (lf 1035922479409578028) (lf 8120623157) (lf 8120623157)) (node (lf 15101272277) (lf 138001460928574) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 7453367392674450538516) (lf 3277083) (lf 3277083))) (node (node (lf 1279055281468424212) (lf 7896026204447548293148) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 97322144410151951708749891) (lf 7527109351664846848054) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 1130511268944838682) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 7969903251635556663322) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 11543085063) (lf 8781623053369664536624) (lf 1335435)) (node (lf 100066766635142) (lf 123157785346106) (lf 100066766635142) (lf 100066766635142)) (node (lf 112713566560397) (lf 9150666026733141884986) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074417) (lf 972891876573773904) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7527046286980775231620) (lf 100064618561590) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 819749696221659180) (lf 1466419) (lf 1466419)) (node (lf 990910679573217428) (lf 1035944469373599828) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986864223) (lf 8560289124092278980616) (lf 7986864223) (lf 7986864223))) (node (node (lf 117110136283269) (lf 1117015861950873696) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276715) (lf 7084387492795500675124) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008927826794610844) (lf 1130517864806744072) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244331) (lf 7453232285785140805654) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 8265006121918684200988) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 8855301946572114755638) (lf 14295802051) (lf 14295802051)) (node (lf 128108608413863) (lf 909817292534661156) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490145) (lf 7453367401470543560740) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 14362402902) (lf 8781695118660283990078) (lf 9463472261)) (node (lf 102266058326154) (lf 13690945612) (lf 102266058326154) (lf 102266058326154)) (node (lf 7449731147) (lf 963875879414054976) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 7674521149379438624776) (lf 2056439) (lf 2056439))) (node (node (lf 3288473609) (lf 102263910383674) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 864785692495446060) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1117010363385856086) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293443) (lf 7969759128750899150860) (lf 3293443) (lf 3293443))) (node (node (lf 1237141) (lf 117658213859356) (lf 1237141) (lf 1237141)) (node (lf 4094074909) (lf 7822338320538517733428) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 936825696159399948) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277113) (lf 8781505945485701529622) (lf 3277113) (lf 3277113))) (node (node (lf 1581215) (lf 8486511165991677591580) (lf 1581215) (lf 1581215)) (node (lf 126458200121478) (lf 9150539923744552026166) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175145191) (lf 1130500274902138922) (lf 16175145191) (lf 16175145191)) (node (lf 3506545) (lf 8191210143922015158310) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1237127) (lf 837764098019508268) (lf 8560289158177139441734) (lf 1237127)) (node (lf 792728653582860428) (lf 14362165334) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131956429430988) (lf 1080969471202246720) (lf 131956429430988) (lf 131956429430988)) (node (lf 8121147495) (lf 8560054936911655288840) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1035940073810214988) (lf 1812127763) (lf 1812127763)) (node (lf 7986405415) (lf 8265096202707324796972) (lf 7986405415) (lf 7986405415)) (node (lf 5973401685) (lf 131948912394330) (lf 5973401685) (lf 5973401685)) (node (lf 3162383) (lf 8560199054298754662412) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 774704904928591900) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935583390) (lf 8486466143189543338036) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181459523) (lf 1130496975025029142) (lf 7181459523) (lf 7181459523)) (node (lf 3211591) (lf 8191102050933888303130) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 123156845821996) (lf 2885984291) (lf 2885984291)) (node (lf 5973254153) (lf 8855473083357955145782) (lf 5973254153) (lf 5973254153)) (node (lf 13355938164155175485482) (lf 1130517867491098672) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375485) (lf 8560262118987189125158) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548899) (lf 837755301926486044) (lf 7305793455477668479024) (lf 548899)) (node (lf 99517413499013) (lf 116560447045686) (lf 99517413499013) (lf 99517413499013)) (node (lf 13691871370) (lf 9150548933142830039098) (lf 13691871370) (lf 13691871370)) (node (lf 1958118) (lf 1130534361507938372) (lf 1958118) (lf 1958118))) (node (node (lf 80999653353768227677749252) (lf 98965375500340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 7527082324569524437036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308436063486623764) (lf 1035940071595622476) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905775456473) (lf 7674737322161552801800) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12147925139) (lf 1117010364661170262) (lf 12147925139) (lf 12147925139)) (node (lf 171531867439156) (lf 1116987273641803820) (lf 171531867439156) (lf 171531867439156)) (node (lf 52232909840411) (lf 1130480481410842632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 7969903248337021779988) (lf 3490077) (lf 3490077))) (node (node (lf 10537361549) (lf 8855256896282189807644) (lf 10537361549) (lf 10537361549)) (node (lf 15235326147) (lf 8264979114614571089974) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 1130517866014703642) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359063) (lf 8560226083593100328986) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 12080701492) (lf 7969876249829001691198) (lf 1597603)) (node (lf 1035927981061849222) (lf 136351925076026) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 8265060184905422045248) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124957360) (lf 1130534362313244752) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 3959840803) (lf 9150404810258172526636) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 8486511196778003169364) (lf 1761367) (lf 1761367)) (node (lf 210014640652382) (lf 7453160222693544607756) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10256777031044682629126) (lf 1080990363735162982) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004372998078618) (lf 837768493851426868) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338135) (lf 1130534357481406472) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 7010528442413815775254) (lf 3391789) (lf 3391789))) (node (node (lf 1302683) (lf 9150449837458353291292) (lf 1302683) (lf 1302683)) (node (lf 14295801989) (lf 918834385582129206) (lf 14295801989) (lf 14295801989)) (node (lf 135805189808295) (lf 1130496976098770982) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 7969903257133114802212) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000375941) (lf 15033524320) (lf 8781541999571487998020) (lf 10000375941)) (node (lf 26941055131661) (lf 131955086458956) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 9150548936441364922432) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 7453178234893030866952) (lf 2056419) (lf 2056419))) (node (node (lf 1187981) (lf 954868683447631936) (lf 1187981) (lf 1187981)) (node (lf 93091568025196665124454420) (lf 8855301941074556616748) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631495) (lf 9150593984532266614870) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 7231979437793722482700) (lf 3514795) (lf 3514795))) (node (node (lf 1777815) (lf 10469851164) (lf 1777815) (lf 1777815)) (node (lf 4362592315) (lf 918833287144243252) (lf 4362592315) (lf 4362592315)) (node (lf 193520556769360) (lf 1130531059214909452) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473723) (lf 7969885235038023893014) (lf 3473723) (lf 3473723))) (node (node (lf 1581213) (lf 8855473069064303984668) (lf 1581213) (lf 1581213)) (node (lf 7047012421) (lf 8855401025763917086774) (lf 7047012421) (lf 7047012421)) (node (lf 136355549880550) (lf 909820591069544490) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473779) (lf 7969876236634862157862) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1188959098322862084) (lf 94567328858156) (lf 8560262138778398425162) (lf 1188959098322862084)) (node (lf 96768634421388) (lf 15435874394) (lf 96768634421388) (lf 96768634421388)) (node (lf 131956429430928) (lf 8486457149184428113996) (lf 131956429430928) (lf 131956429430928)) (node (lf 974935) (lf 7674638242969750470664) (lf 974935) (lf 974935))) (node (node (lf 10403094675) (lf 963886877550231636) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 9150539918246993887276) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901719) (lf 8855473106447699329120) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 8781695091172493295628) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 6862999529118679597084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356260913) (lf 1035926877187555380) (lf 35738356260913) (lf 35738356260913)) (node (lf 1859747) (lf 1130514567211335702) (lf 1859747) (lf 1859747)) (node (lf 3342663) (lf 7969759136447480545306) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 7047094281) (lf 7822284280641524072506) (lf 7047094281) (lf 7047094281)) (node (lf 7584194637) (lf 1130531061630828592) (lf 7584194637) (lf 7584194637)) (node (lf 3473789) (lf 7453340383171314171946) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 963856091224653852) (lf 7674737344151785357360) (lf 1204357)) (node (lf 810742502000967812) (lf 126456051843126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 1080966172667232314) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 1130525565549002822) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552868493) (lf 837769595577647158) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607917) (lf 8486313016404165951532) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 1117004865827848268) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905708339416) (lf 8781541966586139164680) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 117110136283283) (lf 9329000538) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064422427) (lf 7527091336166825705524) (lf 33539064422427) (lf 33539064422427)) (node (lf 1558297154224209946) (lf 1130493675550572552) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309861) (lf 6272586621870053474326) (lf 3309861) (lf 3309861))) (node (node (lf 10537312397) (lf 8264979100320919928860) (lf 10537312397) (lf 10537312397)) (node (lf 14161633475) (lf 9150422830154240180278) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1130531060154433562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391835) (lf 7453232293481722200100) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 12214951990) (lf 7969885257028256448574) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 12885639232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 9150503900445091135552) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958563) (lf 1130534363923857512) (lf 958563) (lf 958563))) (node (node (lf 1302673) (lf 1116992772475125814) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 837764094731173932) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1035944469642133588) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 7453178237092054122508) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 1117024658312331376) (lf 12282159251) (lf 12282159251)) (node (lf 4362575931) (lf 7822284277342989189172) (lf 4362575931) (lf 4362575931)) (node (lf 6376054815) (lf 1130494775330652172) (lf 6376054815) (lf 6376054815)) (node (lf 3211569) (lf 7453277321781414592534) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 963856088204754972) (lf 10671579287) (lf 10671579287)) (node (lf 6912925767) (lf 8855355989767643299894) (lf 6912925767) (lf 6912925767)) (node (lf 9076843046387410583718) (lf 1130512369261789222) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391851) (lf 7453250308979743342630) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 1138794) (lf 8560262135479863541828) (lf 13221666949)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1080969471202115648) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 7674584199774221926408) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1008911876090232839) (lf 11879456905) (lf 11879456905)) (node (lf 99517749035156) (lf 918828888023990316) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061571270) (lf 9150666042126304673878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 8560145011103226118156) (lf 3227913) (lf 3227913))) (node (node (lf 1777801) (lf 6715389547731715719196) (lf 1777801) (lf 1777801)) (node (lf 4228341791) (lf 954862083089530932) (lf 4228341791) (lf 4228341791)) (node (lf 15101321425) (lf 1130496974890811412) (lf 15101321425) (lf 15101321425)) (node (lf 3211583) (lf 7969930271034297679894) (lf 3211583) (lf 3211583))) (node (node (lf 15101075613) (lf 98967589650476) (lf 15101075613) (lf 15101075613)) (node (lf 5436399625) (lf 100062672404534) (lf 5436399625) (lf 5436399625)) (node (lf 59930564976683) (lf 1130525563669954602) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 8191246172719034187814) (lf 3408249) (lf 3408249)))) (node (node (node (lf 221195) (lf 1080958477897957420) (lf 8560289163674697580624) (lf 221195)) (node (lf 7449485359) (lf 126458870415456) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 8265105227498765598796) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 7453340364479616499720) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1035944471588290644) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 1035922479141044268) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120967257) (lf 9150666047623862812768) (lf 8120967257) (lf 8120967257)) (node (lf 3162391) (lf 7453223277486374420500) (lf 3162391) (lf 3162391))) (node (node (lf 102814874558611) (lf 8264952078723155656732) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575601) (lf 8486511179185817124916) (lf 12953575601) (lf 12953575601)) (node (lf 15638225061) (lf 1130531059885998102) (lf 15638225061) (lf 15638225061)) (node (lf 3260747) (lf 7231979445490303877146) (lf 3260747) (lf 3260747))) (node (node (lf 11476983971) (lf 112162266251316) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8486367067296275890234) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 1130512370872401982) (lf 62129856929895) (lf 62129856929895)) (node (lf 3383707) (lf 7453367404769078444074) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 85771235967004) (lf 8191291214212866113584) (lf 1204359)) (node (lf 10847144912192639614982) (lf 105565599039546) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124496039062568972) (lf 8855473085556978401338) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992432) (lf 1130522267282505802) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6346382602072256233604) (lf 954863185621057590) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131954281685164) (lf 6863008545114027376684) (lf 131954281685164) (lf 131954281685164)) (node (lf 121510599237781) (lf 8486466160781729382484) (lf 121510599237781) (lf 121510599237781)) (node (lf 892989) (lf 8560226073697495678984) (lf 892989) (lf 892989))) (node (node (lf 14295408773) (lf 1035951068658057312) (lf 14295408773) (lf 14295408773)) (node (lf 11584834534455804051498) (lf 8264961099116549947444) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101304989) (lf 1130507969201946632) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 8191048005539336503318) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 9150422815860589019164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412128323) (lf 864791190053584950) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608643239) (lf 1130500274499485732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3318163) (lf 7969786163542802956324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 12886040640) (lf 7969903271426765963326) (lf 2483134469)) (node (lf 102815948431523) (lf 131954281152576) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 8486457142587358347328) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 6124994647185017716744) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 963872583899070522) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 8855274919476792344620) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1117009263874359380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 7453232280287582666764) (lf 3227907) (lf 3227907))) (node (node (lf 14429905047) (lf 102265050841116) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 8486367063997741006900) (lf 4362575925) (lf 4362575925)) (node (lf 15034212510) (lf 1130507969470382092) (lf 15034212510) (lf 15034212510)) (node (lf 3424565) (lf 7674701301061115166742) (lf 3424565) (lf 3424565))) (node (node (lf 14966841503) (lf 1008892084881145884) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 8265096208204882935862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 1130522264866586662) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375473) (lf 7305766428382346068006) (lf 3375473) (lf 3375473)))) (node (node (node (lf 188423) (lf 16644137080) (lf 8560226107782356140102) (lf 188423)) (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 8855446067257749012544) (lf 132506252353741) (lf 132506252353741)) (node (lf 958549) (lf 7453232278088559411208) (lf 958549) (lf 958549))) (node (node (lf 14027202705) (lf 105560230330375) (lf 14027202705) (lf 14027202705)) (node (lf 3691405335) (lf 8855355984270085161004) (lf 3691405335) (lf 3691405335)) (node (lf 9076798002144061472918) (lf 1117015860944044122) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195149) (lf 8191246158425383026700) (lf 3195149) (lf 3195149))) (node (node (lf 50029859676187) (lf 7822194192156302082076) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691372703) (lf 8855392017465150701620) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 1130534358286712852) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408193) (lf 6272640667264605274138) (lf 3408193) (lf 3408193))) (node (node (lf 15101075601) (lf 112161729380396) (lf 15101075601) (lf 15101075601)) (node (lf 5973352517) (lf 1008906379203444790) (lf 5973352517) (lf 5973352517)) (node (lf 13355938164705535475786) (lf 1130507971886301232) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506553) (lf 8781559997477323096102) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1269899) (lf 819754097556504628) (lf 8781695132953935151192) (lf 1269899)) (node (lf 4228243495) (lf 15435907174) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1035940071327088716) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 8781505937789120135176) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 117657073041494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 8486511174787770613804) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930391) (lf 1117024657037197418) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293463) (lf 7231979442191768993812) (lf 3293463) (lf 3293463))) (node (node (lf 837755303000948874) (lf 9150395794262824747036) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033730115) (lf 8855473082258443518004) (lf 5033730115) (lf 5033730115)) (node (lf 15571108004) (lf 765696606900404250) (lf 15571108004) (lf 15571108004)) (node (lf 3490125) (lf 8191210137324945391642) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 123157382692916) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 918836584605384762) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960527) (lf 1130522266477199422) (lf 7449960527) (lf 7449960527)) (node (lf 3506559) (lf 8191264189316566958122) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548871) (lf 774704907143184412) (lf 7453340386469849055280) (lf 548871)) (node (lf 99517413499043) (lf 102266795671606) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385855918090) (lf 8486457139288823463994) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16108085478) (lf 1130517868833275972) (lf 16108085478) (lf 16108085478))) (node (node (lf 24740957921293) (lf 98965106933812) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446929) (lf 136355548954736) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 1008918473831350348) (lf 1744981) (lf 1744981)) (node (lf 8121147481) (lf 8560172030501967134728) (lf 8121147481) (lf 8121147481))) (node (node (lf 10182981046450943836164) (lf 1035945571368353878) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8120705079) (lf 8855473077860397006892) (lf 8120705079) (lf 8120705079)) (node (lf 16711885013) (lf 138001863581764) (lf 16711885013) (lf 16711885013)) (node (lf 3293467) (lf 7453376399873705295892) (lf 3293467) (lf 3293467))) (node (node (lf 10478020865789331144716) (lf 8264961085922410414108) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13356277955) (lf 7822257256844736544822) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 1130512368456482842) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 8191264180520473935898) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 11543830572) (lf 7305793463174249873470) (lf 1597579)) (node (lf 126455045701766) (lf 126456320278586) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510062301381) (lf 7822338327135587500096) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507191877809) (lf 1130522267685158992) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253969) (lf 100064886997046) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 972894631594852500) (lf 116555346821204) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986864191) (lf 7453151215494289850380) (lf 7986864191) (lf 7986864191))) (node (node (lf 7822230220957683957892) (lf 1117015860944044043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276699) (lf 7527109350565335220276) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 1130522262853320712) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 7969741119849947774998) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 8486367050803601473564) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 9150449851752004452406) (lf 14295867589) (lf 14295867589)) (node (lf 127008828350631) (lf 1130514568150859812) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 7674737337554715590692) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 14362435670) (lf 7674737355146901635140) (lf 10000343173)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8265105220901695832128) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7969669054559328321544) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 1116994971229945914) (lf 5435957257) (lf 5435957257)) (node (lf 3557187605) (lf 8265006130714777223212) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881943) (lf 8486511197877514797142) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163))) (node (node (lf 10134659209) (lf 10469720092) (lf 10134659209) (lf 10134659209)) (node (lf 4094009373) (lf 918833286070501428) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 1130517865075179532) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309881) (lf 7453367393773962166294) (lf 3309881) (lf 3309881))) (node (node (lf 1843359) (lf 8855446047466539712540) (lf 1843359) (lf 1843359)) (node (lf 1035945575395639430) (lf 963870381855916086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016103) (lf 1130507971483648042) (lf 16712016103) (lf 16712016103)) (node (lf 3359091) (lf 8560145025396877279270) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 864785695783780396) (lf 8781650087062056714310) (lf 1368199)) (node (lf 96768634470564) (lf 131955757547606) (lf 96768634470564) (lf 96768634470564)) (node (lf 123159329734800) (lf 1116998268758081600) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121147479) (lf 7231916385199915925512) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 112159515033676) (lf 3422773267) (lf 3422773267)) (node (lf 7986405399) (lf 8486457131592242069548) (lf 7986405399) (lf 7986405399)) (node (lf 66526426882133) (lf 136347495776346) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 8560226075896518934540) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 8855211860285916020764) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550622) (lf 8855401024664405458996) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181459491) (lf 1130500273559961622) (lf 7181459491) (lf 7181459491)) (node (lf 3227975) (lf 8560036932408750424090) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 7046995977) (lf 1080963973644107830) (lf 7046995977) (lf 7046995977)) (node (lf 7584194667) (lf 1130522265537675312) (lf 7584194667) (lf 7584194667)) (node (lf 3391869) (lf 8560289140584953397286) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776899422322716) (lf 7453367408067613327408) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 117659958689846) (lf 12148121765) (lf 12148121765)) (node (lf 112163810721930) (lf 1008908577555562554) (lf 112163810721930) (lf 112163810721930)) (node (lf 1974385) (lf 1130514570432561222) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 1116991672695062580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191824) (lf 7822230229749414133804) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308434414017740820) (lf 8855473095452583051340) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905708339416) (lf 7969885227341442498568) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14295408787) (lf 123154631229530) (lf 14295408787) (lf 14295408787)) (node (lf 171531867521078) (lf 9150666019036560490540) (lf 171531867521078) (lf 171531867521078)) (node (lf 50033349713947) (lf 1130484879457419272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 7969930269934786052116) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 9150404801462079504412) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 8486340043499488362550) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 1130522264061280282) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424599) (lf 8191327230915257237530) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 12080021515) (lf 8560172060188781084734) (lf 7158066364012550996100)) (node (lf 1400875) (lf 112163071557696) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 8486421113790339317824) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507124760752) (lf 1130534362850115672) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 81605370723245044590002182) (lf 100064887128118) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 7084387488397454164012) (lf 3959840787) (lf 3959840787)) (node (lf 48934106587159) (lf 1008922871877861460) (lf 48934106587159) (lf 48934106587159)) (node (lf 210014640652350) (lf 8191029985643268849676) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10256777044238822162438) (lf 1117019160485757030) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126004372998013082) (lf 8855274923874838855732) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087639) (lf 1130485979237498892) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 7453250300183650320406) (lf 3457325) (lf 3457325))) (node (node (lf 1302679) (lf 8486421093999130017820) (lf 1302679) (lf 1302679)) (node (lf 954875284410613892) (lf 8265060179407863906358) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394310) (lf 1130500274633703462) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506535) (lf 7969930278730879074340) (lf 3506535) (lf 3506535)))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 7969903274725300846660) (lf 11074117765)) (node (lf 59926672416811) (lf 136353133035596) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843434573) (lf 1008911876090445888) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 8781343808202534502408) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 963875882433953856) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 9150449846254446313516) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 8855473100950141190230) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 7453340366678639755276) (lf 3383707) (lf 3383707))) (node (node (lf 1220745) (lf 131951865233436) (lf 1220745) (lf 1220745)) (node (lf 4362592311) (lf 8855355988668131672116) (lf 4362592311) (lf 4362592311)) (node (lf 15101321437) (lf 1130534357749841932) (lf 15101321437) (lf 15101321437)) (node (lf 3506491) (lf 8191246163922941165590) (lf 3506491) (lf 3506491))) (node (node (lf 1843357) (lf 9150620974244193681436) (lf 1843357) (lf 1843357)) (node (lf 4765294601) (lf 9150548930943806783542) (lf 4765294601) (lf 4765294601)) (node (lf 61030211084387) (lf 1130514568553513002) (lf 61030211084387) (lf 61030211084387)) (node (lf 3506547) (lf 7453376409769309945894) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79174032212100) (lf 1008900883859898412) (lf 8191327260602071187536) (lf 79174032212100)) (node (lf 3288719403) (lf 868442) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 954875278302806092) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 8560081958509419560968) (lf 974903) (lf 974903))) (node (node (lf 12013707411) (lf 963886877818667092) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 963864884297777196) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 9150621011627589025888) (lf 6510288981) (lf 6510288981)) (node (lf 3178773) (lf 7453160227091591118868) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957988797898440714) (lf 7084360458003596869660) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362592305) (lf 98963160776756) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 1130517865746268182) (lf 15504007363) (lf 15504007363)) (node (lf 3408201) (lf 8191120065332397817882) (lf 3408201) (lf 3408201))) (node (node (lf 11476967587) (lf 100067638165556) (lf 11476967587) (lf 11476967587)) (node (lf 7047159817) (lf 7896071256936496496698) (lf 7047159817) (lf 7047159817)) (node (lf 7584194605) (lf 1071953476190060592) (lf 7584194605) (lf 7584194605)) (node (lf 3506557) (lf 7969849217236121141290) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 963856091493089308) (lf 7969885249331675054128) (lf 1335429)) (node (lf 1368103) (lf 12214681654) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 1116994970223067194) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856716849) (lf 1130531063107223622) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293049477) (lf 864791193073483830) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833297) (lf 810742498040643628) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330785989) (lf 9150666036628746534988) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712007896) (lf 7674755336560062316552) (lf 16712007896) (lf 16712007896))) (node (node (lf 12147990677) (lf 131950724382810) (lf 12147990677) (lf 12147990677)) (node (lf 34638576115739) (lf 7822239241346715402292) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558295504352788506) (lf 1130494775062216712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162407) (lf 7010456384819777716246) (lf 3162407) (lf 3162407))) (node (node (lf 14832345237) (lf 8486340029205837201436) (lf 14832345237) (lf 14832345237)) (node (lf 15235375299) (lf 7527136373262611120182) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 1130534358689366042) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 7453250307880231714852) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 12483354682) (lf 8560181067388035842110) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 123158187999296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280989720716) (lf 7896161332227578953792) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 958547) (lf 7453115184498247565320) (lf 958547) (lf 958547))) (node (node (lf 1302667) (lf 864793387331960839) (lf 1302667) (lf 1302667)) (node (lf 12148170899) (lf 8264979109117012951084) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 8855473099850629562452) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 8781343810401557757964) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 94568469331996) (lf 14429642899) (lf 14429642899)) (node (lf 4094124085) (lf 7896071253637961613364) (lf 4094124085) (lf 4094124085)) (node (lf 123710025162911) (lf 1130496974353940492) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244337) (lf 8191147084731138834454) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 8265105201110486532124) (lf 12819095707) (lf 12819095707)) (node (lf 47834057990211) (lf 9150503894947532996662) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266164902) (lf 909818392046288934) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441003) (lf 7674611237864660615206) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221798021) (lf 16107233392) (lf 8781623064364780814404) (lf 13221798021)) (node (lf 59926672416805) (lf 126458065109076) (lf 59926672416805) (lf 59926672416805)) (node (lf 7584096337) (lf 1116998268757950528) (lf 7584096337) (lf 7584096337)) (node (lf 1728691) (lf 7969732104954111623176) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 1008911876090232843) (lf 14026940553) (lf 14026940553)) (node (lf 12148048020) (lf 8265060173910305767468) (lf 12148048020) (lf 12148048020)) (node (lf 8191327264458147414166) (lf 1035951066443415642) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260681) (lf 7453367388276404027404) (lf 3260681) (lf 3260681))) (node (node (lf 118757323341960) (lf 6862963500321660567580) (lf 118757323341960) (lf 118757323341960)) (node (lf 96111964126363120197550110) (lf 8265096207105371308084) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305049) (lf 1130500273425743892) (lf 15101305049) (lf 15101305049)) (node (lf 3277119) (lf 8191327228716233981974) (lf 3277119) (lf 3277119))) (node (node (lf 1581201) (lf 100067101294636) (lf 1581201) (lf 1581201)) (node (lf 7047159879) (lf 1080963973643976758) (lf 7047159879) (lf 7047159879)) (node (lf 61030076801099) (lf 1130531061228175402) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424633) (lf 7674755353052736733222) (lf 3424633) (lf 3424633)))) (node (node (node (lf 352267) (lf 1116987274648551468) (lf 8781650092559614853200) (lf 352267)) (node (lf 3154468903) (lf 15033253984) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 8486466156383682871372) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 7674701293364533772296) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 855784546461073558) (lf 94565114265644) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 1080990361923174502) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211543) (lf 7453232284685629177876) (lf 3211543) (lf 3211543))) (node (node (lf 6862900449933387776138) (lf 8486313007608072929308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953567408) (lf 1008905279691817012) (lf 12953567408) (lf 12953567408)) (node (lf 15235326117) (lf 1130534358420930582) (lf 15235326117) (lf 15235326117)) (node (lf 3293515) (lf 7453340374375221149722) (lf 3293515) (lf 3293515))) (node (node (lf 12013854883) (lf 116560312827956) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 864793390150582330) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211051) (lf 909831586185822270) (lf 7584211051) (lf 7584211051)) (node (lf 3408255) (lf 7453376411968333201450) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 1080949681804935196) (lf 8560226095687728234544) (lf 1335431)) (node (lf 10847144912193109417990) (lf 116560715481146) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12249124497688531337228) (lf 9150620990736868098106) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510795824) (lf 1130525565817438282) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7526974222789667537028) (lf 954863185889493046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131953275011216) (lf 7084369473998944649260) (lf 131953275011216) (lf 131953275011216)) (node (lf 119311307415701) (lf 963886875604074580) (lf 119311307415701) (lf 119311307415701)) (node (lf 208914994790460) (lf 8191327221019652587528) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14295670933) (lf 1035951068926492768) (lf 14295670933) (lf 14295670933)) (node (lf 11584834534455804051482) (lf 8486322028001467220020) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832804045) (lf 1130511267736879112) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 7453223278585886048278) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 7527136358968959959068) (lf 1302559) (lf 1302559)) (node (lf 5704884293) (lf 8265006136212335362102) (lf 5704884293) (lf 5704884293)) (node (lf 131407277777095) (lf 1130507971080994852) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375457) (lf 7231979450987862016036) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 13691314252) (lf 8560199081786545356862) (lf 4630618117)) (node (lf 94569476931722) (lf 136352327729216) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 954868681233039424) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 6272568599774962565128) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 102263641817146) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 9150422824656682041388) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 1035945568885227606) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3252619) (lf 8191102043237306908684) (lf 3252619) (lf 3252619))) (node (node (lf 118209782145171) (lf 105563585773596) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 864790091615698996) (lf 4362575917) (lf 4362575917)) (node (lf 123160269340830) (lf 1130512367516958732) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522869) (lf 7969849206241004863510) (lf 3522869) (lf 3522869))) (node (node (lf 1302685) (lf 1035913683048022044) (lf 1302685) (lf 1302685)) (node (lf 127008023044291) (lf 8486457137089800208438) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584161895) (lf 1130525563401519142) (lf 7584161895) (lf 7584161895)) (node (lf 3408241) (lf 7453340380972290916390) (lf 3408241) (lf 3408241)))) (node (node (node (lf 319495) (lf 810742500255236140) (lf 8191327255104513048646) (lf 319495)) (node (lf 97318390292621) (lf 14362034262) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 9150593972437638709312) (lf 123709085556881) (lf 123709085556881)) (node (lf 958517) (lf 7674593206973476683784) (lf 958517) (lf 958517))) (node (node (lf 1204243) (lf 105562445267008) (lf 1204243) (lf 1204243)) (node (lf 4228309031) (lf 9150503889449974857772) (lf 4228309031) (lf 4228309031)) (node (lf 9076798001593970114710) (lf 126450951569498) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 8560181039900245147660) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 7895981168451274506268) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911309471) (lf 9150539922645040398388) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 1130488178931875862) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 7010510430214329516058) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880251736208) (lf 116559775957036) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 7047094341) (lf 8855446061760190873654) (lf 7047094341) (lf 7047094341)) (node (lf 13355938164705535475754) (lf 1130512369932877872) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539321) (lf 7969930279830390702118) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1400971) (lf 837768495797583924) (lf 8781695136252470034526) (lf 1400971)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 112157300310092) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7305793433487435923464) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1008923973335646294) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 1008900881645305900) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272279) (lf 137998105485324) (lf 15101272279) (lf 15101272279)) (node (lf 3162395) (lf 7453340371076686266388) (lf 3162395) (lf 3162395))) (node (node (lf 837756402512576650) (lf 6863008536317934354460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033746499) (lf 1116991671688314932) (lf 5033746499) (lf 5033746499)) (node (lf 127558517031076) (lf 1130496975293464602) (lf 127558517031076) (lf 127558517031076)) (node (lf 3178833) (lf 7453367395972985421850) (lf 3178833) (lf 3178833))) (node (node (lf 8338730055520019054755) (lf 126455917625396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 8486421110491804434490) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927759) (lf 1130525565012131902) (lf 7449927759) (lf 7449927759)) (node (lf 98965106622475) (lf 8560226092389193351210) (lf 98965106622475) (lf 98965106622475)))))) (node (node (node (node (node (lf 286739) (lf 810733703893778460) (lf 7969849220534656024624) (lf 286739)) (node (lf 11611185315) (lf 105565330604086) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 9150539925943575281722) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1966319) (lf 1130522266879852612) (lf 1966319) (lf 1966319))) (node (node (lf 24740957888517) (lf 1008905281906409524) (lf 24740957888517) (lf 24740957888517)) (node (lf 11215908654132681342992) (lf 6862999537914772619308) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 8855446073854818779212) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121032793) (lf 8781532959386884407304) (lf 8121032793) (lf 8121032793))) (node (node (lf 10182981059645083369476) (lf 117657073172566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8120705077) (lf 9150620983040286703660) (lf 8120705077) (lf 8120705077)) (node (lf 16711950553) (lf 138003608412254) (lf 16711950553) (lf 16711950553)) (node (lf 3391773) (lf 7674737328758622568468) (lf 3391773) (lf 3391773))) (node (node (lf 1279055281468375052) (lf 8486322014807327686684) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 13624713411) (lf 7896044233139708969014) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 909811794976522266) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 8560199061995336056858) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 11543863340) (lf 7453367415764194721854) (lf 1335443)) (node (lf 1035927981061849222) (lf 12483117114) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 7896125303430559924288) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789224625) (lf 1130525566220091472) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 385041) (lf 1008906381149601846) (lf 385041) (lf 385041)) (node (lf 3959857203) (lf 819749697295401004) (lf 3959857203) (lf 3959857203)) (node (lf 990909030104334484) (lf 1080980466318393428) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986733119) (lf 5682272791614206427148) (lf 7986733119) (lf 7986733119))) (node (node (lf 1237015) (lf 1117015862219309152) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 8264979113515059462196) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 1130525561388253192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 8191102048734865047574) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 864776897476165660) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 7822338321638029361206) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941383) (lf 1130525563267301412) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408231) (lf 7969885242734605287460) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074084997) (lf 1138778) (lf 7969885260326791331908) (lf 11074084997)) (node (lf 26941055131685) (lf 126457528238156) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 8486466149786613104704) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 8191029983444245594120) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 1116994971498381370) (lf 5436219409) (lf 5436219409)) (node (lf 4094074901) (lf 8486367059599694495788) (lf 4094074901) (lf 4094074901)) (node (lf 135804250415303) (lf 1008923971389489238) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 7674638245168773726220) (lf 3449251) (lf 3449251))) (node (node (lf 14563860629) (lf 123155772080156) (lf 14563860629) (lf 14563860629)) (node (lf 1564735) (lf 8265060178308352278580) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 1130522263121756172) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359035) (lf 7453376400973216923670) (lf 3359035) (lf 3359035))) (node (node (lf 15101075615) (lf 9150593952646429409308) (lf 15101075615) (lf 15101075615)) (node (lf 5436399685) (lf 8265105215404137693238) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803303) (lf 1130511270018580522) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391859) (lf 8781505954281794551846) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 918828891312324652) (lf 8781695123058330501190) (lf 1630343)) (node (lf 96768634470540) (lf 136353804124246) (lf 96768634470540) (lf 96768634470540)) (node (lf 131955422757008) (lf 9150666030031676768320) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147447) (lf 7305703361494888349704) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 1080976070084001868) (lf 5570256915) (lf 5570256915)) (node (lf 34638307680295) (lf 954857686116761644) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288983) (lf 1117024657037197402) (lf 6510288983) (lf 6510288983)) (node (lf 3244303) (lf 8191327223218675843084) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 9150359765465805717532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192414) (lf 9150548929844295155764) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892579) (lf 1130507970141470742) (lf 1892579) (lf 1892579)) (node (lf 3260743) (lf 7010528444612839030810) (lf 3260743) (lf 3260743))) (node (node (lf 3422904355) (lf 11543593004) (lf 3422904355) (lf 3422904355)) (node (lf 7047159889) (lf 1116992771199942710) (lf 7047159889) (lf 7047159889)) (node (lf 7315742797) (lf 1130525564072607792) (lf 7315742797) (lf 7315742797)) (node (lf 3416479) (lf 7453277332776530870314) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 864776899690758172) (lf 7674728336952530599984) (lf 1106053)) (node (lf 11611185285) (lf 12214550582) (lf 11611185285) (lf 11611185285)) (node (lf 13624688778) (lf 1035930175722438714) (lf 13624688778) (lf 13624688778)) (node (lf 62129856946225) (lf 1130517868967493702) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81000834017446539126980612) (lf 1116991672963498036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 810742496966901804) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308436063486509076) (lf 9150621000632472748108) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712122600) (lf 8191246156226359771144) (lf 16712122600) (lf 16712122600))) (node (node (lf 99516339626131) (lf 126452897726554) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 6863008549512073887796) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 1130485978969063432) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195173) (lf 8560226080294565445652) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230805) (lf 7084387479601361141788) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 837769593363054646) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780391) (lf 999883787524096026) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490135) (lf 8560262112390119358490) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 12080734260) (lf 8781532989073698357310) (lf 1089541)) (node (lf 58827831877675) (lf 116561118134336) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 918839884214009920) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1085498367650955440) (lf 1130531064717836382) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1187979) (lf 1080963975456096310) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 7527109346167288709164) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 8855446078252865290324) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014640521278) (lf 6272586616372495335436) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10256777044239291965446) (lf 131950724382826) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1126002723126591642) (lf 9150422829054728552500) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376087631) (lf 1130488178260787212) (lf 6376087631) (lf 6376087631)) (node (lf 3522861) (lf 7674611229068567592982) (lf 3522861) (lf 3522861))) (node (node (lf 1564831) (lf 9150503880653881835548) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 8486421108292781178934) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1130507971215212582) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539303) (lf 8191327236412815376420) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221601413) (lf 15436177510) (lf 7969930296323065118788) (lf 13221601413)) (node (lf 24741897609229) (lf 117661971955796) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 1035933474257322048) (lf 6510223437) (lf 6510223437)) (node (lf 2056371) (lf 7305649318299359805448) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 105562176700480) (lf 14026940557) (lf 14026940557)) (node (lf 12148162724) (lf 7822338316140471222316) (lf 12148162724) (lf 12148162724)) (node (lf 122609976533143) (lf 9150621006130030886998) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 7674701295563557027852) (lf 3178761) (lf 3178761))) (node (node (lf 1777813) (lf 136349911810076) (lf 1777813) (lf 1777813)) (node (lf 34638576148511) (lf 9150503893848021368884) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025179345) (lf 1130485979774369812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 7674755344256643710998) (lf 3522875) (lf 3522875))) (node (node (lf 12953297041) (lf 1116978477548781596) (lf 12953297041) (lf 12953297041)) (node (lf 5973352519) (lf 1008906378532306998) (lf 5973352519) (lf 5973352519)) (node (lf 61030211084363) (lf 1130517867088445482) (lf 61030211084363) (lf 61030211084363)) (node (lf 3252619) (lf 7674737338654227218470) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1138699) (lf 1035922481624170540) (lf 8560262142076933308496) (lf 1138699)) (node (lf 3288719399) (lf 16107044954) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 9150539935839179931724) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7231979435594699227144) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1008922873824018516) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 9150548925446248644652) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 1080987063388291168) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 7453178241490100633620) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 7527082315773431414812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575921) (lf 1080962874132348980) (lf 4362575921) (lf 4362575921)) (node (lf 15504007331) (lf 1130522263792844822) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 8781415875692177211418) (lf 3457353) (lf 3457353))) (node (node (lf 12013838499) (lf 102266661453876) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098593296452) (lf 864793389076840506) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7315497005) (lf 1130534360165761072) (lf 7315497005) (lf 7315497005)) (node (lf 3539325) (lf 8560145027595900534826) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 1008892087766876188) (lf 8191246178216592326704) (lf 1597573)) (node (lf 10846928735012479320070) (lf 131953610063926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 9150593969139103825978) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 1130534361642156102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112710479093893) (lf 864791193341919286) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607889) (lf 8855247897879028072492) (lf 132504104607889) (lf 132504104607889)) (node (lf 117112149942421) (lf 963886874530332756) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056379) (lf 7969930263337716285448) (lf 2056379) (lf 2056379))) (node (node (lf 14295474325) (lf 136348502523994) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 7896026217641687826484) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 1130496974085505032) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 7453178242589612261398) (lf 3211559) (lf 3211559))) (node (node (lf 14832345229) (lf 837755299711893532) (lf 14832345229) (lf 14832345229)) (node (lf 8338874188302428700867) (lf 7822284278442500816950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214755541699262988326) (lf 1130494776941264932) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473755) (lf 7969759141945038684196) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 12483387450) (lf 8781541996272953114686) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 126456722931776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 954868680159297600) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 8559919828922833928200) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 864793392365174842) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 8486340038001930223660) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 9150621005030519259220) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 6272631652368769122316) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 98966515908636) (lf 12282224791) (lf 12282224791)) (node (lf 4094124077) (lf 864790090541957172) (lf 4094124077) (lf 4094124077)) (node (lf 15034212566) (lf 792710508083281932) (lf 15034212566) (lf 15034212566)) (node (lf 3309873) (lf 7305766419586253045782) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 8486466129995403804700) (lf 12819095703) (lf 12819095703)) (node (lf 56630151012419) (lf 7896161326730020814902) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870067985174806694) (lf 1130514568285077542) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 8560054953404329705510) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7231862348606289805445) (lf 16107266160) (lf 7969930297422576746566) (lf 7231862348606289805445)) (node (lf 90673421238059478307651620) (lf 14227947604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7583965201) (lf 8486511185782886891584) (lf 7583965201) (lf 7583965201)) (node (lf 1126035161941164210) (lf 7010510420318724866056) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1450129) (lf 1008911878976176192) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 8486421102795223040044) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 123152416637018) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 7969876222341210996748) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 8486457135990288580660) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305041) (lf 1130507970007253012) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 8560262110191096102934) (lf 3350935) (lf 3350935))) (node (node (lf 1843345) (lf 102266124582956) (lf 1843345) (lf 1843345)) (node (lf 5973270537) (lf 1116992771199811638) (lf 5973270537) (lf 5973270537)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 7969903258232626429990) (lf 3449251) (lf 3449251)))) (node (node (node (lf 614411) (lf 1116987274916986924) (lf 8781695128555888640080) (lf 614411)) (node (lf 4228243499) (lf 131956428636256) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 9150548943038434689100) (lf 6107586627) (lf 6107586627)) (node (lf 16712130775) (lf 7969849198544423469064) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161190) (lf 1080958476085837868) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043093) (lf 1117019159479009382) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 7453250299084138692628) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 810733701947621404) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 8855446060660679245876) (lf 1597507) (lf 1597507)) (node (lf 15637979301) (lf 1130493676758532122) (lf 15637979301) (lf 15637979301)) (node (lf 3391821) (lf 7674701303260138422298) (lf 3391821) (lf 3391821))) (node (node (lf 15235080355) (lf 117659824472116) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 8855301948771138011194) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211047) (lf 1130514569895690302) (lf 7584211047) (lf 7584211047)) (node (lf 3441023) (lf 7674755355251759988778) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597575) (lf 1116978478555529244) (lf 8191327243009885143088) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 117660227125306) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 1080966172667363386) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312604388730732592) (lf 1130531063375659082) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7527046280383705464964) (lf 963870384875814966) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 7527091331768779194412) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510330671253) (lf 9150548947436481200212) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 8560262102494514708488) (lf 2056413) (lf 2056413))) (node (node (lf 99516339626117) (lf 123154631311456) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584834534455803985946) (lf 8855256909476329340980) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832803997) (lf 1130512367248523272) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 7010510428015306260502) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 7822284264148849655836) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 8486367065097252634678) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 1130511269615927332) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 7453340379872779288612) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 14228185172) (lf 7969930293024530235454) (lf 2483200005)) (node (lf 102266125508746) (lf 116561923440716) (lf 102266125508746) (lf 102266125508746)) (node (lf 5302214727) (lf 8855392024062220468288) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 7010438362724686807048) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 102263910252602) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 7527136367765052981292) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215052822) (lf 117654858448982) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260675) (lf 7010528436916257636364) (lf 3260675) (lf 3260675))) (node (node (lf 118209782210711) (lf 112160655638556) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 8855301945472603127860) (lf 4362575901) (lf 4362575901)) (node (lf 14967029918) (lf 909804098395127820) (lf 14967029918) (lf 14967029918)) (node (lf 3178809) (lf 8191210135125922136086) (lf 3178809) (lf 3178809))) (node (node (lf 12953313437) (lf 1080949679992815644) (lf 12953313437) (lf 12953313437)) (node (lf 117661100425350) (lf 954863183674900534) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121032807) (lf 1130531060959739942) (lf 8121032807) (lf 8121032807)) (node (lf 3457393) (lf 7674701309857208188966) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 8560262136579375169606) (lf 581639)) (node (lf 95119232770189) (lf 123159664394326) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579089) (lf 1035933474525855808) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 7969741112153366380552) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 1543675923) (lf 1543675923)) (node (lf 4228309015) (lf 7896161321232462676012) (lf 4228309015) (lf 4228309015)) (node (lf 1777753) (lf 1080990361923141722) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 7674755338759085572108) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 8264916049926136627228) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299327646) (lf 963869282344288308) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181492323) (lf 1130493676490096662) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 7453232287984164061210) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 117659287601196) (lf 1335331) (lf 1335331)) (node (lf 5436383241) (lf 9150593966940080570422) (lf 5436383241) (lf 5436383241)) (node (lf 13355938164705535279146) (lf 1130514568956166192) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3187075) (lf 8191291208715307974694) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1663115) (lf 837768496066019380) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 1080976068271882316) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7453367386077380771848) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122323) (lf 1008923973604081750) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 8855446056262632734764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 137999716098084) (lf 16711885015) (lf 16711885015)) (node (lf 3195163) (lf 7674701299961603538964) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 7084369465202851627036) (lf 1286173) (lf 1286173)) (node (lf 5570650179) (lf 9150666023434607001652) (lf 5570650179) (lf 5570650179)) (node (lf 15168209060) (lf 1130500273828397082) (lf 15168209060) (lf 15168209060)) (node (lf 3375445) (lf 7453376403172240179226) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 12080463924) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 918836585679126586) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449927727) (lf 1130531062570352702) (lf 7449927727) (lf 7449927727)) (node (lf 100064886702087) (lf 8781587021274110623786) (lf 100064886702087) (lf 100064886702087)))))))
set_option maxRecDepth 524288 in
private def p38785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46946f7824b1a9a01e41238da9009a026c0c98d5b013e09b403a80e1234600146ba805b033e468409486f70d7a1b9c056877322ca38848b9ce3121e710dc8c14005a3461b1c8c48dd7234a37bc1258d4d00f2091c6d4804d0136027c0d780050ee638842858e31217e38ac87984c51c5a0f3c2678e16a1e706bc29f40059bde092c6a680051c421dce87e84230842385c70583c71c551b063f086e4800b37bc1258d4d0326356c070841104da01e403a919d1c5618b421b800522e638c487987730d821c0c0b6822f19c6072c1418c50a1e701d4200837d1c2e0734879400582d21bfc38186b90d821b943b980ad000a10028cec411217e109c7188e0b22ca068c8ce51a3a34a1b1c8c491a31bad46960d7869706e60d8a8d1cdef048e092c0618da91a9a34ac02684daa34306bc34b919f85ae0d9a8cec37b02d2100438187b90ee5466e021806ca3331a5c8cbc07b02f11ea6327864300c6019417d87a8a32b06d48ab51938df21ee438d5191825201ac8c7c6f3231b1f7c367518b8fc21bba8c4c697230f01f411f51858842102a56fc0dd01c62b7a8c1d0bf1c55460637d81e5042e45fe362871ca2fb43f426e517b8fea1ece3f387b2a2f31c7405686c50dd545c634b9170a2ef42fc718517583ca085a8b9c697034e068c6ba8d9522e303c40be516f850e45b6056916b8e621f7c3715169818e0a1c39886b50dc602b421b843922a9459e025809aa2cb111422091559c2e43f471047a98d2e02dc1b346c78f521b1c8aa51638c9a190c4f0852d0a52277c4f184fd09ad45768ae806ca2c31a5c8afc0b306cd455634b864f13d627544f0882713ae0c0c4e982d10216045449a817b22a9456e032911183d6088a43ad1110d591ea6321869113c213fc283853713be14b471846c790ea1b1c0a98d2a8d8f1ea4321868f0f520d1c2dc85c90b8a27a44f286c713cd257603281eb04491efe30d86c98d921efa3d4c95d22b627aa363c5e50abe19a435687f10fee1b3436387bb0f5218641e98592a2bb192c02380490afd456e2dc887509be0d1c84fc6610d5a38ce84f868892bb192c2bd857913d638cc2e0895d0c5227a24aec05512ba0154719864f0c96190c1ec8e1700ce43141c285af03d6209c1099151805a042c16848758c9638b443a857b0af238cc02a83e707da38ac4aed0c11a5521d64ae915110ea2c2a861c017160f00ac10948758b7225747168875161a170c58386690abe430c3fb86c70f52164c1eb83cf079234ac7158e0b22b3012486050c3868e1ab243ac95d15f216e41a3864d0c86179443a86190f761b343d887f10d621ab4292852d0c6e2bbc2ed84d70a1606dc09e8adfa2ae365243ac8751c5a112c1e783db07d2114422a8e171c1634ac56e8b0121fa012486f8ab1819201b24aed0c3036e04ec716813322ae365434f86970c9a13ac2788aed15622b7c0af84a3022e25728abc69722a701ec0be50c3a186454a8aac15f1b29430e1788e2d0d0e38cc6ba864d0c86430c26c8e170966277a861c0650c96168c861822503d615fa8a9c64f0c860bea8a8c6430d21443e27984550b82443a8a7c51d094113de27b869083ef07d40fb86568d971b2c3ed514d82760bea8a5c6630b7e1a228a4c15f0305451e33086aea28b04548a051438cde0ecc25c5141855e0b4289fc1bb0a7944ae34e854922561f9289ec6790d2144ee8968546a273439c01647598d9a1d6289bc67709fe1a4289ac66d0d5d44ce08a913185620b42897c545225b1e04895c7e70f3d43a623c84f90a3e045c251473b8d3a43a439d51298562449e08e82d08f931f2432047098e121e0e3eb8782a24b036405c51238b8e448633a868ea23f1dfc3c8c7f30f211a362e3868ca23b035c14c511b8c821e543eb87c8a23312e43bf878b8fe61e2a88bc2970171445628e83a50859444e35591118c321fc43f987baa21f1a24886c54522171f543eb87a0a213196c271846f0911441e0098029075944160f781ed065d440e197910180fa07b411e50ff871a102287ec07f071a103a87dd0fb1d2e0f4474650fba1e23a6c1ea8e8aa1f30a2c87bc71521eb1f7c398432f8d2e0cba879c1b9099e14e23a8c7df0ea143c61f383cf1d211d9e3b390ef8f721be2876c2b1059d43ae0d8853aa1d31f5c3f450e783de07c432b50e580ce0f02871c067077d438603f840ea1bf146421850dd836214e286dc6750d25436621b8458a1af00a41c4838b024a0b3432b50d5a17e4322869c5190869434605880b703b9433e03090cd81a601b226dc06100d9102603f840889ab136c32384d4a197155c35050c99a42142c69350c78a9a1a8285dc07f070e42ea862c06721870e141e050c180c2035403650bf8362154c29d50bd80c20f0285dc41f081142e623f84810caa0b3c85bc211041200b285ac5210d4142ce1fd85e72163143c857c69d0f2242b63f987e2a157179c1fd85dea15317bc12b872d8d3a1cb43e087eaa14f1934852c5190d41428e32a8647036606d417c50a187f6145284fc7d1213b1fcc3f8509b81f205da84cc47b08fa00b284ad095212f17a4540509593d2424e1068a00a12317b4141861ea11f0aa41a483330635423629384750a1d422e2f58418a11342141829087942213a45065085946213a451a5083860a285a840cc4b09ce3172344c6590d1141fe22884551911) (ReplayFast.packedGroup 6 0x2fd28fec05d0d2e45d410b91fd1af91d661a8834b17411d1e3ac8746a4d70d345c75269851e183430052678cd614ac35752659bee110c700526380f61a5c11f5261836a0d9a92fc1df048145c60d99170a3d301ec34b91e8a3ff01ec34b8031006634ec6ab91e981d606340bd51b985520d4418e50c98196459a3f1c7e30d39208e31086068fe31fcc3f8914683b70a04325864303b6001469889e7237217d42d785c313d11ea66be85d71b1114be8648d1083b746240d786430c9e1a5c1b391e905f645c48e5925b06c61ea44eb89e1104e208c30586070172160c30680bb039e076c8ff89350a7614bc0af8d908a63058c2988d90a3d31a5c0d7836306ce46241a382f10c160a042f886430b52167c347925d13d6196433086ad0fea1f9c3c987c723d1497685f86310c0d47a64f389e10d2e275c321864d09ba277c2968dd324ba47a46c8525d88ea057c18c89350c82074c2ec908d13c5496e136826f1b5549661648200a48311142209240a4af0324906519581d6465287cc26f00ba182c30385830c1a43e48fd52558fbe1c7a558c04315611af66e690fd1b911ad602e8273015a1b9c35e87190dc61ad4398869723f645d416b836106d217dc147525380fa1a5c11f8243048a077c8d9525183ca164410f524f80ba45d410e85911b91493605691d922e9492e3e78718a493030c05f8d0aa48f1f3c36952459a4243f468f523780ba48da921c443088e49066db90fd1b6548fe02d80ad23b604c291ec4ab096e14fc6de523b818e02b28d5c7f30e8d31861708be0884301fc87e840b1a7a10847074c5f98be17dc63046b983ca017434b82350e3e1c8435a86b90e621c5c8d58286a47312c465f5237806601aa91ac6970c9e190c0d782fb06cd48ce6db85911c1948c63f086daa2db45b4145522f85ae45d2856cd791b12164487e8d848f8b190434e90ad0f8948b691486aea45719648a392298d3a42b43f846cd8d9a1fc435752279c1e47d471352259a7a47d46a447e98fd21a72911c0cf2443013404d521f836e47d46e981a300ee01748cf80ad018648760a48d16a33f017434b86e70d7a1c648cf821ca43701d402e81e523f6486611a92178e2e48563f08720a3b3476438c521380ba47ea908cdb71a4247ec06190f8a41f1b8c3ef86d8a41b01e4021809aa4171a5c2fa8c18a4131a7c02180450335481e22184471c19481637380aca3ff06dc8b8869706c60d9c1b482d7051e1cc435a86e30e2a02b410e91fea40737543438dd0a403017402f8db2a3ff058c6bc51fd83be090a8fdc1e50431461603c9184a3f30df425b83baa3ef009c12151f5899e14fa8f9c443088e475e6ef90fd1bb9474e2eb837d0a16101a8b8c07b22e1368687e8e129a6336848ce9189000a1a5c6988dc31a6a09cc03880bf035e0d8c1b382d705e2358c8e991f323ae47a48df51d780b6475a8f9c43d0892373c8f1d0bf1ba5474e06e80e3232a35f26cdcd8521fa3622698cd9b000a09e403a8da1233a019434b81af06c60d9c16b82f123c634b48e982471a6247cc3168d450c2a2a041178a28a3e742fc6a48449034e47bc68591f1808e43028f7c05b018602b437186e70d6a1af436786f723d701ac0008128a3a7016c1b4827900ea47ac8e98d4501b2209c05c51ed808e136a8e9c0c7087a474a146c28d015947ae0cf91e91a5d479e023806ca3c7092c032882713ce17d44f491250c59472604582870db61f843994d9b800a09e403a8da1233a019434b864f1a7206bc1b1836705ae0bc46b291eb1bce479c224824f23c6366c6bf81eb22ae46640c48013239147ae6b2805b04f201d485f8de3018210f48f48d7f2382038c8eb51e9839646628f3d1631bcd478e0d3805b01c6479c37b91e30d7a06043738d55015a02f40a68d18a3cf069c8f2c05b0251478e37a86f70d721af437f86e702d202b428580bb1bbe478603f80b8a3af475c05651df8f9e1bda630cc630bf231828eec06500d9476e37b91d98f9e1b9a8ebc6e923ab43bc09451d3815a1854146c6eb051a1b163628736a3a3473c6c881a71ab9473e0cf81a31ae147362eb8a6ca39701cc03a8d7ca3930b4410951c7874215e28e2c0cb0171470e2fc8a92a38335fc0cf8d64a37f35f40cf8d62a2cf01e40c99166a37b1f7c37951bb8f721c0a6d0c0cb00f201948db4d9f9b3e344c1e68da0944b1a5c11785f9144946e64f385f913c9468e2c183ba95bf0e642bf477385ae0da48d44005800a46946f7400595be468c03c8773000a1a5c1408265048600748dbc1af017146ce137805d0d2e02b48b786e706d21af41b08719235f0b5c10b4adf835e2b7a8d5d17506d20b5c1b0518da31a1c528b4d16922de38ac8b2917695bf468c0c58d95235e0b5c8d58d2b00b200141308def04be375c13691b30d6a1bcc38a91751b820bc46ba8adf236b067c09451b3a34600141308def235634ac061825f1bae09b412286970e620a1c1b48362a3631ea405c418b831646628d7c69706cd46b603580331ab546ae8d1804d00c21dcc03651a9850e43dc10b51a78fbe1c528d1c005234346948cec69704ce09ac363c07d0d8d1dce0028697015e02cc1b182910196099c13586c783da090a002d1891bae1b1c8d28def0496353406591891bae46946f786c70496353403c82471b52013404d818b1b2a05fc36391891bae)) (q (ReplayFast.packedGroup 6 0x37cc25b923ea40f481c70b843f1c4106e66fe81b91acd4c4637180aca61f46146fb530da5b609c46e2516ba2d602b2146c1ad05194ace303860b0c96190c95986250b66389c87e84371c394c2e8e58d7d261307948bc4d9b888211146cd516ba2d60a3a983cdeb0b3a3772981c441088a37dc87e8df2a6034c0413e827f1b5d4c066e0827b1c0136866d08e1c9c130f3470452f38a16377a977c24303be0862962c6a91b894b0e2c891faa303175c608428d83620a340d5819d016a016434b8d5d1ac235c4039918125864bcc6b1824300564bbc6ba827d260245e406180bd258a3592980c0b70b0616441e08d68a5df0a340d58d5d036235c46b092c3230201cc0ce80590c16181c2c192f722f209ec9775179a2f20862979c28d036235c49618d61230206ac6ae8073033a016413a92f31aea182c303858304321c743cd86eb015a4bde06180c51aca18946b652f3851a06c46b886a925df48d46b352cb8f361c7410c5181816a1a5c0ef81e50486358a146c64f0c86049c14692ef25e60d1c17482ff25ee4c0498180bd03620ba413d819d00b24b2c6f38d49256a4a7c8c08dd2a597038c174827b016a016434b92cb062e4c1410e82170b06077c30582430d52375a982c19d0e3a1e6c37d81310a5614b497481c7179d4c0e174827b033a4642980c28d25de4bcc17481270c9e190c1a382ff25ee09ec02c80c326024c0c0d88e3100e609ec34b93051ba60c5c5025305833a02d434b8243047e00ac122840f22de110c70e530380b209ec17480c326024bdc03981ab033a02d496586a90d2e45a495b8245047d4c0630586070b06183497ed2fd04394bde13d81ab016a4b9c8fe87150fbe1cc43548d950c0e183497b8d7f01860a3a97bc607035618943118d8b07d6364a965c69725962e22979c1ab25e6360414681270c9e190c97b52ff8bae371297ed0f7051d4bbe09381ab25de4bf491a8d80a5fb049c977828d0c9e190c97992f785fe0b8497b52fb8fce4be63e38640a5ef49bc0ce805925ee085c38e879b0df64a7a97bc0b50d3e1a5c137827504fa376c6e28e0104864ad4303802b1a7618942078df9086237dc97ac41714114bce0939234a5e348d46fe52ef851a049c3278643068e0ba417f92ed8d2e4bae1a58a04a5cf06c46c852cb8d2e14a40e28b8a851b049c0d580b50c9e190c34b864d1af248d40d882ff1b5e36f4146917d0a1636dc87e840f1b66137401584b7048636ac18b8b87869a2e1a8bec34d25950a360d88dbd2482049c91a8daf0c9e190c17f81ab1af201cc0ce80b500b21a5c9738dc10c0e18348be8dab048608fc0158245081e36dc28592e9052636b4061827105194ba634b8b9b06a22fba8bec1b11b7a049c91a8daf035635e432186970c9a0c5c0e18bef0a1614b46db917d17d94b9e0d88dbd024e48d43548daea5c3016497052e5862e0d52971d2470e6949be05a869703be079493752e1806a01aa96fc5830c154b766eb92a71b514b6e13b826d1bb54b6621f84431c2638c496bc5a90c1547a62eb8e1c9aa300c40198d3323d235428d1c27f1bad369616f8df69b3f02d40348da521fa103c1c38d9e845702dc05a8df721fa103c6f9802b06ee12dc8d1822aa5ab0b7c6e252d385be3802968c36905414b3e2cf860aa32301648f5879b0e3a085c0038003232147ae02c86d70df647aa966c44922c947668ec821ca5971a5c1a58b88a593189c14e52c7848a0a62962d2b51a594b0e22084451ad643f46b452c19bb60ba46b252618d2e498295fc0e3033e01d418b82e902ce4a7c8ef8700a57b1d645fa46c1801a02b436086b6a5771bac11992b98f361c9a301c6230c054ade95b8d94a54f07b495352b7862e375a95ac0790d2e097411f52b38c46181a907d20f01594ac6026825f255f07b410952ad8dca02b2955cdc3062e376a954c07d25094a9e34b807d04b60902952c05103d6084a951c0b305314a8692386dca53f038c094529d862e08ca94dc4750a4e144294cc07504654a5e34b824304d14a1634b92848e931f9c3a452958f721c92949c5c50d1d4a46327864305ed4a3e11a808b251b1c9c3cd86e0a51703341308298a21f1984294910ea51301e4066826124414a1e8d28d7ea50b07cc12152838e4e00343cd86c2a50335c43548d74a4ff1a743e987e70fc949f626e814b09a549c631286068d971b2c3c35195a216151a6c6c7f50f271f9c3c941798c9e1a5c4298179147246540d5817d01d6363450a830105a227fa6c6cd8d024e193c32182f90d2e46540d5817906c5465634b8a2702f228e41a58d8110a306bc1b14179a32a05e46c081af10a2214c0ea80b882f3214c34b81ab039605e28cacd8d024e1a5c513864f0c860d1c1a892708fab1f5c3ea4d8d8d2e289c32786431b1a27fc168919524ee0d4450a927b82860be28cacd8d13fe193c16880fd232949e637580aca32b050c8ca52779b0245c46b34d8d85861a5c51388531b1a35740d5818b02fa05e4013801301d6353c1648d5f0426072c51c834b2342359a6c6d1710d3e190c326814b02861a446c684a31506295c18184e5142a04ec53151959aba46546a752758f1e1e943fd47818fce1e02939c11505a149c617c8a14a4df090c6e2526b85f21d661b486970eb249aa87ac71f21ea0a1a936c69724d9307e30a8c1ea43348648ba526d8eb2) (q (ReplayFast.packedGroup 6 0x3882115c28d255206e405e80c503624b640d792f7062e06b497980e3259e029c0d591cb06fa142c7188d490bae08ac6d39289037e4a2a97bcdfd1bf234ec285930ea5e74cec69691851ad94b666e98d351b9e142c8c28dcca59f19340d88643035a0ebc26e81af03720314061828d25521a5c30392f70eaa4b3c979862525564b646f352f38d2e37e4713831725b312dc60452cf8372030c30381b1017a4c74941c6251a72379c8c292f29c530f6471447559b8618946e7422b80b200d40f19283047106e614681ab037208ac6c290fd25ae4caa115c1b9045606ac14692a92396067402c92cf035a06bc0d8932125b202b437287e10dfe1c843b8934925ae4cb40b493450ea94cb69a490fd26964d1c9a180e302de0ce418b83191a0637f46fb85d7080e1014005837f07021a8c9968234a68f35d49a38e00a6974cd46e253499ad237246f9934781c60c5c0b7534582d205ac07183171acd4d0e6b38d6b26834c4c20351e98d5247a2967c1b9045606ac14692a92396067402c81ad035e06c498c932125024b6418b80ad0dca1f8437f87210ee24b3c99b90fd26724cec9a080e302cd4d06997933f8d523872997c3170bae142c2869313046e08e42018d070d4a0d14997533b9ae2142c6b553399c62142c8aa53379c2e1aa470952cf851a06e41158e158c0e4b3c96b86251c2a0fac70753339aea110c6b55331a552372496b931ea6434c8413b82791be64b5c7005321a55237146e492d723454c7e35e84431bad474e8d191d2a5b34c7c9668e1325b24c5a98fc60725ae1894709843b1c1d4c666f98dfd21fa142c6fb52818d7a142c6e941b983724c626cfc5d71bed1d560718d62837306e43aa931f075e0a3495486430c9a06bc0d891651b8a38046cf8d6709ba12dc6fb85d70a1632fa8e9cdc504f238020dcc75526424c7c0d5828d2552472c0ce8059024e06dc0dc8dc51c0209e405686e50fc21dc46cf91d31bed367e3aa80b5081e0f341c38df08eab4c8498f81ab051a4aa48e5819d016e01641a391a3015a1b943f086ff0e421d5498c81ad03624a046cf933102ce4cd400380e101c608cc6a78245266643246af824f1a594cc614692a9062e0f4c6e75281a3964cc40b780e325014cc695b83172649367e0bf81ab051a4aa48e59321033a016498f91a3015a4c640d881ad0eaa1b943f087210dfe08ac0af9335266e4ce499d9331267a09146cf533d816602d434f809b0142005c027840f08594cee9449331a6621aa46a653398102060499886a91ab5367e0d5828d2552472c119823703c636a42eb8d9ea66f1d541eb83d3029e389299ad3251bad4cce327864305f2444298cd31f035602d4995840f079a0e1c6c152d18822102a3aac28d25524c7c3aa93271bad1d5698f9319265606ac14692a923964c840ce8059234602b437287e10e420c5c3aa8233048a4cca3aad31f26324cac18b81ab051a4aa48e59321033a01648d180ad0dd21ee43aa83af045602cc05b81df2552468c3258643044a088c2d682d70c4e4b441aa5333a63e4c64995831703560a3495491cb2642067402c91a3015a1ba43dc8755075e08ac05980b70c96190c14e93330c4e16b2999c22905320b5c1b48354a66335c46ac8d4901c606040b3532f83d2079c996c5ef0f894cae14692a903564ca60bc87a91b29101e2eb8406a64f06c4992c6a91ba5468e13b91a2a63302d41f9840b083e4c62991c3cd1b8d4c6698f9319079a1aa4705531983624c62990d31f088e11140d88e30a63f08ac3038625263b0a3496783d907a638a298dc40f1b9945960d881af1bf908ae1159165035e376a8b2c28d045645948f98def25ae377422281b11bcd459614692a90456370c13b81ab1afe0c5c68091cb033a016434b80ad0dca1f8437f87210ee245946ee90fd1bbe4c4c96b8def0bae304411c823708061a94286800703d2079c2f78167262b0d143e2531384ee0c5c004800b02de0ffc11c516584564594969c3d91bd54596115828d259e37bc0d88d738d52379a115c1ab051a4aa48e5819d016a0164115860b0c0e4b3c2c185a90c1a18c4225916504e206b40d892d3015a1b9c3e7876526260f647178d7323f212dc70f83bb06ee103a989c1ab051a4aa48e58271033a016405686e50fc21bfc6c28e131b9235a418b80e302de45b4285824b08423832969c63125a6384c70a84411c1a42ec1f28e02a5a711141ec8e2ea2cb08ac146860b0b524b3c0d784499bfe0f646f9422b83560a3495491cb033a0164698930d22ca06c46c08d031c0237146fe81ad0892359c05680e30dca08ac3f085d70a161bfc390877102de101c18c83130d46002c1c0837f262608d28b2d315051a4aa4698930d22ca4b4c224c44308914b4e0d881ad051a34c4954930d262a45940d591cb033a016405686e90f721d5435492e71ba635c418b82df06a945960d5828d2552472c0ce8059256e06b40d88d751c62459405686e90f721d549698354a62b01640d5828d1a624aa4986836d26294c6605a8e1d1c1343f42078e13070e3822224c449088e06c46d05317a1fa387298ad2a9239606740d88d811a0638046e28dfd035a4c0c6b380ad01c61b943f086ff0e421dc411585d70a16101c1bf8169001605bc1c0833f0d4608d418c9313849a1f12115c19d260602b437387cf0eca37dc11590fd05ae) (ReplayFast.packedGroup 6 0xb5c17883691bce36f487bc28f21ee45d2991c60b0b0608c470e8437018a01cc02c83d31c264b5c6de82752611056e303860d0462389c062816500e606e402c869700fa4a1411f82431b7a091400e81ed01720a546f3826b04de45b4048815b12754b3e06180bd1a7136c602c8719079a47ec6d84c098a164c8c35e473787be380a35dc3cd1c0908c628581a300e606e402c869704621aec303860b0c1a18942c18c0d269e37dc6e68ddf06c6030c1368369051e1cd439b87cf0f361c6437591fb015a36dc22292d71c191aee0dc869f0c0e182c35d807f0816302420746bb8c16181c11892cf0a16068c0398df70d764694318859f24694b3e28581a300e6181c967932b1b9e0f4c35e52cf83721a5c6fb8e191b9a0d8c062843b00fa4a1411f8db70526494c6ef42318a1605940dc82310c0e18943108c0d259e4d3c98dc1b90c0e1894606869701b24c6c41a80b8a637377c34b931aa59f142c35e8d9f87b23752606c69700fa090c00e8d9e846306e434f823100fe102c20786070c16302600f8387259e02e2118c23104ee302428581a300e6016499d8e19018a10ec05686e70f9e1c64305858307a6383496b8db705d2079410f42318a16068c0398231181a4bc603f801f081d3026285816503721a5c0318c090c0e18946cf92f11b9a377c06c80b9263701e46a082670496218a978c07f2696102a6cfc69700fa08fc12180b903da4d12604c06303721a7c60682771812367a967d31b0869367e28581a300e6016470c80c5087602b437387cf0e32182c2c183d31c1a4b5c8fd8db6981b142c0d1807304624cac60686bc84631a5c6e6807d250a090c0ef92ce82cb058c0b28d9f1ae206e434b82311bfa0d9c1b182d706d24bc48d292a91bce374c061826d23d61e6c39b93538c0e4d46306828e84631a5c18b82311ba6478600e80190485367e8f081b90c0e367c9a7c07f0816103c22f9349803e02e26cfd1e10c0e18846cf850b02ca37dc70f923525ae0f6470651e1a3c201fc205869f081e0e1c21a801f0372181c30580b9263703342e18630a49b091c0ed51e19b3e142c0b2816300e606e434b933b1bee38641b3843b05ae48d48d292a91bbe373413691ee9b3f142c34b831723c2007400c801f04864c6a0b2c1630372016434b806302ca08c46fe836706c60b5c17883691b7a4934303860b0c1a18942c18d9f1bcd49360dc869706ce0b5c02c869f1c4e03149268c091c3949367138073086e4d249268dd2a693389c21b807324a646ce8d28de6846301cc0dc8697062e374c03e9285047e4cac1218dbd1c3a077c0f6827b04624d24713423180b2031421b926a82cb018c0dc80590d2e142c8f0816526320d9c1b182d705e20da411893530c0e182c87e860d0c4a160c6db8ddf1b3f030c13792fc8463018c8f081b90a16058c039869f0462302435dce1908764d3a118c16500c64784285816323664a0421d932b1c31059603191e10a1605940af816300e606e402c83af088a367c9a8844b26a64bdc6fb80bd006201fc205840f08220ddc04686dd0db61f3c3f086bb0dca003411880aca6a7192c321869710460d9c30582f10b654d460b1850b00c647841d784451b3e01cc0b1850b088a4d3c03f840b0d3e103c1c3843500c606e48e2534f8372016434b8df71c3203141b382d705e236dc926c2752499367e03181b91b3e46ca9a6c07f0816181c9a5c45f017146ce03181b90d3e302403986971b9a37dc70c807d250a08fc06282431b6e09140ef91b3234a377a8f0c50b02c601cc0dc8697062e4784940807d250a08fc12181df03da4cac96793498c0e02e43129345819e09aa995c69700fa4c9e121802b081d4b3e02c8e191b6e031421d827b24d7182c91cc58322f1478618b850b03720ebc6068d9f81b208ac8f08dcc981b142c0dc869f051a302603f840b081e0e1c8e28434851b0f4c70c422b8c96190c03e92850c0e182c31085b2837306ac0dc80c3017a03141158d7f1a5e362c8c29271265508ae0dc80c5017a030c1468697035e06c4115842124d64a0c9678c091bfa3874718831723013026967926b037202f4062822b084206bc34b9239182230243548d9e981349ac34b9239051a06e406180c504564a0c0d68d751c564c9c60484b10a5638b42ac8c0ca64f06740d5828d2552472c93581ad035e4b3c0dc80c3018a08ac94193470e021f3c37b8d7501c6016498ec4ab025548e6967828d0372030c062822b250649ac05e8421036206bc0d686430c9a0c5c6b38e011bee175c98e84d7247237ea98ec1af051a06e406180c5259e0c5c05e8d3b1bf24aa495580b30ab2119423584270c4e4c3e6f883e51bfd4b3e14681b90186031411592832552375c0d793271b894a0e30392d71bba1894707526b837202f4062822b084206c40d780c3051a4c649419339267e08ac0d8828d0372030c05e80c525064ce49549281035e4c6418b81ad0c9e190c34b85d7038649ac5fa52838c0e4b5c9418e0e845706c40d781ad0372031405e828d2552190c34b864d075e1374967822b26964c7418b8c1118124cb42eb930f25b14cb671884b71ae94c763268643075e13746fe8d671c0237e469d84b7230a367c65f422ba59e06c40d781b9018a02f406192f7261e4b64285822b1bcd4c3e97986a91a92461471352f39a9a461471552d9a67e)))) (q (q (ReplayFast.packedGroup 6 0x489c6b6526b80b248e270dce1723ea35d20aec1a100e6057267ec05924d50a36298827700e6068402c80ad0dca1f843b887210dfe056c0dc828d03ce14ec201c3d707a6386c2a78e1883cf0c5c13b81a100e61a5c28693130bae100c11c88c3046e10442f7800703c607a40f382450d4a059c0bf834501121f1467e8cff009a028a984d23326114d8e305859f0c614d7e16e9174851b14c418b935f1c424c6c14653618c0e182c31185b2a6bf14c413b80730342016405686e70f9e1d9437287e10e421bfc0ad931307a643ca9aec54f07ae38b2879c1b900b214fc29d84ab07760f5c2c1860b1c56153c716453182b614c487951c587e61af421c90bf1b9d14c603f840f00561a5c12183f30a621af2879c15b21e6471421e844326b742fc70c51c5a1e609fc0d0815b00e606e402c80ad0dce1f3c37b91c525524bdc6e491f5263a358a97bd2a90a6306e429d83d707a614c28e2d0f302b64bbc97b91c4a6af06e402c8db323ea358498ec53f01c64c729a5c583078104be02c92c1025e35929a2d0bf1c1d471603e81b90d2e08fc121801d03da4714135532f800601aa6ddcdbb0a9e36e297bc07d03721a5c121801d25e7035c05c52ef84fe01cc0d08059015a1b9c3e78765037237346d592f31b9247d49778d62a5e706e402c837d0b224b7e1dd84ab0a7d43ce0ad845d1c4243cc6eb807d250a37041a39301034201cc0dc92df1c2e47d46ba92ef8a7e038c17484ab247d4b7e0dc83d707a638b471592dd8a9e14ea8e7c6e30fbe1b3c97092dc88bb11746cfd2a925ae182c6e4859f1b3d11760dc81a1081a302422e8da723ea163c6d58d6323670ba48c84da79a8238346e484370456383a6a0c3af087e10e46e6822b1c313026138827b1b5911760dc840d034201cc02c80ad0dce1f3c3b2871908ba1d542c5d2df0b151d5629f84ab034201cc8fa858f1b5605746b1458f8c0e182c2ce8c0d0c61162e02c86971b66372403e92ee88bb06e429f84ab00b211741be92df077514c66e7854f1ba111761d78dcd04560a32206c53f09560684039864b0c860a04303860b0c4616cc03391f501ae02e403e8dcd1b561d546b1827b086e057607182e9247d056e2068e0902b610347188e1d02ba030c05e8de71a9246946fe92b51ba6175c18b83f98d2e289a173c5b704ab164460c415d82b610347188e1d088605746fe82551ba6175c173934b1b790b9e0ad840d1c6209546e9807302ae1a5c8d28de70d6a14c451342558372016434b807d250a46246de824306ce0d8c122827d03be0b5c1b482170e2a1f7c3988287236505760ad840d1c62110c0398059034209fc05686e50fc21bfc390877102ba4aa46e985d7062e4cbc11c800702cd05760ad840d1c62110c03981a100b209fc05686e50fc21c846de815d1ba6175c18b81e5047105762068dbd02b638c422180730342016413f80ad0a1a05746f382550c2a0b9c713436b8baa1f12173c1b91819095603e827f015a1b9c3e787190dc61f7c3988d070d2e0a3c8b6836b048a09040ef81ed22f2085c6d3858f0b160b9c12a87c482bb01f437287e10d6e1b8c3ef86d9081a01cc02c8697256a08fc1218d49048a077c01891cf01160fe40ae800c881b056c6a08c09081a117497980bd018a4d2c97b52f39812056c6a0840d08ba380413c807f259a068c0398059015a1b8c3ef86d925e634c46ed931907a636c497b52f382b630246a0845d03724d549b092d1a34a37e222ec1a300e6117405e80c50d524bca22ec45d0d524b3413b8059015a1b8c3ef86d921fa385c6f783d300fe4bcc6d8c24b25a2473a22ec6a926ad10366a0840d08ba030c05e80c525ee46949a2445d9812056c2068e0104f2350487e92cd034601cc02c80ad0dce1f3c9ad935f0e3209e403f81b90a520f4c9ae90bb269e102c207801f017236c422e85f90bee33ba9afce011be636cc35a8ddca6b7056c9668073034630242068e0104f2016405686e70f9e1c646a090fd03724d549ad935ea6c343f49ad535fa6ba383a9adc3d326b54d5603f9354a6bb09e40dc80590d2e36e46fc81e50b220d9c16b821ea6b746946f9440d82b6350460481a300e60c5c354840ca6b30e1c0668434881b103405e80c525e510366e081e504ee43f403f92cd00b202b437287e10e4208cc9ab8def2646092c1c38d4d084610329abd0fd1c2e01fc0dc83d31c564d5606d9349a692103a604cc0926563502700c0051c0130266a0807f081e0e1c6045345a59e46146f153239c2e0f3470551cf8062023a6a0c15b0a1638846a08dcd04f24b340d1807300b2473c05680c31bbe469499151cf82b6142c7108d41239e37326a0c15b0a16388496681a300e64d1406180bd1bbe4ad46a053238d5237da8e7c6e70f9e1c6499191cf1bee4d2e8d28d30a64709e40dc86971b6e1aa46fb836705ae4c8a9a2c0590d2e01f494282431b6e007401581df04fa45e42c183c124654c8e02c9174a39f1aa4710423185ba36da0adc23102b6382603f8e0882cb01fc207801f2699056e0ad82311c3a059403981b90d2e181c31286211bce30347178dd32646473c03180d9106e02e2991c26d0186182c2c1805907b2384c96b8dbd03ca47ec8bc871907fa1f3c391823882b708c470e8e27086e03140dc80590d2e181c306815b1ba64c8c05481a1239e37f41b38363234a) (ReplayFast.packedGroup 6 0x7949898401117e05ac1198411011205fc12280a11a991636980815b0372192c32186970b6e4cdc2c68591121e337460783170d5217d46e9937919bd163637287e10e421bfc0d0815b00e61a5c7188d09239e0c5c0f28c1102d605bc1198c0f0d4e039c07283450bd216343e24e05837214c430380670c4a4de46dc8dcf04f633f60f28cfc8ed70794608816b02de08cc2e985d90d4e039c072931487eb0fd43b58439087a10dc70291548ed70fd43b580730372016429f8e0509564c041e9936aa6e30f4c6f953478fc21dc21fac76b02b606e41fa8439087a10dc206915487eb06843b5815b00e606e402c853f0956103498080ad0dca1b9c3f087cf0dfe1c843b886f707a60fd470d935700ce43f48fa815d26864bbc99fc0d7098b01f405c43f5837214fc25583d31b6605746b484c507e948e603f840a881b1a5c298806721fa4bcc2068dbf862e22fa3b5c15b00e601641e993071b7e37f46d78df30346019c87e8df70ed64c0470080ad0dca1f843b8934f06ee002c91c83c08ed7181c311876aa60f10ec21b8da09b7f0f4c6df9301266e1ce487e80730342016405686e50fc21dc40ad83e926e24c1c99f81a100e6056c37287e10dfe4d1c0a58e2ca60f1b943f0877102b601cc98391cea6e3019c03981a100b202b437387cf0e320ddc00583c10b060b7410f4dbf837214c4303860b00ce43f4311858326f24dc46df81a102b601cc0dc80590d2e09ec05686e50fc21dc41f58e1f1baa100420b83171a9622fc06680b8a6e34dc46dfc3eb1b7d4de634b807d047e4dd614a80b8a6e3002c0d0807300b209ec8bc534f880e10046e28417256a34ea99fc407267d4c1e3548e1d1ba6100495a84171a911ce66de86a91b811ad66d592b51a65079e69d92b51b89056e0ad81e70d6a030c0629373234a4d6a35ac15b0d6a4de49a787571a611ad6983873902b614949b8937526f242fc03981b91b72378c707936521fa067c70c84430d6a494c6e75379a60e056c0f392d0a6eb4dc42f8873903ce37cc9ba90fd24c94dc6983873902b6079c70092d1269e42fc6dc8de304de4bf29a7c15b03ce4dcc983c73903ce4c1c9bc8e01087a4d3c6988ddb04e64dc29a7d1a5269d4de622592d70c0e182c6f9859f234a18c2983c73902b606e40f393071c0210f49ba91a526de47d491a537782c628a29b7c44b0c5a192c321936f1bb94dd698093718e72056c0dc853f0956079c039805926d737cc8fa8d6701c6067c8edc0ad23b604aa983c44b0e72079c702936b0c0e182c31885b90b3a4c1c1378db2a6d7079c702844b0e724d3c97ec1b900b21a5c1b183670c0e182c1b482d70c1a18c42c185b90b3a4c1c97e8db2a69f1ce40ad81b90a7e079c6f984c307d237ea702c6070c4646943b5c3eb1bfd1ce60ad81e726e20f4c39c876b1a624dca3b5c15b0eaf4dac305473987a64dc40f3815b00e6016439c8e01088e36ec14687650f9e1b9c0568163217e190c1d7864b0b6e36e4316859105cd1ce61e99371075e056c0dc853b0eae1ce421f83cd080601fc20783870c0e4d3c70247578c96190c303860b0b6618846dc826f1bc51ce61e99371075e056c0dc853f095614ec0f380590c96190c34b83d726ea0d8c303860b06d218342c185b30c424ddc6f183bb0ed60a3c3ab8738a6ef0ddc1be90e11c314dd66fc854f1bf54dce85f8df8a6e3079c0ad83d325a342fc9684dbb837214ec6dd837706fa43842014dbb888e06e429f84ab0a7601641dd83d70b2236ea9b7c6150b6e4d8653e85f91501306e2db859114f617d453e42e78d2e482c60d428d84e609f46d641e782b606e40f380c3017a03149ad936100f20a3485f82e6a6db0ba42eb8b8e85cf383c03392f2851b056c0f380bd018a4d8403c80c326b64c7418b80bb037214ec9b182e70816108c146536380ca02e29b0d0bf1a890b9e1d78531217e386471585d705cd4d6e85f8de2a63b42fc86ccd45256a373a701cdd7256a3532298c64b0c864d821fcc5d707f10b9e1d7864b0c861a5c1738db883cf079c2988e029c23112c21e8e0722a9380e03f815b081e0e1c87e8e0307be4d12298c53102b6079c21c86ba9c0f4d8c30346bb80fe103c1c390bf0d752ffe1eb83cd1c0d14c60ad81b903ce14ec03f840f070e102c20890fd0a6209dc0d0807300b202b437187df0db20a34701803717ea37741ef84210496023a5fac07f081e0e1c00f840b26aa02e406690d287eb0fa4708428d87a60f5c1e68e070a9e38120f3c5310342056c0dc81e7051a0fd470691f517ea4b5c710843d26b52fd66b58277236636da1fac15b0a62079c14681b90a760c5c34b8443086e0fd41fe8bff17ea460c941828121b12fd60dc853b068e06e432786430d2e4d148fa82ff0eb207645fa50d98c0e182c22d8e0f0b3a18c2146c43f08724d6a0f3c53104ee06840ad80730372016405686e50dce1f843e786ff0e421dc437b828d21b2079c70691f5263a35aa86cc28d0a6209dc03981a100b202b437387cf0dee056c0dc853f0956386c70a935721b2057470691f51ad538563058e1526d7167c92e4e1b837214fc25580591c364da6071812aa1b3056c0dc853b0a8214fc255853104ee01cc0d08059015a1b9c3e786f70dca1f8439086e30fbe1df418b852526ae079411c83fb02ba386c93586010c1a43649b3d0bf26cb)) (q (ReplayFast.packedGroup 6 0x1f3c37f87210dee0fd46ee91d70b1e04bc6e192ab0ed6379a1fac37f1bb606840728de302b601cc1d7822b255605bc1eb80e101c637946aa81471ac903961bf815b0372193c3218697089603940558439087a10dc98391551c224bf426490fd23ea37dc6db83f508b9132621c84371c1a01fc20783870e6d0fd617f8d6b01cf0c5c1748b8881cb112c1bf815b01ca18b4073800517ea0f4c1bf80e501ce34c4002936f051a112c316807302ae06e402c8dad07ea02b40d191c123ea379a1fac1b900b21a5c37286e70fc21f3c3b8871907ea370c03e824306ce077c8d743f5a1fa377c0ad80730bae10142288ce281cf112c1bf80e50c5a0f4c0ad80730372016434b83f501ce4aa48e98cff034202b437387cf0dee132430a86a91826381418b8e130a7d132607280e72552474c039805902b60f4c225837f0c5a0fd467f81a1015a1b943f087710e421bfc0ab86970bb1039e1fa844b06fe039431683d302b606e42c584c90342067c0738bfe8993039498083f508960dfc31683d302b601cc02c8697099238046d78cff0c2a385403e858322da45e4682c24524bd1326072930100e6016405686e30fbe1cc41fa844b06fe18b40ad869709921854609834b051d1326072930102b60f4c225837f0c5a0fd42c580671b820fa41ef8e2d1c160e141df84ab099205746ba4cff9c0237cc6e2861521fa460a67ec6a91b791f1e0398059015a1b9c3e7871902b645bc10b82d722f917668aa8dd7256e4c4c60984510801162e32586431c2e16dc70a43f588960dfc072862d07a6056c03980591bb637746f79181034209fc03e9285015a36b437387cf0dee0f066b9812f837214fc26784ab025d03961e9844b06fe0394703837f078206e497e925b04de163c6d943c1837237742c792d725fa0fd46e140e588960dfc70383d3037203940d0819f17fe37cc073d1f51acd03961e9844b0bb20dfc03981b901ca37cc6d7858f04de33f46e240e588960f4c2ec85f106fe056c03980590d2e09c405686e50fc21bfc39086070c6216e41e08317182205bc1ef800701ce039411982470b16303c2af86690b261e9c3f387c70c8233fc2bb8d048b1716749358db287830dfc22586070c6201cc02c83d30bb209c405686e70f9e1c642c58dc900ce16741ef83c1070a371a2c5c1b90b1e162a8f4c3eb1ba917662f8837f02b601cc0dc80590d2e376c6ee8d01034243f42c78ddf25ae370c9558dad18120794608926b015a17643008c0f0dca18c433487e10b72164c37f87a702de1f9c07380e525f147662fa8cdc9c2b185470a51cf9bb635cc6f751839bee175c67151818d2e4aac6f78c1121e717d46094e1b9bce12dc6b24e1599c617e466f4bf58c2a29ba201cddb0d5237ba146d301051a00121fac2751b590dfe0ad81b905020fd4032837f08062fd49989283259a385470084430d4e036c05c85fb122538560ad81b90d2e386a5fac403075e10fc22286a726aa49c490346a79c4e38645fa853a880710e421e8437260e455429d92d717ea38321bfc37f080606848d292d117fd100e8d2840306fe0fd495480650502056c03981b900b24a0c99080ad0dce1f3c37b86a71c2a460487946a79bf2380406d93550d4d460634b9182a1e74b146eb4e298d523812201d1a50805340e05693470dc9100e1bf83f52552056c03981b900b238a48e980ad0dca1b9c3f087cf0ee21d948c08d031c1214ec5fa92f708060df41c090f29a0701cc02c83f525520dfc71491d3015a01940ad81b90d2e340c8c1c317117e1aa405c80db1c5538a630392710c4638a28c0cdc51bf238049aa83811bed340e35491ce86ff06e41bf81a1033e46945ff8d670a7e133c9b8437fa34a0fd4032815b00e606e402c83d3264202b437387cf0dee0dfc6818e151c0237cc87e92f30b1a37da70ad2a900ca056c0dc86971c0a14fc70d8e13895601646e484cf26d2358a702c6971c26374c71890fd062e460470e4d03a5ae3854709437f80e601641fa83d3264202b437287e10ee24aa40ad8697230638146818dc51c0237cc87e837f1bed460e1fa92a900ca056c0dc869725ae37cc6e48e1b862e22fc9794e0982b601cc7188dd31c120e0470e4e0587ea4aa4032815b02ae06e434b80d7017222fc35492b6882b105c470438186fa101a1bfc5d7269e3044202837f07020c6418986a3082a1f125ffc1a1034637f21fad1a507e91ce68ec80ac8a9f09d48ba440da6e637f21fac3f5081a37e406d815b037249c4700854f1be6019c87e86a79bee02e42c6c07d25fe244a2a7ce011b5e192c32183af0b2216dc4878911017110361fa815b0372193c321858d0d4e10342a7934521fa47d417f93332306490c17485fb17a5153e0dc853b075e111c9038e2b2176153c5ff46a78d4e4b34718844708864c5c99b46a78a62181c87e86251c4e110470c458d83420fd40ad8073037201642c6840d260202b437387cf0eca1bdc3538dbb26ae16341fa81a100e601640dc815b081a4c0405686e70f9e1d9437b86a71b7614fc255852502ba4d9a353c1b90a7638ac9ae8e1a8b1b06841fa80731c0a1ce40d0807300b20fd47029301015a056c34b858d075e43f43539315062e47a4608531580ce06e4684c6a91c4e374c06d84c48d4f06840398059015a1b943f087710e421bfc0ad86971c56473c8aa80db062e) (q (ReplayFast.packedGroup 6 0x193c32186971bf2381c18b8db9080e383c87e8e1908824d9491382e905fe2e22203c00901ca10fc2228e190d76389a202d17d25d10a36004828d259a0f048bb8447088642fc6d043c180124b340728e2b1c4e111c221934521fa38621c0d1f31bdd0a36004837f037205ac6e2828d0d7a0fcc220845d1ba50a362228d41238a374a0b5d32b0b1e369a097cde3181a370a004c37f02b604bc004816b000a34c4146838100d30164034864b0c861a5c5108a6d0bf208bc2eb85f514d6484487e85b687030dfc004816b1a620a34002812f01ca056c0398157037201643258643001630346d58a6d0bf229ac2db83af0d7a487c8df919f015905ae072837f02b606e41c083c102d60fd60328847224905ae004837f01ca06e434b812f02d609b41c083c10c0e18341b1836900e6016485f8dbd034645aa1e0ce071b710e06097816b04da06e4004827f8d2e08ae1b382d706c60da402c91750e2a1f7c398935282d706e4004812f01ca0dfc0058823181a37540b592d707b237220b5c12f03720dfc072800900163034411860b0b0605946e6869706ce0b5c039815700b2192c3218dab217e16cc92d8739243e4742005c1b90d2e0d9c16b836306d201646e7807d250a46241218db9048a077c13791a8801304bc072837f02b601cc0dc8059078208ac954930d015a1b943f086ff0e421dc413f83f5070205ac6fc8e011be643f46fb858d0bae101c2028009001610440b4823502fe09141258d3b019e02820b5d30d078201cc34b8317182222fc0b7816b0892001c07080e302fe08cc122824b048e10842ec93430d52175c70291f51c190e061fa827f01ca0f040398059025e0dfc11592a9261a02b437287e10ee21b8c3ef86d902b61cdc6fc8e01070237dc03f91851b6234ea39bc3f504fe03941e0807300b204bc1bf822b25524c3405686e70f9e1d9437287e10ee21c8437f815b03721a5c18b8c11117e05bc0b58009000e03840bf8233048a092c12384490bb21aa42fc92df1c1117666ad8d4d1b5201442ec44498d2e304431690f31c550fd613f80e5078201cc02c812f06fe08ac954930d015a1b8c3ef873102b6375c6e2930d06ea0db462885f5051d09fe07283c100e60164097837f04564aa498680ad0dca1f8439086ff1b3e09fc30592d70b3e112213fc06506fe056c03981b90d2e0c5c45f816f000e08cc1258e070c1602e42cf80cf1a964b5c1ec8d3c845703941e0815b00e601641159301015a1b8c37286e70fbe1f843e786cf0dfe1dc438c83f504fe1cdc6f98daf1c0243f46fb91fb080e160c1bd90c51be11cde07283c100e6056c18b816f0002100e02c806a84ff03941bf81b904fe37e46068dc484ff0fd407283c100e601641159301015a1b9c3e786f704fe37049ab8cfc84ff03941e0822b260209fc1fa822b02b6375c35e83f325de38a213fc07d025e1a5c13f43f581ca0f04039805904564c0405686e70f9e1c6437287e10e421bfc097837f02b60ebc1fa84030e6e0c5c6d792c31c011cde321864b0b6e056c0398697182222fc0b7816b181e001c070817f0bf208cc6ad9323048a092c0298d4d0bb3033c04d44038c8608ac32583af0b6e4c0407283c1025e056c03980590d2e100c6d78dc51c0201f42c88cdd22f2077c2fa84c9848209148b6440381ca08ac1e0807300b24c0405686e70f9e1d942018dc11b7633f2201c15b06fe039411583f50c86192c1d785b7078201cc02c9301015a1b9c3e78719037230341d786971bae493c2c88351181d09fe121827f047d0fd6321864b075e16dc6dc862d1c5616448ec8cde845703941e0837f00e608ac1fa92db0992100c6f98daf03ca49ac30090c50c424c3a201c07300b202b437287e10e421bfc097815b0d2e0c5c45f816f02d6001c0bf8233048a092c12384030b17016405686e70f9e1c6437187df0e6245d4935834d24d1132607283c100e601641bf83f525b602b437387cf0e321b8c3ef8731025e056c6dc8df903ca45d493582d70c0245f49a843f581ca0f04115837f03720fd46f9858f1b890fd607283c1025e056c03980590c9e190c13880ad0dc61f7c39886070c1a0a3c17b917c878306849b98bfe845708ac1e0837f25b604bc0ad807300b21a5c05686e50fc21bfc39083f51b5e0c5c45f816f02d6001c0bf8233048a092c12384039a66488c6cb43f58dce1f3c38c86e30fbe1cc402c917523f60b5c2c185890c021834310828f22fa37fa1e0c37f01ca056c32786430d2e37e418b82f706ea45f45f7422b875e0f0411583d9104637521e0c12f01ca1a5c6dc8dcf1bf209ec03e8243047e068413fc1df048a1f1a097c0e506fe056c0dc8de3025e09fc6f783c123ae30348e68dc2878334c46d68def0c96190c1d785910b6e29aa13fc12f01ca0dfc6f180730372016434b8c0d06ce182c6e182d70b060fd49418dad217e09d46f381a30e7104be1bf815b00e601646ed81a1025e37bc13f80ad0dca1b9c3f087cf0dfe1c843b886f7080637748eb83c125524d046e143c19bb637bc0d083c11b59100e1bf8ddb034201cc02c812f1bde09fc05686e70f9e1d9437287e10ee203946f181b909924aa420183d71c124b746f244c99bde36ec8e7412f86fe03946f1812f25060fd6303862125a504be1bf8ddb034234040ad80730372016434b8c091b5a02b437286e70fc2) (ReplayFast.packedGroup 6 0x240bc80590d2e02b437387cf0e320dfc6ae82e90e72085c2f981df09910dfe00481b923ea111a072c40d00d200240bc80e5255211148b886bb078211148d1837f037245c41d7858b8c8619342ec437f888a1a5c03d81b902fa03748b883af240e00240bc80590b1601dc05686e70f9e1bdc0b5837f0bae4cb4095437f80b20dfc6e9416b82d635d22c5c0591b9a35ac70e8075096e476a22ecddf1b86175c6f740e5875e103403493010b1645c439b8069081a4c042c581b90c8645c41d7864d0bb2103498080690b1601ec8b886bb0d2e06e40be80dd075e481c02c86a7015a1b9c3e786f70d7a103403493010b1645c4353869700f606e40be80dd0d760ebc90380e50b1e498c122845c8d4f193432183af09ba192c2db80771c4235ac70e9233096e240a22ec3af0c86192c2db805908ba45bc8b6859124160d2439c458f9bbe4b046b28e1b00ee48fa072c58b0d760ebc90380590d6a4cd407280752611162e1d786430c9616dc90380091b2a36246bc85910b16002c85f862d06a60b9a2c5c59100ee00246bf80c300b20b7439c440d80d200240dc840d0b16019470392d71b0a01ec892458b80d210342c5807b22e206e435d869702fa006c60481b90c16181c05c80d90c6216746d98737236635a22c5cc09001206e46bf8d891b0a35e4061858b0a7e133c6ae81a52365162e00481b91b0a163c6be81e500ee35fc061800b1b22366c2c5440d80d206e434b840d00f605f400d86a7224a381a3b2cdb7236635aa39bc0090372190c326800b0bb314fc2ec853a8d7706e40c592ce8d6b0df421f807718121a5c03d81b902fa03748b88059015a1b8c37286e70fbe1f843e786cf0d6e1bdc38c86b50d761af66b0923d02551aee34b807b037205f407580dd22e201640f2800d0066353c17491748d6b1a5c03d81b902fa03ac6a992371b551a9e1d7864b0c86182c30385c30b651036004840d0c16167c1ec8d92889342fc6c5440d875e002432586430c16181c2d9862108170f4c6c5415b85ae088a055d2db261a370a034c00902f206e434b80ab02b63604700807b02fa00a403485d70777103c6fb406980d2056e05581b90d3e0eec954815b081a1114225807f0816103c9ac9362877700240dc86970776112403f90fd081e3614014817c88930eec05581b902b611222fdc0591aea375c6e08e17034a0ba40f283f70df21ee438d934b043d163634b807b037205f406e9171001205e402c80770886175c6d58d6305d204a437c87b90dd202b405e818b1a690396004800b0d2e01ec0dc817d01ba45c402c8dd71c620fdc03a92cd0df21ee437480e50159112600481b91b0a1114033933e877700240dc858d0372112429f84ab0a760ebc05593010c8619341dd91710bb3154426c43bb875e481c00480591b2a35e46c484450b220df495383bb1aee1da40f092ca8b1b01fc2078029070e455c1e68d82889302ac0dc815b0891117634b807b037205f406e91710012002c6ba932d1b820ba491f80e5817a0392224c0091b2a111e3548d9082b71a5c0ad444580124ca2206c00902f206e46c58d9526aa1ea21fbc0591aea05946e043f582fa009c17c8222878306946ba8d6b02d7175c6b1416585d204a2072c18b1a9902ae938800903721a5c0b280ab24e200241c080e502d50e0634f807b00f201fc6978431082a3622072c1b901c90dfe25b812a851b09ec6d540ab801206e434b80ab02b63602055d271001206e434b80ab02cb362c0adc07b02fa006c97940ab801206e41e980ab25ae056c6c240aba4e205943058583015609dc116800902f2016434f86970a6243f40b5807b00f235e46c48431086e0fec45c8353261505ae298806703724bca0b2c009037202f40628d450316362a055d271001206e405592a91afa056e03d80e581ae4d8a034c00903721a5c6c08dc500f601a2055c1b90a62182c30380670b3a4de48f48dce80d347dc0be400b834a06a46b891711b2100260dc80090176002c03492cf00f246c2034d1a5001703940dc815b0012030c05e80c500d202ac0058d3b1c0246148e68df6825f36bc700864b0c8616dc6f9859119b9002e34b815b0016039600480c3018a01a4072935b239d039600480bd018a01a4701931d03ce0394954932481cb002405e86b5018a4c740348e030372056c072933700ce3422072c64b0c860ebc2c885b7121e3422055c6971bc637e471590d9062e1aa460885d70d4d01a60dc806924e2002406280c3025e376c18b869702b602ec9678079117a02e2034c009018a02f4061815b0d2e378c6fc90d900170c5c510400982b606e41bf800901560a3400580051a620e041e08447181a01a498f400b851a0024072837f02b606e434b836306ce181c1b482d70c1a002c0b5816507ea02ac85f83f7080e49046de440780b243da1fbcddf0882379a0b5c37f01ca0024146800b02b61a5c6f18e071b7243e4510822f14d9002e0dc812f02d6002c0b28dcd0882478a146c00902b61a5c14683f7259a0f042038317182217ec8bb440780120fdc96680e524ca38046fe90fd088e4d121fbc28d001206e4203840d00ca4b5c0b283f71be610fc6fb43f78c0e06e40b2815b0d2e0c5c98d8c11117e0fdc05c845f17f5103600480e5088a4c0c206444582b60dfc210d29106ea1012203c28d001203941bf815b0372))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c041807d0486007411f8245256a4a9c0d083c102b6073e06981ce82b7002469080091a56110c68a805d02b50c5618a83110d4a1f121e0c0db01710eee0048d2b07031aa4693437f81061a5c03e8243003a4de430341cf803a05be00a806c82cb1a7c2188697267635b4696841717f60d445d5415b801234546918d131a1609ec01d8417018204be907808e8107192c32186970106056c99481a1033e2ffc6fb8daf1b8a38046b391f50bae16dc6f9812f0b22058c60c415b82ca36040d2800b02b635720b2c1a1033e2ffc6b3815ba3ea14c2041d1cb0012193c321815b05fe0594994816f039e020c68d8df71b5e38046b380d30bae0b840048d1b00ce1a5c5c78bd302be2624904806c8107193c32182ff01ca1a5c18b80831b6e35ac710805d03ca038c1748b8f0d5217e470e821f0a7e1c74255822b8f361bec09840838c9e190c17f80e5062e08ac069808304ab0b7412a428d84fe381435481b884ff142c99d82e91b79020e18b86971122224c5c48b8f07fa142c0b585d707fe038c6e08e3103ca14fc255815d02621be437b87b90f9e1afc3928701001a08cc0b3802f010609140bf809b1a99073e0b781652652056c2c581ce84ab0b7c6b0422b80121a5c68a8d0f26da34aa0e7c0e700c2073a0b7c1652652056c0728dc51b9a36ac6b18dd708864c9429f84ab02ba42fc0048d1701a601846e780c1233634d20b2c64f0c86056c17f80090d3e49c40b781791b0236246888d791aba362c03080d305d202e403c8165070105be938864f0c86056c17f869f02de14c403383af0c16167411592f30a7e01e4261843104aa4dcc6ff83e71bf5095634b8317112622fc46188b907f608c2115d2710c9e190c17f869f01ce034c05c8079086208ac6fb93191bf2105469d422b8d2e0c5c44988bf118622e499d83fb05d236da073c64f0c860bfc00486971a2a343c68d852f01cd05be938864f0c860bfc004869f1a2e37146e68dab1ac6018406982e9017201e445688a502cb10c41fd889882b7056c0b2932902de018c0e7c0d322b906e616e8dc082df002432586430d2e345468d8d211a560c5c2eb8c110a5e47d42db82551a3d05960ad80630012035c29880b923ea052468880090d2e14bc6df8d1a82b7002490e40e581ca09dc13a8dae81cb0a346e240698466001c0f2816f1b6e142c6de400980d24694072800900d206e40b240e5801201a40dc80e500f601948cc8697039e0d8a072c069001206e434b836705e24aa40ad91d1088a46943ab400983721a5c115807f06fe08ac03f80090d2e03949938d7c81cb03940048d7f1af208ac87e8d8507e601a40bc864b0c8609fc00285b7215a28944f2919d230a102a13fc15b014a02a403481b904fd08ae1dd80e502b602940548069001206e402c86971af235fc115807d2312090c122836306ce077c3b9422b8012056c05280a900d206e434b8445045635f20b2c3c11a61056e0b2806902b606e434b8363255201941fb840d00d200246be826d250d0fde034815b03721a5c1b1806507ee103603d9199039f073c05c43f780d2056c0dc869706ce0bc416b92a90012362422291cb1aba03946bf91ef087e4b5c6c2415b80d2193c321815b07ee45c417d926087ef030c0348009250d056e03481b90c9e190c34b815b06ce0fdc8b882fa87ef01a40048d7904de4a1a0adc15b077745c491a806882b703940048d7f1b1235e40ad8441086e11246c8415b8012362403b80690372016434b80ad24a61b9c6be87cf0e3248bc1b340e5a34a01a600481b90d2e03946c0807b02fa00a41dd800901ca49dc6c0869700f606e40be80dd0036009c03486bb02f201dc1fb8daf2552371405585d71c0210340ad81a70eae37f20adc05902b602b2206c43f25ae37ca0adc0590dce1f3c37b815b02510fde03b800901ca49dc6c0869700f606e40be80eb1aae46640bf80690d7647fc91b86d10fc21b6c1fb81a71bfa4dcc0c58d3b082e02321fbc06901ca376c00492771b021a5c03d81b902fa03ac6ab86bb246e1b3c3ef86f30dc609bc03b80dd00b202b40958441095614fc6fe40e582ca03921e0c065269a381a1bfc17d0052103a0b2d0fd001206e48708029070e455c6c183cd1b0903960048179081a0594954844522e20f0420681652552111434b807b037205f406e802900d21aec8b891a301ca01641bf8e0d1ad6373403a83f7015a38449668e19217e38721fbc06500b21b9c3e786f7088d0dfe20681652552111434b807b037205f407580dd005201a435d91712346039402c807706fe0fdc056437f801205e4954816b00ca016437387cf0dee0dfc2eb8dc9088f04ac25583be86ff1b8c3ef86cf00b246b20b2c0e5081a01a400481b926020dfc8cc81650016073429d416580d21034072930106fe1aec8b88765081a4c0403480e506fe45c4327864305fe111c0b283f78882110c8b94165a4c601dc34b807b037205f406e86bb22e2016405686e30dce1f7c3e786cf0dee0fdc0b284c91aa201aa264c07700b202b437387cf0e321b8c3ef87310db209140048179051645bc2f9917d22f208741fd800303c20ba40478d5f04be34b20b2c0591aca05946d644478d2e01ec0dc817d01ba00a400d91710b1a17ea1bfc009037236542228d7f1b1236146bc807708860dfc0d2800b23ea35721bfc0c300fa) (ReplayFast.packedGroup 6 0x36bc0048d1b00e6079414681531bf61a4418a86211bfe1a1c1198bd6862b2f54629830519cd0a366d7826f00ba002468d860d0c02160c8bc8285173608ce17082318292359a10ccdfd17fe002468d826f00ba01cc6fc80c103731b9c3e786f70292359c07182e1025105969068d3a81cb1834303406980e6020c00481a1181201a407290bf02ca34846db8ddf1c42386402e843d018e02b437387cf0dee05246b58231253d0596034808301ca42fc316864f0c860dd40dc816505ee0db410c869717ee0d445d142198bea49b20b2c375217e18b432786430d2e36b468082f705ba05943ac834b0431079e1a581e684571a5c18b83ba837330240d080730d2e37bc6e08e2b00ba10dc06380ad0dca1b9c3f087cf0dfe1c8438c822b00fa06e41b691691a0a085a115c0091a5603440d080731bae4adc0f28233048a092c6a6920d219205fc1468d5a833b14343e2415b80121a5c68b8d23062e175c60f40e580d24b6411580690106193c321815b01ca06746de8d0705ee0db416e8164847f00241c0422b81060dd210cc5f517210596202850d0d2e059493641cf8d2e117495592bc82cb17542e783151701056e0ce8e3081cf0324207406981061a5c034807d047e090c00e81ed04d6032c05c808300d201f434b823f048607b413580cb03be0074604864f0c8606b430582ff0b06466c0d881ad001234542978d271a1e01748be821901c60ba498240698342193c32180690c16160c0738db71b9a06b40d882ff1ad608ac70e40e780d202cc05b81ad0362056c205919b01cd056e0418165039e110c0ad40698106193c321869700d2377c6e6831705ee0dd4118827f86da2e02060c0c7087602b2034c083018242fc21f8443039e111c2108443062e036485f8c090342142c03487e10ea60db485f81a125ca052413f406980e61bfc390840d00d1111e85f8083001214bc21041cf862e020c60481a100e61a5c13381cf049602fc55988611572142c1fe8dbd015a079495d4443a17e039221fd0bf02c9103e02184da82bb1ba405640e5833a379a060c08318120684039869701ca03046dc8dab1b5a10dc063831702ba14ec2078443048a0dd41b688b522dd103e6d68dab1b721a7c34b8267086234cc20b824b155d05760ce8dbc8183020c072840f0a761544060815d087e110a222c4372475110e06881cd241910fe0f2831700ba3024039824504661c8c3e782dd082b1c648ba415d9812370c6e78dd1018e1052060c53f095614ec2a8852518121a7c34b8267086210fc18b80c11bc635141258ab915660fec55740c1886e030469c8d47018e057469683cf2449030621b83170d2e030420b815d155e092c0a48d64887f30246e18d351b9e374405f8415886e1d541e78dc8881f017460481a102b6059418b81e5033a389c21b80d100e6379c06380ad0dca1f8437f872104661036122920d219205fc6ac828d81c2059a0b2c19d1ba5056e34f869704ce10c40ad8317039e05946f18e270496142c55941cf9a920676285842082cb1a5c20b8aaf17f6092c2858de682b7193c32186971a6a374c6e7850b082e2fec1a882f71755039660481a100e6002468a8d231a2e346402e80c7086e0c5c0f280ad0dca1f8437f87210466091412582471a16344c03c804d2192032c686809b01c205fc0b34083810603946c0815b1b2a1aa4973415b9af209ec02e8d8900ee067405a869724e2182c6c58583086e056c95a82431a5e077c146415b9b1249c46c584370c16160c6bc80091a2206740ad80c1081e34ba0adc27b00ba4c2a072c083016a002434b81651a3603940e78dc481cb05940728e01010636bc6fb815b075e193c32185d7035a0bfc0d88d6726320b845e940e582ca002468d8083016602dc05a869701ca05be0b7824281cb03940b280830c16160c9388df91b5e37dc0048d1b081a34ec207c043081d103621b926f00ba01cc0ce828d818245e20b2c08302ca0a3420641cf839e090a206ce210d521032146c08303620a321fbc043219d0eee2eb92bc86ff017495f428d8c9e190c1bf82ff02ca056c1d78083016a1a5c1468243039e0eea146d335062e0a341fb440f816602dc03643f78d2e2e3c5c485d726710596041819d016a193c321860b0c0e160c0b28db7035a0bfc6b582e907ee08ac206c1b11c390fde34b8dcd047e0a4c9768a0684570ba4071827b00ba1a5c18b81e51712087c296822b0e3905960418607016a193c321869706fe0bfc1fb92b5047e0a4c20281b10a16182c2c1927100e606740b28d4904fe4acc6de8e2700b609ec060873887ef020c0d883f6881702cc05b80092336345a1fbc64f0c860dfc17f927102b60ebc04180b700121a7c32683f7037e1014297928104fe0c5c0f3842d070a054c26b83be837f181c93881bf05264cf21fbc69f02ca10c41fb831705be079a1fbcdcf1b5634d4940841705d22eaa1bfc1ad0105079e34b8b8f17120fec5c1415b80e6020c9008531240e056c6fb8daf1c0237cc937837d0b2206b46b380e306fe175c6e281e7254e367401d800d0d6e1f843b191f922c90dfe0d68d670c9e190c17f8daf0a6238046f985910c9616dc630415b810606c40418531016602dc8ae83ba8107002434b808300fa090c00a801d02b64334688415b8d2e020c03e8243003a0054004815b219a346a0adc07306fe)) (q (ReplayFast.packedGroup 6 0x3cb406882e9039e1be43dc871b051909fe05f805d00c2078401d82170e3a1e6c37586c30df602b4006813106ee0ed425583bf1fe908fe138807503ca08fc13f8f16847f079403a805d04e20ba418a82e903ca01d402e8271062e08fa18aceb304964862173c2711f663d7c7918ebb00ea068418b80e3049608dc393879b0e0a059c0c0814d1de90a3602e8271042e07848f68f948253079403a805d019245d438e87190f361f3c37d8723025208d406f824522ce3bba13fc31704721c8c3e7871900ba09c40b59174839f068402e82e9253d06e62a990dc818303040dc8f74818303047dc8fb31cb63d7c791816b039d095603a8079047208dc0f1824524423e4a0e7c1a10186016418b8271253e1bcc3ef86cf00b201d48f5879b0e4e4cbc11c40c182d609ec0e78e4b1ee2030478b41cf84f6017403981cf062e079411fc2390e461f3c20a41cf839e3f9a119c067078908c60d8853e839f09ec0d081ce845708e410cd2950e05079e06c8466839f3cb473081bf818646420dccfbd200a39cc79c826f0186062e0cf817d85c246420bcc36d1fcd05ae16e82df1e45030606181a5232102ae2958aec80db469400540698fbe1bf2005c0090c9e190c34b806902ae45c4036837505f205e40058d211bee377c6b58da500c20db45c080c12552373411780ab1562099a060c64f0c8601a48b882f900da0dd40058d6b1bbe37dc1b681e71b6d002e034807b00121a5c0d5817d0036002c68d80d1017102ae34b8a9d06962a6a005c06922e201b41ba81ab031646640c481570c9e190c17c8179080a0ff41fd800b255202ac06081bf0d2e01ec0be8013039e0b7c0dc40c1a552099c03b86971aca353c6968d6306da00e405f824b02d62ab41a9812e801701a40ab864f0c8645c417c817900da0dd420283fd037e1a5c03d81ab02fa03748cc818b00ee1a7c32680c104aa30240dc8431217e054c005869109ae073411581290df21ee437480ad046202fc10c8d468463379c6f284b1210e2f32115c6430d2235946b7821986da421c84041e785c2281a0e7c69f218210c20dfc077035646640c4817f031645c40048d191a1e49246858d0d04e2016c0d28039037e022c36d87e10dca11140568d23088242fc69341bf8012091412592631a2d05ae954805f11b635a496b816a80db01b4032806922e201ec32786430d2e06ac1fa406d80d201ec34b81ab02fa009c03681658d2e090a036c0690356062c0ab91710c9e190c17f81790d3e01b493b8df71b5e34ec6e285d71c0249c41708df908624bd2036c69700f606ac0be80130036466406b818b02ae05e48b8806d02c906e60dc840482cb072c20280090d3e34546908d0f1a2e0ba41fd85d702ca34ac938843083730fec0b2c1e71729058e02390ce8183016c02e8d6080d303040348d7f001234446c0864f0c860dd40a4836d1aba0be416f8a0680d30304034800902ca34420adc2c9140503965478af9060e2b0a060c0c100d203946ed92a91b8a37dc0048d1b0c9e190c0a482f902b638042eb81631b3a099412389e682c7002468d80d100ca479a0adcddb255237140328223045207ac2cf8d9d04ca497412391631bf9039600481651a3503060728317018201a4954864f0c861a5c0ad816302920be40dc81cf043208ac0df8d6a84331a5c6ba836d05be2e020dcc0650c9e190c17c84050452167c92e81b8837f369413f41b98d2e06e4502416381820dd20adc0e5062e030403492a900121a5c68c815b06ea058c1b68bee82c7002486a8e0682b7002468c8d211a5608fc85f862d02b5039600480692552345c0608dc30c9e190c1ba836d0292358c17c92d5140d030603480c1034203940b283170012348400483f91a55039603492a90012193c32186971a2e058c6cc81491ac6053402d80e325aa4a7c16782f91aa61bcc01f82c90fbe2c3c58c86ed02be040a060c069001203040b28d20818301a4060816501c906e616f933a82cb035c032864f0c86059400a801104460be40b7c1ad0171059606b91dc82c7019432786432222052417c40e5862e03940b1864b02ca4a2c2bd416580f2035c0df936282c7167c30140e5801249c469180d70d3e1a5c6858431082e22e45fd852f03624d8a060c06900124aa468b92d71b92019432786430c9a05246b1815325aa374434884d905f212cc1148bcd0b3e480a041c13301f501a604180691b1203046bf90bf1b1600246888d7900ba01dc6c08c0906ea039422281a502923572072c6e70f9e1c6407240c180d2362403b80831b2200246888d7f1af2360432786430c9a03041ba82f708420db416e852d0a522e645ce85590292135a060cd911b02002c6bc805d181235fc6c580c10dce1f3c38c837501cb35e46c0864f0c860bdc1b682dd112e47f2034c083001201cc0348d1b1bee36bc6ed805d04de03940b281b1217e4dcc3168163037211120b1ce011b5e192c321819f1ace47d42db8df31c2a16440b182e682cb002468d80d11b5e193c3218dfd0a160bdc8f6814d1b3a0b3c6ab82c904662c62072cdaf1bb609bc02e80091a3601cc0b780e5033e08c2072c1b10a7615049b980c7086e002468d80d1088a1b8c3ef877d01ca45b422c81cd048a105c0b2416f8012346c06880611bb636bc34b8bff1bfa0dd410c828d1b8a01f40b7428d8c9e190c17b850b0882) (q (ReplayFast.packedGroup 6 0x1ae478e8f510b16079402e8075084e3d140208487020a1bb48d3858f24260ddc1bc8583217a3d1a3b8d1f10b17162c21647699ad61a82362c1491dda1ae617084ad8a9e464c2c642e5819601ac03881e504da01d411a828d0e461bc4925821705ca0b84180831301c21d8c081804102923c742c58f448627052477642e583ca09b403a828d06d21ae402180cb035e05fc11f42dba37a1632145c26d00ea0a1c146873500061da20f4c0cf084e027a060c3eb0ee1023e0f180350ed500ee01d81e301164a3411a407181823aec05f824b04da023c77a8181007201c404586dd248e07a42018e5a83d33aec77a8039017e060404586dd23be1bc4070814902063c8c180858c811f3aec05f824b1b6a09b40a68e5b0062050c0a784031e463f5c36786d10dae067c0718773237a495491886c505b60b940958237046a023c14584ad062607a42f587c48ef31dcc16b83648eef432c0ee438b87160e2432b47738806463c2c640c181ce396c06180cb00d61dbc7c9804d0ee63bd40c9809d0182053c2018fd7006e0fa47e484271fa91dce7c980c31b6e00cc201835301811dc62bb8fd881831b5c362804d019606bc6db826d01360274122828706d203023b7c0c304da00d412381e30ed708d43918769a48e100a3b2c167061e0d823b1c26d048e00fc3af476188521a823afc1e3059208d4100870b0e451d7691486aa8e7b1cf411c475983020bf23abc6a70eab1bbc2a24753a2fe1b5c201474f81b211923a2c1431ded1d0e37286a68e8311c41ce84888e7b1c8c92582168e73492c2a742fd81c208aa17ac2f50c920bf2035c00b00d50a36136828c80e301c48e4412f80e204ba39bc05321ad101e1378406845709dc115473180ea4a7202fc05f24a11cbe22091f88e5716e487d472781ae0a82390d08521010f0603383c08e3f09d490d452f801214ba38ec3e921e1059e0398166842f017410b408f80e2023a11ac075046905a60398168811701c4045421b80ba086a10fc05d043d087602e821c8263016c098412b80b604aa096c05b0259100603b8400811b01c4046471988a6422a165c65d0595123e32d848e891b196c246448b8cb6122a11cc0750471122632d8488846f01d411b416d80e605b238ac7d70f911c4e3eb878c8d4b1f9c35247118fce1dda387c7e70e551c1e3f387068e1b1f3c3a0470b8f9e1c42378c7cf0de11c0e3ef93108b1f1f7c2c746ff8ebe1d7237ec75f0e9d1be63af873c8def1d7c39746f38ebe1c32377c7a50f451bae3d287988dd31e943c746e78f4a1e1a372c7a50ef51b8e3d2870a87071f041c146db8f821eda369c7c10f551b0e3e087788d7f1f043b746bd8fe61ec235dc79b0e891ade3cd87128d6b1ee43a145d98fc21762359c7e10e1d1a763f7869c8d4f1fb434e46a58fca1a72346c7eb0d3919063e686408c071f2c32043838ec20e0a006c6c3001917ee35f800c8bb31adc006458f8d6600321aac317034209dc1aa454f80ba153a2c6c0e300b646d227bc67709ed162e02a84da814701e4051409f80f2027a111c0650445089e0328226844b0194112422980ca08a2121c07d048508f603e823c848301f4120432b8d2e0caa0a0c0630281027603c809c813701e404d40a180f20282198c69706610cb634b832c86531a5c194453180f6426a0bbc07b02ed05d603d817482f701ec0bd43c380ce0f0a286c3f300d9059603e816489930024922445d8cea1a3222cc38d21c511360048d2a88930024693444780123492222c0091a45110e0048d20887f002468f44218012347220ac0091a3110360048d168817002468a44058012344a1fcc0091a1d0fd60048d0c878b002468543bf801234421ddc0091a350b9e0048d28847f01e404e80c1a14a0772035c0c100d608fc7de428da1ea08d211fcfeb03ca3dd4039900504de050c77e823f1d9a02fc125803903024a3a11fcf7502863bf40708feb03ca01cc802826f00ba37d403c80cb029239cc0618033246e1b3c36887df0fc21acc38a871f0dde00348fd9175046a158433882d9048a091c124824d1f3e013404d817982fe02b608284730f8901ae06082e700d608fc1468f691d82050c77b81811f663984061805d034201cc0198271246e1b3c36886d30fbe1f843e786e30db61cd4056808d077605e414743bb8822183422681e71fed0a360a1827100ea0a347778f5f1c963acc0f2824b046a0e0639187cf0da60c52146c075028609c40d08317070207941468238876b38e40c08e34870301d475d8ef5049603840c082370432059a035c06b047f3dc47dc8fe700e60c5c13d81e5047d01ae17380c100d639847d980c300ba09c403c80cb028605e477b82dd246e1b3c36987df0f9e1c5439a8217050e07841228f95009a026c1a9c1970d4108fe11c87230f9e0e02035c07504e20b9c060806b03ca050c11f87cf0e4608e418b8e4b1dde0c548c6835287031c641a9c05d26bd0c56061923680d7032c03a827105ce030472d8f5f00b2030c0d0831702863bd401980e100d61b3c3ef86fd0e3e059c0bf825485cf0524060428d8e461f3c11fc71900ba09c49af422b80ea068418b822b02cd0306060823f1f7a40147ba8feb1e72038c0cf826f00ba0b848ba91d50e3508fe11f8f711f723f9c7998073062e09ec0f282390e461f3c37b81ce847f039c173823f1ed2) (ReplayFast.packedGroup 6 0x3bd4385c04b07021a8218ac2550e461c2c01a81e306291d361b18365056e0cba370c3590171121e02180d32512098485a809e877306ec05c412d801a3ecc7af83b906e6121c75d8153029a3bd43a680a70dc200e4096474d83023f5c069874d04f23f6c15086231fb21a543438a828e9b00ec370c1631f25121e0698061035e121a1dccfb31ebe3ef418b814905ea05ac1968a0480d7040c13082c3042500360068f711f7201ac1dc86e11cd11ce607481408dc33f9c35c8f330dc202ec05e8ec500f2038a370c1e500e609d402e86e11d8a00c420186cf0da24954918918b046a093c0a18f991df203840c0858f020a02341bb848508220e6c806873380aa0eb2370c1b700c6162e065848780f202e21dcc00d1fce3ee47b886b902923cca096c24f0ebd04a601f82c9020501c60a68ef6808b0b9418d400d80e200347b4826f008a031c0618ff71cc204a4056858d0df645fc10b81e123e23e52022c06b00e200347b4826f008a39840c58f2d025a3b0401884030da2462c2c581a31ff6052c0a18ff91dee03840c08105090e3fcc73083b90dc11c961c290e28dc30f5c7fa458b9cc200c420186d1231648c4367806904de062c796807300ba0d1c381814b02863fe477b80e1030205a40b38103020a02340458471066a0b1424385ef06361d2c3a686c30dd6106421d850e825b00340388f69008a3984096806a85db0bcc1768656862b0b24101427f8706180a017c02f009601342018ef71f2a1b440f0817d85921acc101412d819601e4137818b1e5a038e03191b6808b00347b4812d1d8201140be80e2808b00bc02280471dee3e54070818104a60b2404581030de21b72071c00d025a3b040388f6900e609bc0a4814d1e5a3bdc07182e10b1a060401c827f0dea1bec7ca9231231645fc0458103042e091416181df04250a2e170858d23260872096c06b00e200347b4826f025204b40bec19f015904b60a68ef701c201e4068807300ba05f410b81e11f2a0a2c90291df02590a2e14591f11fed05f638d90ef025b4794056412985c202b60a48f2c801b01c40f2826f0252092c11a87232496491c040800d0a9e0b8478b8143015a0524725412980e2003475981e504de04a48648245028608d478b872305c21ce2094c00d1d6601c403581291c961dbc7ac804d019607941378eef062a1b3c92a8235048a026c0cb8d890d4104a6094814d1dde133c02180cb03ca09bc06f82e1034e153c7c287170e3648548778235025a0914255809b039a44fa094c26f025205347258143018605f478b41299dde032c0d780790252392c18a86cf234e153c1708f1700c602e2094c129099f052478b412984de0b8409443b9870a0ee2261c58b0a9d10e6170858c8077093c01d44298a3a128a038cf5f00e23eca1dcc4cf21c50a2e145843900ce3fd21c0c0cf033210a404e42e5a3561f8a171c24d0d9d0b661c284c321c50a361c283ac851710ec05c81bb1ff50a261c28232849b07948d39255042e08e40bcc2d7061e0d7a056c0c3062a100c0188ea4801b05e400680c300e2079413680ad02860de412580310ed509261f683eb1dc2156476f40ad82f20034061807103ca017413680750d720a24124824d049634fc75280e100660c5436786d1248e469c92a858f2316085c90982390ac20b8c16c80ad0b060ddc1db90e51db102b6902815901590a260f2826d0e3e08d42c18723248e0a2210cc167043208e20bcc00d00e201ac06581af018600240bc90c90326050c0a7824505160da435c8f510eee0fa401e417982f2013406581e504da0b9438b917f242a1b5c11a83150702091404f86b9084e3bb4784814b05190b960bc804d0196079413692130b061ae414486cf24aa0b9411a4289862a0a240a58eec85130c541c08f0b07ae431478241798ede079402e826d00ea1ae478e814b02863eac1448ef3048a092412680e1062a00cc36786d10b1e469c8c58217242619c416c856102f2013c1f18fa282f3368c065817901350b96122809b032e0b921c0c0c3062a100c01b8f0285cb0024350428d87d23c2a144c0c303ca09b4047823507023bca020c7390e450036038800d017e010471a828582920de211fc1431d49010600680bb00e20104221823f009a0a14122835301350a160358071008208fc0638e95088606bc05280bb03ca09b411a87230e4a485492591bb0e66085c16b86b91c82050c71c80e1050a0a241b4877702fe1d92142c0c71d2a02ec3068285051a07340e5846901322b22146c04d08861d8404e423f851a08fc71c428d8ec63942020c0c7017601c40a4828d032e0102146c149007a010c04e812b8852010635c8768807b1ae47a7400d80e201040f2805d04da01d41728e3504961c7c11a85830e464ae48ef86e1051a050c720819f01c604ac93c84ab07723a241198377070a003401e8e7e851b38d41da828d1c711b1637f869c85cb0534172458b8e361ad418442e582920de412582e486f31ae475542e583ca09b411a92b90dc21ae47768eab00720604045428d8072022a020c0710082053411fc1430d723902020c07100d6032c0208e390ec63944026823f048a026c0cb82e4847f1d8c728844303ca01d4146836906a6013422180cb035e08fa172c4430d410106065807104da010c1728245048e495c04f817f032e1b14070814902a6)))) (q (q (ReplayFast.packedGroup 6 0xbc052806b0076392c0ae815905c2133a0acc54f0e3643bc0a48f1701be479201dc00d018200ea094c479094101c61b98850807700ec035802f014e0534094403b80d60794006802f014e00ec0ac807082db0794081415982fa1ae411b40719ce60bf471c403b82fe04a41da803b25120a1201dc12902fe0ed401d814900e104a60f28e7302070c5c16e873c80e3065c0388379007e495c046c2450ebd01c67398e4105d212b201dc3131c7100be01d800d00d601c40948f69005e3b0401884030d9e46f421c8f2d036e0dcc3a6402f811a3bdc0c9808d1dee3da46e680cd005e4a2404d809d1f2a09140f0803525c21b3c36891bd0d6610e41008f2d058603a43b18124811b0d1c7b4828101c200cc20186cf0da201a4918918b02b2023c0818105058e0b140ef8ec1011602342f782570e5246ac3c8831b02ce05b40d184710a1d077e7b4803308061b448c58159011e3e546e681e282b300cc20186d10d6605fc0c08ec1019a00bc944809b1f2a09140f09258825301c401d8f6900d600347f5827b03163cb43a2827b05ba04a47ca81a11b960a04070803308061b3c3688069234e48c410b81df047e3b040c08158847f00cc20186d12316038401782612512084c0bf82c3020505660458167011a0c44854412983c24b848c6821680e300ec035800d02b23984069812906e60a640a68f691d8201c41228ef70072022c36e814923be10e4796422b8c8a1a3a038c18100e105be15782ce82b300ec7f581591cc105867f5815980d60b740a482f5142904b60b18f9482530fdc730408f81c204a201dc06b001a00ec047812d02b23acc0188d87068e09d40f284030d9e469c92a854f047208d419b82a9063a09441724159825a033403c800902b21b3c97081e31eb105668d3854f05c2038c78b412d825a09d41b981af049a1b3c2018031006608fc1bc412d84ea0dcc0d782e3035e033403c800925c202e403181e3032d023e01d808f00d604b47ba8eb30062100c36791a702dd04b67ba827503ca0b742a7871722fe485436b82350806091401990c91ddd023e00680d7007601ac13a81e500ea0174006822b025a06846fa808f1d9a00c420186cf0da2469c92a92312316153c9098239046a19c418c815902c2093c0a1808d0b1e3e7c77e8561020a11cc1cd8603204e0e0c2c485772079023e0d0800904ea079404790c91dfa038401984030d9e1b4492a918b0472056409481e31f3d04b6006806b007608ac13a81e500ea0174096827f04720c5c18c8df51d9a00c420186cf0da2469c38192312316153c909867104aa050c77e425580d2095213fc27500ea01743919215248e492c9568403242600dc01883b10b063b548628ed8825b0034035803b045601e4096425581c206042c78169011a04142b083b708ee0e6c13f422b84ea07941bb8f39062e095411c817f0e46491c97084031e3a00c4115437784ea062a115d2891d55023e1228261011e3e7a01dc00d018200ea020c54f00821c5a10fc51b0d41065e35c8f1c81830dcc0d7874c80830a6490a8245046900ee00680d700d600ec7ba8e4b00820304267804305ba064c777819702fe09d40f281a501be479437a918b242a04a411a8f59048a1dc404f40418082030675984cf05d20694060815d829a3bba060c27503ca01d402e803901be479437a86fb21de17648bf815d06ee087c1db858321ca3dfa020c27503ca495c122823505ba010201dc06b018207941da803b1ce61d641bf840e807709d401d822b23da3e7a36cc623053908ae0f2875906fe08aa1dac08104ea07940c083131ce60ed418b82390e46477c0e781431c810c4e189814d1df90c4e13a81e5062e08e439191df039e08ae0a4814d1dd90306060806b03ca0c4c739822b06fe0384207ce41028638e2189c0c100d607942078ecd04560dfc0708eab028a3a9211bc1491e7105f60f2822b06fe0384189416f85ba153a060c17f00d609d40f280c11ce638d418b807904721c8c8ef81cf1c8204b6031816e818301ac13a81e501823b3418b82390e46477c0e781491d55030613a81e524ae091411a872323be492c0a480c102d6153a060c4391e7101ae006812d00d63aec0608f5f1cb60dcc06b817d017a00c411b8315817a00c420142378da248c4963808a82fb02f401881811dea0dcc0d78314818304b472d8fb31f7a09dc0358ebb017a08dc01d8f9300623d7c0be86d9011a03047ea84111b6e00341aac0d721961192060c3df01823f2211bcf5f1f6604b472d806b1d7602f4018800d0806035c0c08ef51f7a0c5c13b86cf24aa1d4411b824506aa0a623b2c55303b90d561b48355028605aa0ccc1990d411d8e28e86a084ab05f436784030002000c115417d862e09dc03492550ed2001c11c406b801a033403c812d1cb636dc7d98f5f0eca01ac7de8373035e078c7c9803502fa029c0628fd507823f3412a81931dea4b1c3af425583ba15643b141e386a64a22035ce5b04aa064c77a80e1006608ac3b481df03c61c047c986f1009a01aa3b4c3170342059a3b2c00d019a01e40968e5b1f663d7c0bf92891f2609547de8373035e07740be80c51faa0f042ac8fcd0ec70f5c7eb417d835e00d40f1840302fa3bd418ac1430ef23c8a0bec17d0da1095672d92891f2600d40668db704ee0c5c12a8723248e100c0628fd5062a) (q (ReplayFast.packedGroup 6 0x200c19c81430fca22741a8865910be1f5c34e86fd064208bc45c40598fd620dc02c888b06a20d2c44b405980fa20dc1af87eb10060ce432c807f00f6181c45a889911721f7c02c812f1ed2174435386eb0d52144a097c5cf0bae1a9c34e86eb0dfa0c8431f86a90a21016603c807d04ce0a0412283390cb201fc03d8f891ede0ff41fd85d30d1a1b2402c81431de1016603e807b1ede09dc03c8eb5007205247268059017a1a1c097861b069e22ba3efc339004202d40a0807b117a1f7c0a58f90917b01fc03d814b1f051f7e32c807d00f6173c2eb869d1ed61bf427e832105521f7a45cc351115922d641b835f0fd6200c44ec15f11330d44452489380f2099c05782a090070d4440447eb86be1fac4014891a4521ab2445c07900fa0a4c1334045866e01123f5c7eb106d218634686c90c391fce2f285eb11c91fbe42e85e911151fb63f6892f0bda21c23f6c5e50bd221ca3f5c7e10672050c16a87e5041a209c429865900891f9e05a80af03b91f9615182a9054e0b4443d47e190660c0c41747df9152443c45747d78bd222b23e7c46b08611f36294851086bf20dc01080b50282052c3e587cd016a072c1af47cd839601fc00590e900fa01ec35081cd0a421f5c18287cd119223443e788dc8faf01fc03e807b113a22a444c88a5115a13bc3e7c3fb1ff240ec18b8f828f9b232c27788d68f97008405a814b02820f0442d46cb8d96122a3e4c6c90d19073e0e787e88f8f0fdc24447c183e608923dcc0d712ba07ac111867d0532084c1b982af24f60b423dbc6370c7a12e23d8c13b08f2128486284d88f5717a42fc86a50fea1e92022c5e9045e01120fcc1f903f6195a3d4c5510a791e9633486ac8f47035c8db479b81ae06c405c479983da09023c7c7f10fa11e3630d87878d921f623becd8d0a21100628584008ef7092c045928d25311de6950808a8eef1bbc353477180aa00b23b7c56d0ed719f432b47698bba0d1c11683288ecf1bac3fd87970db617d42ed87658c6e1aaa3afc22f0bea3fc23acc357056e0ca23a8c7f50abe4bea3a6d09d0d551d1622a91128e7b141c34a472f88a6444a394c6430d411c8e4c8833f17d51c6e16f8f248e1711bc270848a8d9f11bc36746f588de1384295913b09151bb627086dd8a56499c36bc5470da31bbc3fd46cf89c2499c24587830fed1ae632482d08d6f145c35046038a2e12822efc67902f1176607581748b1f17d435645618af20e6424444cf871a439225bc68d0d92187a256c0cf013d121e027842308ef0e1c1d644738d2619142bd44398b921a52207c6530afd0fde37386a6878319dc34843b78a52151a1dac2b1065d0ec6237839b8f021222124c5e504910e4610682d287070ac4169437f841a0b521bcc3a5094d0dde09d83198cfe1372189c2af04a10c4633f82f8861711e425242fd8af6192c35042e38d1a1b6c2f0429f8ca215ec2bc805507120eb2142c479094509fe15782d284ab0e942bf42518cfe04ec17c424d8d2e1a82124c5f50bbd08fe37186a684731e0429582378f3e151210cc67f027613e426b42018ad600b20f1c5290a25077e23881d18f2a073e3c1848a8383083487640698ad601a20cbc6bd0fc505f60e881c1017105e62e4868e82db49fc344416b8d861e5a0b0c2b106510576149862c82b30a9c190408f811e05ac1708fbc82630e642bc412d88e21452095c0130425041e027809c818b48e4870838721a502ee062819f017503160628f15034e3dea062c1a5034206a478d40c181b21d9205dc1a303423cfa02dc05b096e1cbc3b38130815b02b480a83e3201502b61e683d72021010e021809c811f05ac79c408d81a601ae02484da80d315a4016404181d606ac0c48174807f0b847a7403d8a3e1a8201dc521013d00be1c8838f0cad00360ca86a080130034035802f0176029c05280091b9a00ec73080c5017a3fdc760870b1ed2373401e81e31f2900f677b8dcd007a0dcc0d7803f219605fc0ee403d83c23bdc01980e11fd600f479682c905ba085c38b871b23161ad4083830b09e2052c7fc403d85d2073c8c9821680770534035802f001200ec7608f69014a029c0068ef7030200f41b981af025a00fe07081e1011e1bb403491a702ce05e410b403d8012058201dc14d001a01ac0048f691b9a3bdc2438f95007e0b2401d817f011e1bb48de8439015900ee0f0814924ae3cb4122843904021adc37d4009805e029405380bb00d6003401d8009018a02f401e8f811d6601043858eee808301e402081af07823dfc1ec83cd07ae3e1c7be8f830c4e109c2ac846280833dd400481e500823c5c16e854f0e2e485411a824506a6026c0a5804f1f060f8c7be404185d2037c2a7919323c900f6017803b017a031405280a7017601ac006803d1dbe010404680c11d9902360f2831704721c8c8ef81cf02863aaa020cea501c205b476681af06e607941bc808d02fe0864187835f05ae0102046c1af06e607740a582491dc23b8c1f183d70c4e3b5476c829f218a09142c1871e807b00bc01d80c5017601ac046804b0326050c04e812b0079023600680c10119040e1c583ac811b00bc01d80c50012029c05d806b001a0564081803302da02340268f9f0ebe09141a9815c811b029c05d83532512026c0468f9e82bb00243b080a0820707940818efc82b3079408190388077) (ReplayFast.packedGroup 6 0x23661eb83d307b241ba3d8c67f0f61235e74883c91d09232e926840c8a1b143422148b991720fa41f5905e9173415c1f6905a9167159c2bd48af8ca2191426c48ad8b96159c2bf45b584f646ca2d8c5b50c8a16c2455c47906f314741bc48a98cc21aaa44dc099086921ce896848e8ce319c444d868f10e6229a44dc67111362122453c06700c2229483183eb1d1d22961e983d11d45228633b868e9137172422a8854913311bc244487b80ce018c23c84d890e702dc33b853c9033019c03180611d3a391c2598e8e8ce319c434886711032018c03384d50cea19e44218831109a0ecc4384819816e0f0429e4731816e14ea36fc6df20c6161c83246df8b12164483e467189fe19c436f80b70a7a17242c180b100ce019423586091fbe41642c890748dbf1b7c338c4ff0a0a137c43691210ce21cc44554671a24221b405b84ff0a7a137c032806310e220641b284fb10f619c41d9887290f70d3446c4819816e13fc29e88710a0a137c34786490cbe19d443983b3123623cc2a2879f0f02072c0a7870b10320b44080888890e702dc29e806511fa24042a2879d213a1aac2c885851fc921c6033806500c63d341708fd290df1abc3aac7550ff521b633c868e90d70a4c1094869841a219e20782ce90bf019403182af05f51cc6453889f0e62226a40ec06700ca1dee2b385b28e6311bc8a185450e0b1e2c3ce46df8b8a213218bc5a312b905a61c38408811703840c08168800f07dc1114001862e092c04581670002001c3bd408b8e0a46ec95c86df0e62000c045477b84da1dea3cbc6db0f2d206e0328225004602e240ac6630d1120462f78418901311e43ffc67f0cad1d9e2f285290ece18f431c85db22f61aaa3b3c5290bca1d9c38c47eb8cc21a223f2c3450fc911de2bd857900aa11da3f2c5ef01121f5e34686c308391d7e15a811305a51c66294850e8de71d0c38c46c1809e028a29cc8370012016405a86f31066213c3af86c106ce182c29c83510bee0b847a1475f8bca214a360c6c10d1e20cc4278671106e0aa400487e500f2008403e802305ca214c13482c1105e157c2b986570cba0cd423687c48d170dd4140861a8a7300244458605106e14e436086f30046088c02c80b5004a19dc11983670ebe1a2c1a88f1f1f8e3eec7e085f30966241a3afc07d00f63edc7b283171f891bce44588568d83216c36080088a73002444588570a7216f44274539801214e433a86c110b514e600485390d830b943f045398b721a3c42d43fd80120b9603c807d010f0834134406f8a0a1a42004c837010e002403782ab05ca141c348887100b202d433a886f0c160d9c2fc83511e860d7e1708fc685cb0aac0e98059016a01f41af881b045e0d9c1a882e486bf0aac0c28059016a01ec1af815f06ce14fc1fe8539045e14b4483453980fa01ec7ad82dd1ecd0d7e44c835f08d308bc489435f8556016405a807d06ce0b967d882e11e5501be00481d3010e01bc05a807d10ee2084172808512660d9c303875f12610b96474808906be016405a807900fa3aa416f83671d7d002603780090fca021c1728763123221dc03c807b08d2208428f8117033511a64748059016a01e403d808902be3a9c16f83671d610ffe2af87c485cb01bc004808711ee21dc49881798cb600fe15488ca8013072c00486c10556021c02c817909ee00fc40a417980121b040bc8805102e205419b867707821a3c26f88110cb6201445c875708aa172440e417980121b04155808700b244dc01fc0b500f623ec29c83fe80131b040438059001200fc89b8906807f00fc0bc913710d105e6155807d00f608bc89b881502be3d6c1708f12807f44dc47d40098556021c02c80af00fa1f5c290817908d21fb4004803f10d6243448a88e1045e114c79782e11f6900fe057846900fe0b94436887310ce114c1fd803f1fa90b96154807f00fa08bc1728f2d05c23eca172c22f066e142c1724009815e11a403f807d00f6247c4898009125e239428584531e320b847b041798d821bcc0bc47d78fca1a8237bc4510c311bce33b88fb0a5223fa360c31f010e12ac1558059016a0d9c29e835109f73cfc1708fc287ff057c1fecf1b05c23d8a18fc52b0a5a2432156cead05c23af2155c023044506962298756810f01bc4598087114a069445742578eee151a0d2c15f226e22a442f87d7066e02d403d853911424a6c29386eb1b1e1a9a043c06f116622940c281d31012021c42f418589f60f02043c15f016a01f403d88a10a7e14b446d8f6c80df016441381cb11ae01bc40440858a321faa037c8a502be1f5c3ff83370cb201fc03c806f00fa01ec34e86f30dee1bf4481887b030a22b41178eaf06423da4789831f04ae021404382ad05560ff41ff8271034a1b020c2c15f066e07fc16782d5054603f4172824f0309240e3eb8337054e0b9446dc22f1159235e41388d710a51d7e1a8875e91af0aa432c88cb86a2011245ec6410dce122245cc5e9103522d629084308fbf17bc3ef48af8396202244ec653059d225e2f388709007145c27a82848fd701fc03c845b08611f9605a807f06ce002a3efc5e911c91f2e1fd850e8e9711c424545d38df21e222a4c7fb0dde152202cc0590f950d7e1178930869f1a34364861885cb01f403d83211af60b9213bc6db0e9504be3df868c80b3016441b835f0fd6))) (q (ReplayFast.packedGroup 6 0x380633b86569bcb14646f24dff82ae0a8c1974b739b862dac69f8b729bfb0adc3ac83570cf21acc17b4df98a561aaa68cc55f0bf23462100c5810af60ea41004df786062eea69ec6ef0dd21b9c335846f0a5634f26fac653220537ce15b8df18cfa0bea6f7c6770d251f1e32d87c69bbb1d641ab8ddc9bcf19fc09d84d69bcb116c2ad4de389e230626efc45b0c51377635982269bb717e45b94dd7889617c43144dd3959e2b942f38dca9ba301340514dcf86062e9a550c30315413736324868e9b971a3436d8dc29b9317243144dc78b86369c2d8872b22b537161818a9e932300ac00b89909b87157c2fc85da9b8317a42f38a8a9b7f036c14c4dbd868a0cfc5444dbb86760d045604db9856e0d5c1954db781121a9c372841a93230e541c389909b6b0eb42bf4d9b809a02726c0cb1916ba366c6204b199b022c626d9c307145d36c61808bde9b5f0c1c53c4dad8bf22cea6d5c30117692896512848e9b530c1c51c4da78ace170c2bd4da586ae0dd26d1c08104d5354e1a383748b8f171c6a943f787ee123a6d0c44f0eed367e34b82b70edd367629582569b370c045e14d9986022f5a6cbc34d1771365619481b502ed364628c824c9b1f050c26a4d8b8a3a09326a8c5f91aa136261818a169b0f0c0c50a4d1b8a5a143a4d3c66b0a5a48b2470c54722161a22440c9a71101237e27984eb198d22564708d1b11be0c0c44a4bf7866a2fda691c02921c131966918c649b0b06d41b14d8386760cd45fc4d81860e0c0c5cb4b9b86062e6a6b5c47f00593416336834d0d592c6659983051629265e6b58b388f630c1458c4797837a02e23a9c521049918d64cb87b08c67190c85245158abe19a468242e385c618cc31a85e10f2e1452171c7e305c61e443a941fb83f607b42bd4d7fa52e1a826aacb531aaa2d626bec47109de34fc16387949af725d419f8b3a902b16ec40a4d7987ba15126bbc6510c8a134a6bac5c10d1135ce17c81b3836603c40bb4d718abe446a6b7c307187535b606c846a9ad70c1458d4d698dde152a6b3c343067626aa6b2c97b067e2d02163c783058e122a6b1cd3f08e213bc0e84d618b8a159c6a949078b8a241a6afc4550eed357611585789ab7115430c4d518a5a35426acc5c52241355e33485f70d5535565ad876716a9353e6a78cb89aa719d42d649a986860cec4d44d51876641926a7c5f71965353651d8301142d352e2fa85f919d535262fa85f91969351e294852b192d35162fa85f916f53506294845520e934fe23887189a7b122425c83c70a8934ee27684e316c134e601682bf0e3b120432b46cf8d9e1c72697c4711a5e04b269ad09d24cd34ce38c8d2fa23e1222696c52d198934ae240813d063134a62fc909e9a4f19241954d258a5a13ea691c307150534863c8879c9a3f06ac0bb4d1d89de123a0acc33502b1346e183830111611b1636283709a0b34142f14d198766164a2f1c55f0bf2178a68bc52b0a8d34562e686aa9a2707b42bf4d1182021c2a687c6e70fb61faa686c5f5213d2f6e1808bda9a1725e419f8b3e9a130ea4683c20f0afd341638a87b49a03196432d8b5c99ff17dc3d24cfd835602e2630ccf1060e31624c9c3350686264a2c4c5891705307e26f8692932f0cd41a1899698331a943e987ea849325e419c8b2c832f09242f28196934f0d0c19d89a691b7236c591833912d925de4bb83430676267a4bbc971067e2cca440c977067e2cf2384c1830e12123a406c80d11020cfc403480d86860cec4064c1185260dd20f9c1f30485303e0d581dc96570cd41a1833b131d2386440888d060a21e246dc33f066625aa3d8cb2b067225da000c2710001069e27c87b080b7069c02d41bf84de06fa203c0c3080d041619c914881c30384082489b91b623823b3c5f50ecd1ea60d887a884f3036c964405f84f2017a380c8030e010306290889a80ef0d3489a407583620302039c07300ee362403a932b1af9303634b817b0052465c87081b50015007e031801f21c2019491a800a8b37166c10148978bde225a1c0c04b07011d4e31e8514844f0adc17b421d8dca1f0a06fc1eb044d029617a88b080670b8406f8033181a479405480a50ea60872606c0330df643bc8bf86d5043a029c2014c098caa0bea5ffc2b106552fee06780a097eb06ec29d4bef80a20492391c72306660ce44cf4beb95ce17b465c48d986860d1454c48b98a2e128a395c67d0ace16b2367c6cf0e55034e06982a08e3b1b3c74d871d1d3d1b3e46c88b88997040436742178062085a064c4cb0a7d010e0648042971f195c1c58b898ade00b25c1c6611c661aaa3bcc32f06cd1c5e2ce90e48d6707cc11e4217817a1de420142038c8a192c32881f783ee08920f0c1e1042e080c359871691fb013c04d48ef91fa23bc27488ea91fb13bc27288fc961f0cec15287c4807702c4007803b01352ace28e84a6956311c42444a258f021e7c2a5439b88e20e6a3bbc7770a952646109857e9313220c1d988888e63120c32b470180c6019c39884d485ff19fc17f41058072060408246f18de21c0248fc57912371944253491380ce019433d85b2921f092c73149078ace15e2481c22f211d240603380630ca2191426e48fb8bee0d343d248f38caa192426e48e587aa0f8473e48e191c2411c1f6904891c30f8c1f2905e91b70f341ec83d720a5) (q (ReplayFast.packedGroup 6 0x2da45ba8eb307f60e747058d2f1d122ce217fce5116862d4c5ac8b5507f614a42278d551c363e4c28940e58ea6039417f4cb9889e13b42a2474399123dc466d90a119e10bfe0e58e511f223bb432e82b71c821d0c65c86b305fe0c9e718801500560eb468942ff8d4e1bac37382b702ae0c9c3e68c81073a4424661813b05fd32e6776865d0d4e1bac15b8697065e0ca40ab83470f9a320465c839d09da1dac23687c68e873bb432e87e30d7a1a9c3758e5119123dc466d8cf107f60e748508ced0e863e4e0ab85c31f093e46776865d195232c465d8aeb18de0d0479240e5839603926f1c4712141316e2fa86188737005401583ac858b11b43b540e58cba0adc3a98e510d2e03941cc8c5b058a0c1c1cd85b90d0e0a7c7c2876b02ae378c7c88ec51562447c3e64f918d4a382c3e9914b189d378e7598e0b18990e6e6f184ef0fd630643e9839b1d89378e7598de29f1318e43e34f859efe440c2bd4c5b8cba1d4c7288dbb060e30e461e8c37158230941fd85e903c51dae2b3876a81cb0adc3a98f85058a0c1c7c48adb18b63e442dc85790ace36a40728a329f233e2418382c515b6316c277865d18313e261838e271b5228cc51a80e581ca28b2162c3410676396c7318abf15860fec1624ec59d8a3e1e2f385e915a51f3623887cc9d673acc2f385e915a93ace64285ef15f931862df8a5498b719746308c5b18563acc6264f138ad615a478940e587f603927c2ce511b653e0e7bf85790af60e848828f129ed70e842bf4beb9c822d0419e8a9895d32fac2f285e915d133964f6830513e1025e2908017012e0ea477e4ce189da2f7a65cc65d19ca2be467083410f5532ce6598cb892030c0c2778f6a82e305c403d856b0ad224047894f81860628427bfc6530ad638c27bec4f318713dd6195832d057a08f27b8ccdb08e232c27b7c48d19612d767b68b7909da2d727b6c4f309e22d527b5c4f117753da67b18f6594320c0451e4f63860e0c0c50347cf80f201fc05787ce9ea311bc3e34f4f9ea213b42798f4e9ec33c2c1944f519ec213c47a84f61993213ac6584f5fa1c616c27adc06300c205527acc07b004638c27a8c4e319953d1e0588f469e9f139c64f4f47a5e211ac2164f458a3e045c28284a30c8e01ba79cc52916d93cce545833d16613cbe547833d166d144e2a28d210a253cb6295852916bd240629d89009e572a5419e8b3c9e4b0fec0f14f2393e20cf44e94f1d8b82280278dc5ef16953c66195832d00fa3c2a78bc07b00fa0cb2789cf0b005a05cc71847438e86336a785c2bd057e00b2784c07b00f2066a782c56b03f93c0e22a90909dfb43842194e5b8676396a77ccbcf175a1f8c3c890a09de317d43368ef09def0e940b44ef58bea22a2408c697057a15ac32b47438cba33cc6448b0107f60d04228874310213bce1fd87669923141434a4adb9922179c2f485e515b53bc63aa86aa8f4b157c2fc87690f493bbe7778ce30bd22bda777c5e50bda2bd2753cea70bd217945864eed9dda179c2f48adc9ddb2c2c2f78c929dc7171486d4e05845a3812770c5c50d253b7e2f485e515513b6629584e90eaa22a276ad22911513b362fb91129d8b2bd42f78c7c9d7f2b242f78c2e988714ac6214ebd86022f3a75dc4510c39089e1ab82268c6f17d41fd90ab0c6e176c11683470c7a0cb40ab90a09d6b30ac6828bac9beb15e46fa85809d670fec0cb868d0fc608b436d909d06520d1c31b45bb8bee16ec30c4e2ba13a383a5cecdb106060c1c5ce4e1984421c6687185b28bc314a43b38adb1c322c120f1c7e30f221a3436d852903c61c640ab863d0c721784916822d1c553ac687382129a3711d468d4907874a241a31bc5f50bb618dc3564ead89e6170460c4d4198a2317c6a04eab8506187265fd137197d0e561ca85789d5316e42be4ea799f617b45854cb3994a3a546594ea5a20615fa5c7c697005a0af45c74ea3889e1f92648cea3192217bc584474d8fc619a42fb852b0e993a8e2f585ed15b13a562948d569d2312e438987949d13055c6dc4e0d9c1a314273fc04b013539a6294922c9cc70cec1a08ac892c70d044b148098d2e2022730c341158d396e1a08ac49ca3147c1264e4d8682259a725c5291c1d391e29480769c830cec1a08acc9c7319f42b786569b6336c462e4e358096033404d4e338a5a14a46654d999b32315259dcb3b067a2a4a59cca91067a2ce2718c23d065d38b6227854490130adc404416d8cb205b2715c347065938a61f383e107aa4112713c5670b8615e2710c67b0cad060e383818299db370c6764e1d8d2e0adc33c86569a27344c11e4e1b96a62a345aa8b570bd214a47094e198bce384a70bd10d0fd5385615b83309c27370c8bd8e0e9c1b0c045e94e0988e237fe2378cc29b7b36f44a8833d12d9375e19d83430682255a689c56b1a251ed63558dd70a89178e238865b0abe17e43348dc30bc61ed43fa87151c121ab25b9c7910d7a2dca2f1c55f08e2196c3c987b325f604b46ff85e281cb196c16280e5068217a434683070db63832708c7fb1c1f17e433486aa9c1b370c6274e0b88e21f1a6bec39d0f8d358e1818aa49a2b0c0c55142c588e2198432d8d3f0a52358c6be86eb058a1fec68a86409afb196c69f8d7d215d38261a382a30651381e22d92389bff08b46ff4e0582ae0cb2701c0cb0135) (ReplayFast.packedGroup 6 0xb162e3865d15f618f456d86a50fea0b142ea830118a1175629485d48c7b39442ed815715f22ba477785290f9a36342ea45db8c7a176a57dc5c71ca2197457d8adb1542055c57c4afb856e3e140ab80971eb219e47288af915d23bbc29487cd0ce21e5478987830af20e6460f8ab095f31a9435387bd0fea1bac65987cd19c633746288af50dcb16f478145c79ca21a5c35085210bbe171c75f830102cd171e40a81570cba1a9c37586a50fea171c3e68e0c8b8f329461e8e47177d065e09680390b7217242e281970d360d0419d8e6315962b1c2fa84550cd2444c2948ac2832f00e42e48753032e16e409685c70cba2b6c35287bd1a9a1a8e2fa8d5a8b8f39443a98197007217142e485b9025a197415b85c702ae1a8a2e3cadb0d4e1bac2e386e50ed1171e2e38dd3159e0fec5704af186ca0caa56ac6710a5623e2490cae91dde17942f487cd0a522c14480c6eb1c211da63e689e08dcb1f8c35e86a70dd60af43e68a6a8b8f1f8c35e86a50f7a0af46a48cb518760a0c30d4197807217243a9846315b617142dc812d0cba394435287f51966065c0ab86a30fea171c30085d5058a1494294834d1a82338a351ce51056e0c9a2eac5d50cda01dc62f86aa8bab2f946ab8be08b8f1fd42e38af51592391c55345c78fea1ef4162866d226a1ab42948c5f1e06338a162cbd317ca3a545f041978d4e1bac3e68a6c825b00e409685d5102a1d4c7598dfd1ca21da4480819706822b545718aa5054a2bc432e83fb058a448457d4197807204b42ea8753102a1da44808eb31bfa197435286a70fc61fd437586bd0d4617d40cb86370cba1a943fa8bcf0cda1ab434783471a4d065e7288039025a17543a988150ed2240435185f50cba3acc35287f51bfa31a45d6866d0dca1ab41a3832d18f208b42e3850b032d1a8e32e80390ea63acc3f186bd025a20543b4890122421a8a480ceb30cba2bf467783410d4a1fd434786490cea0cac674834719fd1da63b4834113c51da601c85c50b7204b440a87531d66197435287e30f7a1af453a8d4b0d4618643a1c45114891a8e75989008bab1d4c7598e5b025a197401c86a3102a175435287e90d4e1f8c3fa87830dd61af475988151ca224843b485f515423ad431b874295433dfc15b8925a20638c41cd857c8ed33acc40a8cd9190e240433a8768924331a465786371941175675980390b72171435286a70fc61ef43fa86eb0d7a352c480861b0baa2b5431b8af0920333646438ceb07f6370a40ac5c91b9a3e12351c7531d66396c096865d15fa321462c87e90f061a8c6778283102a2bf462c8cef0506321472d8f7f0cba240411690a903fe15ea480cc59065e0adc5ed48158b721f1622884b68d4739446568c850072172466b8df50f8a0e648848cc68c7b02dc1b28f748bb714846fa83a90f9e3e0a2eac283146904b60e5812c8b8f197435386eb08e24284288852d226e31ca096c1570cba00e47288e5b0ea63acc35286a70fc61ef43fa86eb0d7a20542e3812d0bbe17545788c4d19b231e414185f51d75175633c82b70cba11c48508ad5057a4a4c641412d9cb604b475e8c4c825b197435386eb0d4a1fd4238812d2142144477c8c2b1d6a1a8c2ea45c7994231a485083fb0c6e18f423a8dc3195e176c64c8cab0be2159c2e38e271b4e0ef439948159cb6197475986a70dd632b466b8c5908e214445ed8c5915fa197472d8eb30fd21e0c66b8c850a5a331c3e28cef05061a943de8697056e3aec6778cd70a5a331c2f885f719d217143b58d610982436a3e2c6770b921da634984df0e811d0e6268d05179d17562ea8b0e8dcb17d433686aa8d631a943fa86b0864f0c9c19746c3873a44222fdc5bb0f0e20522f1cac3057a313a28acad3057a31ea17fc5670af90b1623885e3045a145215ec7ab0bf2157c3b4403980721d4c72889fb16ba0af44fc8a9513e608de238839d089e03fc55883fb0f023ce411b42bd80721d4c7288b5d1ca22d4c5a18b5907f6355417f8e1b1b4e0af471380e580aa084a01cc0e50ea600e20cec47107f613b407fc39d089e122420c86c30f0900e672882c5007203fc1a0819d15f22c2c56e82c788e20fec276839d1a6506761a08d15033a11c42778529058e1e84716419d8682371207fc65d01fe3bb40ce8c810acb13b46d0419d8cba1f8c84e86a70dd61f340ce84ed0ac70e74705419d8cba324c5da81e30cda14a4152819d0837175435540ff81fe0c0c0b3c1670bde179c5534167976217a454f40ff8606283c32e86a70dde13bc7058c190a5235e201cce51058a05fc75980390682358c58040398cba0c3c35386e50dce1bac4808bdf191224944908f7119b633c43a182a5073a19b485987c507f6106c7b781a30aca158c01c80ff02ce46ec2fd49019202197435386e706062eb43a08bce858b0b145508bb9060632a2550c51316e20d045508aea96e319745b88cbb1e4a31ba5b8c65d1b9e0c0c7928bbe8a27144c2f785e715cd144e63685e9159d0b166fb8cb081cb39440728b5d056e1d4c17f85131a020b145b881cb1e5d2dc668082c516e21e543e681571b723cac79983fb1a7d2dc668082c50f062ac40e5839d1e650b1654a82b70d2e1a9c35286eb0fa633b41628b7099db2a543e68e0b02ae0e647bf8ea4858b2d141ce914b0f8e0b145b54a959b823c6c54a4513968e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bde2288af695e7113c5794afb9bc212da57cc063016e0d8c17a4af78bd612da57ac52d22252bb65748aec95e70e74276904e95db3d945014ae99ec63392397c5eb0e5d2b9e06290de95cb13ac61a4ae18cf616ba56cd10102c12b5e3348cce95ab31945be4ad38c921a42567c67d0b5d1e362fa878d0fd5095e12b87e2958f19ac31f86aa954f19ac3368bcc9547141c3484aa188e211d464f49258a3e128a490c67b0cae24062b68b88919f38e401648bd89d62d82451c39f094d18fe93a84ba8a2318fc2884861824e0bd240ac271018e45ba3ddca33060a283a3daca2f060a282a3b2c76518651ec633f914c8f2b11fc2b68e208efb36c45bc47698ed20c1c3d8476997362cda3b2cdab169d09ce063861504e645b23a8c78b0fa110661d785ac82d705ac20c47458cd611d4296877d0d5d1c561fd8d1a8e0b396c59c46eb80fe4d22372c6d70d5d02ae05583411e591a8e3b285dc8c7b18e42884637873210ca2f1c3471c091786294852b198102ae29480aa8bb7045c28284a28bab14a462145c787f610622b2c02f0465158626f848a8abb14ec26b4515873a413c82684171dad106e1808a3481cb03942bc43278ce612ea15ec14309b1065e23f90b6831f1c142a3416785060cf4430412d8f3e1fd40cb409788fe195a01cc753012e00e41588e510d2e1a84193818f05a1025e04b8e51025a16e42e285c90ea62b6c15e841b02ce2d1c5ba8b6916ee0fec6ed845116e61eec30c441b96862d4c5ac83fb1aa9059e0b38f39169606745b6416795b627e46a2852902ce2d245a686690e890af634b82b1059e0b44881818f0d41095e3c885108473047c10882d2846f13b411c910882e303f4168412d812e39443a99133152a04b45a38b5516d20e740b884df1bde34ea0b8cb7507f62ac469787850efe055c36d909d0f22205431b8b76825b21b40968b13168a2d0c5a5852909da05c45a684551de105c62948b4b168620548908157169224043e6412d952a04b40b38b5907f6448470d416789da08da096cb53073a113c27688a116be3cb48979108812f059c72882c3025a05c41a0809715ea2b9c0f1c529033b0e7422784ed01ff44bc558409782e2059c72882c30072025c09683410d3603fc570852907f6384c8908ae481ff1a6c0ce83410d3621b432e8aa30cda0a9407f88a115d903fe276839d08de34f429588bd01fe1fec20d417182ce39441618039012e04b40b88753057a19740f18513194a1f8c3528529089e1e443cf929b0a8a327426f8dee83c7078c3e6839d09da1e543c18ab083c7197476284ed0d4e34f465f41978cd614ac3da41719ca20b0c01c8753012e078c32e8e51058600e43a981670bce1f8c3c8909d012e04b40ab9121032e05c452841978cba179c352879f0fc61e446f18cb90cba179c3f186bd213a14ac34786490cee1e9465e41679ca20b0c01c8097025a1d4c436816718da2ec463e8ad90cda0d0412b8adb102a055c0cb42578a52197491687e3068e1e443e681571a4e095a0b3d1210ea6059c15ec15703c7373415e416790da19740b381e306822b3c54f851515a5059e32e8ec50a26059c2f485158f9a11c433682a51ae22b5a0f1c65d0fc61af40f18dcd0a29078e32e85da832f197463e8c6d17621f3423884ed054a19b43ca87150f0615742b040978072025c09685c90ea617146fe8e51032e0d040f189da858b1bbc3e141e395b616e40f182c5033a2782162cae107f617820f1c44f15ea2c245538b030a5219b476641979ca21d4c2e485c50b722b6c32e86a50f7a1fd40cb81e3058a114c62d42c58cba159427682c48acb3c9465342c5889e1974352879f0a8a0b141ce8e0b14dd0b162948ca683c7197435287f50aca32ca0cbca490d4631fc7258c8c812f04b401c8e51012e1a6c1a0833b1b76398c56185290ea62afc1fd8d3f0ece384c3ca8acb158e1e0c22e8e2709be0e645584097832e171c2ea82c5032e04b404b81e2857b3dfc49241e38cba0af456d86a50fea1ef40f1863d08c6178a31eccdf17a2313c2fa8d048bc718042fc85e318a630a422985bd20ed178e6828aa30dca2f520f1c1e30a520fec7078c2d00ee2eba15ece51056e2a840ab8adb0fc61af435287bd0c02118c31e85150bc6113c15e8cdf15e617d475542bd8bf20af483b85bd15ed18f656d85db8d4e1bac35287f502e3078c29487cd07f6383c63540978baa0b140cb812d02e2394404b85db02ae248403d875115aa0e8432e863d0ed23c2c4518301119d1da632e87e30d7a1a9c37585e30ed20c0415e8bd095ab197435286a70fea1bac29487cd1c1e35245de8d05187505c62ea82c5032e04b401c8e51056e3e140ab892102e11d4604b85211e8e3c4c2bc4171856e3e140ab8f59012e197472887510fc61af45748af91e2605c456a4af98cf215e470e839908da307c3e34ae995c20af46514751856e3d6429486a70ce21bac789851108da38722eac1970072448434b80390d4214841628197025a39442ef85d50cba3b1428981670bce17a42948471054a19b455f8ad70ea201da2eac65d0d4a1a9c3f188150fea1bac35e81570cba175432e8ae9060237342f14ae995462f446e682bc8c7b2b846518c371b2e1eaa2eac1e30f9a14a41fd8c2500ee2e9a162c197025a00e42e382c484af1974294869309be095a2e3d1210071) (ReplayFast.packedGroup 6 0x45142564ce981661192672c0550af12c1e02a8b070759338663f8298999f46240ed824b0819039632981ef01c904ae013812a997f0e1c0164c9989e63262601c4f309e2300a650c4090ad20e1c2bf4c9989e2294a55ac341066a2ad256bc015005636d2465c29304d500ee0e5803a84bf296c6678a82832319840b6417da30e232a048d0e1001500ee0be803b0a3e024409084a7031b19541684091807605f4713807904be2b5c0488aed056e06342bf81910c8a1f0465f418d856e025428f80792562081c197818d094e2574323909900c60bea12fc03b0a3e05f412f857f0ca22cf608b84a684bf00ec28f817d022e129c32a804d15da2be401d851f02fa01e425384a90c8e42640f5819982960bea01dc03b0d2e097c158819905a1158e580833d0ac5065e0cb87fe8ac732246588cdb0bde158a0cbcc85032d097e01d8697043e05f4713807915ae025459e8aed056e097c2bf81910c8a15a42b587c105f6305e03181330059097e57682b716f22bf42dc809904be0ca41a3895d19ae19843d88c98967b024404c8697043e389c2c0826119c10646197819104992b5e34b821f007100ee0e6803a958f27ac2f48e1314fd2a866598b3c813f1974680405f8cd62b5a01dc17d01ce01e404f803b09be2de4433804d021e018c08a81548077027c02f817d00f22a84433804d021e007c01d86a095432bb402f817d1c4e2b1c2bf85810ca615ac2dc824117c208945504be1844a1ec2563caed15f2027c02f817d1c4e01e402682132562317c2b581eb0af216e43d88aa195fa142429b8aa10baa2cf48008acd19ca2b52550caed15fa32cc52d8aa119420d1c1a582f5182e302c5f08127158d32866598a5b15aa196c36e8c0b15de32845b34ce5845e2fe2671c4df09aa3d3a3ffc2af0ffd027e015805f002e05f42b4857f0426389c5e1809e98bb0c145d0c4f11415108e3f587d1213a108c5c1914718ba2e825e1d2730c9e42d2203ce9d2002407c2038fe0895b1fac18287d114262f0c7158a14813f12b404f80cd18d13076735900f079a404a02fc17d1c4e039c1228099183a338c10f864b0afe102412f82610c16110c005840d082a11341b08d3104da43942eb82d7081610fc0f2805f242e08d2671c17d10d202640be8e2715fa067466b830716ba32ca670c4650c5d33761e58e8c95432a846ff4cb5954237fc6544c1d813205f471385690afe08341308c1d196a087c326864315da48e41cb860b001634c417d813b078532d62b4817d0afe08342bc8e2716f216e404c87f0983b15a40be857f04c2389c60e4b3d8fd62e0c3e88b3d213a36a47078a3699670c1c65a8c2b93fe17e44fe47f195fa1fc40ce4c1d8c9e087c04880990c1630720cecafd160631045198a2d084606723f8ccd7196a1fac1838c2b0fa232cc1a587f099af296c56a8ccf94e20b1c5264cb39e7214a42fc8b6a82fb05f434b803d1965331e324881d1e1532e65df811102e6052c07d4cb382fa32cc2e18da70d2e087c65c8038996705f434b821f007205f434b821f009e026404883ad0ad2331c659857a998f05f42bb90ed0b72013c04c83ad070a1a5c10f839915da0adc1c5867f1e9e327456a860b0a6e29fc5388d5114cd330e52d84ed14f12d6653c844f1499108e5ac8a3482fb01e4211851b0d42007c0be410fa16e31b40874cbf85ee038c17d4cb981320244659c26118c9313e33e8c5f0cad2d1e5a38c4e8847108c6d3928b0846170c65984230b8602640488c64996b2e1c615834b213d305e60b852b181532ce0f486308f57196c3d54cab870a31b2652cc5d25d6281a650c2a7008932763f587d30f023104244846f18ab31545184c419b6627d2603cc410696301a64cc6890fa2427493386af18aa175263fc0b306c51eae1a587aa821f043c1684c6b98fe27aa3cbd063114a41ca211c0e70f2e013c63580cd013e108c28690b4990b19fc38e4c8393a60c1c4ec4c7f8b7e279244ec89d0af531f62bd86530ad215ac169810f005931ce1c390e098db0acc15a802c98a30e8c6284c5f8572317a57cc06515f131ae3cb81e918d3182c31641e9809e07a20f0cb0109da2baa01ac03503c1121e77b84868f2f1e5c130857718b13196232863098bf0aec016462f8c1618ba62ec34d06a2286a62cc60b0c551e5e04c81690f2d315618389f698a3048460f4c4f97f20d445d24c43889e152a61ec50d0d4130ee2958cc296a7351c5a94c3780da1a823cbc79704ca039c286835298570c1c4f7479780f202448f08796983f1d7c16982b300593076232862c97432e842fc8b9e967b36b459e4be1984217e460e4afd95fa27ea5edc67f09020aec32b4bd388ea14b48a14bc3941e14a45084bbf8a3e4264016811109452ec65ae830716bd2e9e3a7863097372e1c5c44b03960631725c4c5bf146d2e1e1838b7d8b7e27f25bccb5f16ba0c1c5ae8a5b09da2bf25bbc13b05e92dd608a82d496e7195417b4b7186ee14225b6c34b170d2d866708bc296bf2d1462084ed18b92d162788f7c96072d145814b598a5228ca5a9cc990a5a32825a5c52b0a5229725a3c34d06962e4a5a2cc550a523172076c0ed01de195a553c661154d2d0e2e286750b652ce60e48796966f0c1c2e08a3a961f053c0cd4b0b94b6138c5334b098a4210ca582cf2d13f52c0e6198c55033a310257ecdaf1469)) (q (ReplayFast.packedGroup 6 0x3c0018125014e14ac40c867111de018c7aa80651fc20b840c481931f1a3b9c05e80310ee5029e00d800f0006049442488a71106086c0538d5a843719c448480a7860e072c4664003914e35e433880031106242447c80fd00ca018c1838303119a227c17a8227022e0d1c45d8813228e041438387f4800735e433880b70a7a229c42480b100ca006c4038003122e045c40f817703ba153c05384b31fc23e34170815f1162089c46240a780c6139c7aa4003903219ac42480b700ce0194031801b09d241747f08f550b1212d46d5887902fe05dc7c6858d0df645fc145821b014e000c3b94879822e2002403c66b0ce22124032888d110a13a423a8fe11b5621e443e8117100d21f644280b7003605fc0bb8f8d02be21f46dc90d09ab71a4443848a79b6a356c6d7882b1afe0c0c05b853d109220c432f8db3068e1e3c2dc88a710dd36d642484f31afd36ce032806305e936c60af929a9b5f356c6bc4dad88de12e22c4c5910b1136ae6b8914705c218fa6d0c52b0ce1365e16f8fba9af335e44244d8d80ce01940318f431e3e164479b4d7f9ab635fa438c52b1211153e295836900ce019403188711e9a3f4c45882f5061a0d1c1ab873f24ce23148de91a70fea16342a7874902b1361600f86a09aff216442486711af314ac29488f89ae301940318d6785be0b747934d6589e646548a54d5b8cee356c42c4d638202123a6adc82b0cfe0c0c4184d5580ce018c32988af029e0b426a8c06500c6352e329864505f51b2e36586889a8f19f442f4b438ace019c0328b429a830a041ba4923923615fa477c4ab11de23d42708922818b381c0624d3f9ace35920dfc2e1037d2c2604c8b088bb7147c2ed4d3b9bae36f269ac679154534ce023913899df08341354cdd80a60eb266dc14119af0ad41684cb98a0622e2659c60b0c5132b627884f3195931ae6358cfb0bd6324a635c5e50bce32523c7c78f0fd531462949134989701e403f8432987b226c7418cdd1d3d30ee09e90e509b12e7609e82fa96c341e482e83d91d392cf662f8c84967304cc17d4af18ad20e8c2bc4001817e00024cbcb9d132d2a862c0857b0ad20eb202fc66100bd2076238848c833b06ec1b141118cfa16ca07ccf0b154100ee5d08b60803b00ec00e80f9041a43b416782b3021d03e60ce851f01f20e9401e864d167903e60ce851f003a072c01d81111c4e369c2e183a30756081c576867d022e207478480f9177e317c0de814b06c60be2088c19d0a3e072c01d8af115da2be408b81110336129c0de847d22a504460e5801d033a30ec01d851f07462ce41ff83ab15e200b4088819b01e2361411282f49877147c08b8f08967315dc13586a1011a10242864af19ca20672550d099197200b21ffc56b040e15ea07cc697056e2e9c3b5802d01f203bc0cd419d83962bb40ce83ff0076007457c8b39187507ee0fd824287ff1d4c0cec01d00760674133826b03da2a84578419d83962bb400e803b15422be40ce83ff02c630f459cc07f167106760e5851b03392a860e58cef033b2bf40ce8aa1060e31044fc89ff058e27ca61dc5210d4246840054c338356454a60cce331876336a56bd23900150ffe13483ff15ae07ec0874ad784d201f42b88ad71afd2e3e2b58ad6971302c42324b87856e1ec2578c24304cd0ffe13481958afe15ac12140978cfe025a087c24304d100760e58195003a0ffc7138da70b86159c1d183ab15e2048478482d1021e192440e4af195da084c33e90e91c310ffe00e81cb07fe04848a08c5110722164390c30510610ffe00e819500760ffc1d2843313220e9477e43ff839a072c00e83ff21d22fac57e872113d629342f78039140628ac32e834b0fc634d4533472197d62d045668c3318961c8432e85ef089e1fc6295875687ff0ffc0e68afc87ff1fc487483fe8fe313cc32c8b8687ff13cc5c48a2d0fd6113c3ed86ef0baa151200ec1cb07fe00740ca8af0803b369c71380550ace170c57687f102560394109867d04420e8400e802305f60bdc2d98719027e13345c7836287ff065457883fe96f308440874af1a4e62b1e32786a08c6f2ffc0d78af087ff072c1ff81cd16f10ffe0e681cb032a00ec57e83ff183229c456a8a5b17d614a44f58ac70bd20fcc31b8e0a9833072c1ff8aa199ae2bf21ffc1cb013e310460c8cb3146632cc57e866108e214a45508c6b13e2286c19b8da9054e28dc2f483fe9a5f084c693c1eb0f6130660ca824c970f2e1c1838f2313a627cc2f78c189a370abc3b74d1586662a1a572c4f115c9344e27989fa9a0301441094ccf882a333c1e24cef8d2e087a676c9f5073a27ca675c39d166131460ca81211e1233ac65f8c5099d7129c3288cbf094e15fc23e90b698a30eac0878c50997f0e8c23d84a698bb17bc2f48c2e8e3b19ec38e4ba780f601f41974b078bde3682127c07f197d091e1238fe91d92093c7cd4247960e091c1298ec2960f3ae41258f9696070d2c18e417d882a002c0be840495c302bc14c45638ad2471a256c4090ad211da211cae11ebd097e4c88408832b072c28f851b032a097c5af8b7922823174661425f8396146c290851f04be0654290851b0a3e072c58380390ac64504581851b18b216e42568422960f072c88e4b038b862e9a2b1c5630fe3389c5838da68ac731642dc87f084bf2c0c12f8562895b) (q (ReplayFast.packedGroup 6 0x37d2761c79b0c613b062ac874e9d7f04ac5f74e218ace38826b5c5c90af534be1538335059507de0fb82fa95a72b4c1674197855e065a68dc357056e09424c7c35115791ede09d90c3008e317c69745438a86355a3a4c81302dd056611781588d9711bc33286ca8b2f139c29387568a2319bc3db8596863b1fd43a487930a220c724abc98f12ae0ccc4aa498f867a0cdc4c74cab868a0cfc56245dd868a0ce455e444180ce32aa1fbc65b07ed00be01790e288034384217431b88821002077c0ef1ad509de2ee82770635233e1578d1b119d3af6034820d0afd08fe19c823e9d7703ac0bb4d1f81d6347a75cc0cb00960272723c20d1a43391c20782d2973331b40488656932f2db45cc477d932e1df2287c5471a42143a3a3c349211e1d1c1b84eb589de05b2758c4530c3103c61ab8db901e20be2757c2930c613aae63682d29d4b0e9c55948ef91de05ba642c2af032e3214127857e9d3b11fc1de84d88adb15b41de85ac808f014402381549d330abc3d84e95855e159c0cb8da6825f19640974e89855e05bc8a0837505ee01443dc4e6b8bd635f266ac451069d32f665e852b19a933662f08cd89cc7191c32a82f88b330ecc2cc4e5b96460f7c746416b8bce0fec0b587ca9c5701947154e5388f2370a725c4f90509391e1d183ab093e307a6dbc3450bde36da720c22f05520d4419b831a9c730cdc593420b8416048c1694703819e026a21dc6530c8a0bda0d4c43b03521c0a715c1eb0ee130d627484ef1869386e1c287169c33119c28c846a8b57035c1b982988b4b16942d586569c2b18942354dcd83f2090a059c0b308d503d603282ef0cae0e2c07a909909051dc61c58770971b03448f64b2396463a0c1e9904e96470f1c1e68e968d572e9c19b833d1645131e355834d06962e32260c4c70982195a6b3cc5f0621349609f867f09ad2e9e19d8341066a2ab2498c053024924ae51b830713f924a63e0895d04d123b66b384fa916f0cbc0da832890ff155c3a741d188e20744287484786a221ba0bac0f702e9210623a84b8904f19743f2480b87ba415a402c50709fe14da3bcce9907b2416200cc92b109e209c3bc8245003200440118da71016084a00cc805107620144138019108e0cdc18780b500fe01f403d88530bd208bc1b1834b1fd63d9c285922a904f0064402882711da20ea402c7791116209c3bc888b0b7224a40048931228a22dc08e880501fa211c00c865910a621042f4847110fd24c63bc888b1256004401182131b4e213a494c01100460ed44948ba6925716fc00c48ed85ca20be183882e912f11e471048638242218a43fc687039d217644b887f066e217246ec6070e55203e407886490c7147c784480b876a20da402c3b510c6202c19b880491a3234427284ef11fd234647684e911e12326229854a918711bc272848a916f450429f480f901e237446888c9116e08bc03f807900fa01ec0448ec11d5e0fec0af88c290c70ed41a2833905ca218a45fc51d074a312a44bc3350682218a438c2131b4d1f7e3ef889713b51b1619986c4847f08fc08247798032170442b453f876a0ff229cc51704990cc62f28930855702d403e807b05560d9419642ab80fa01ec1558e148033006442d42ab816a386200cc871016a14e403e807b0b720d9434786490cee0cc405a853f004205041b28019015e0aac41d8833106e211c42283491a4914e62dc886d0ef2448429c4779816a16e4436807d00f63c5c6e6877888d311a445f49298426194c2bd491d816a0d92488c07900fa099a471c92b123a24a44888ef311c538661b182b7174d384678b8dee876b01f403d83b49c1b214c10d822f106d381e303845d0c153816086813509f2055248dc51d074a246c12a4dff8bce1a92683c3ab1a0d37f613480cd013937de2b5820704a937d61a286a49bdf222c0044de183b214226edc14b05f1375e21381069ba704044a341f5844607d41674dcf9ca60f5c7d24dc5841a22ca6e1c51d074a128259ecb3d00593706132817c9b7b11e433f813b09b136ee29488a88c7f19ac31f86ae9b6b146c0bb4db381220e1c005421988f208626d7c8030a2e13d402984a09b5722646d0c46f22311f2e23a87ca9b2f04ec0aa4d7f8a3e129a6b8c5f70cd2444a5f9c07d22492dce3238b728d572fcc1a88b9e8c7b14a484e87910c7a1aaa6adc65b0d491a4e28086929a83011c75842ab855602e2136c24b04da0a1a1dfcc0d077d349e07a81409a1f0e8c0164b9585c2365a47cc5670b8a15ea477c2af00a20b422cdc59b12ba15fa262c6e1098a0582466c8cd172a0c1c58948cd860a0c0c59848c5823a0b5245dc5270a8d22c640c8c5f0f6121f6110821290f331b48a848718b7221b240cc56d077a16ca40ac46f09ca343c2454813855e349c5f048078caa192426b468b868e1ef434547f9887606a440a47738da61fe23b6c3471a811bee4fe86f38606284a2c4c055049d153e0318f1901e200b225ac5eb14910a2e2f285e71495086e03e807904c6209a052c7810ed9000e42180a50006229c4158849060620c429584df00ce019403182f51aa20d1c933878f0fee16e43ea85b3017b452c42640a59086000c26f80b70a7a21240328063017a21c42a3879d213a499c1a38d71014902f66d088488007018c030800302a9029e2f586f2800702dc29e88490036) (ReplayFast.packedGroup 6 0x3d0404585290a1e238423a8bcc81172a9c5eb8bc50a562382019c53709be03dc3a88f41006614a41d78f7a806702ec242803301150ebe294815f0f1e263207bc4fb0f9600cc296852902be26d2047c11d05aa449c32a81b90b720ad4329808f0aee0e5c85b408f81be13e426f811d224e195465c80a30c9201bc15a91411f1a0b5489483af199e206407b81cb06ea05ec29b822302c6052c3a8808f06a21f2c27d850b00651f2e7ae82e11e291d46553875118322f345da8bd70f962f9a3a8c7eb0fb61bbc3a88bc51a662f3a3a8c7db0dde1f443c583b709722f1a1fec11d06fd0ab632986490c9e195400385b2837304748a0912907f9037e08e914105aa44a47ad80df015e01648f6815481bf047416a91270caa129402a82b51f1a343a051c1d9224e195408e8f93094a13e426f8ab31afe3e448949141106e192403782b50ca63e3416a821110d215e405188350b72037c5108a1f0cca1a243e987930ca619543a8908d075e0fcc1cb40df972630044cd8c0b182a2af42ee844f0a4e02242f780df1a86165a06fc46319d2170c0a080df03720ab27c9c11d05aa01548948837224e0ad47c683a3106b20d40164f91a252288a7c6c2b3224d247e1d2851d123d3dde1a18f7681a303440a9806b09511bde2f586f690231a5c4088d38892f03b424b8cfa9f0b15ac0f5857a937726ec29689b48bab306458283070ba93e0e1648b048c23184430b902299fb01ec67e4caf99e613c46574f7f8092034426d480b8796202a7bed05320be0f1c8374f779ac604045934f75827603d27b9d0a31d753dc60af87449edf02d41da8362915f19fc26c88af0c9a195404b4b3da132129a04bc09716793d9e25984b1202d3d965068a31060a299a7afc67d1ebd3d8e63884a49ebf0abc17c4f59867e0ce450d4f559272253c182893c9e9b2a144f5828314793d1e0d8855a9e872fbc498857e966319e4037442b8856041a4b7c96f06760d0c4ce496f96620cfc4b7432586720cd44bd423588c218b20f2c1e504ea08d20bac1b5064a05d27a0cbd907662f1a79dc37503aa46da79cc2e11e81255619a89548dbf1b7c7f24f339ffa3b94125901c9e5f41c430990189e27036c2354f018a32116c3188431019a23f621888fd08593bfe04c8efc9df7138c88480a507dd3b463ce85449d9f370c32882549d970aec0414ec18be209b26f5cdeb0fa53ae62f383f69a4b11e472584f90b4a31c41c284a08a6b14d46924e918bca179c5a64e7d8bea17941a74e738052005c0924e2f827a03ea70fd0e5115d074608081d0800306040004e15a20e24c26fcc4790c0537ae3c0874a9baf356c3cf844f09da152a6eac65b0cba2cca6e0c65b0cba27d26deca2d1b5f0c1c4f94d9388b618c203bc6d700ed1d961e087649a7b2ecc1808b4c8ecb23343b2487b914e21ea697c64909b1174e24785d31a5d2c9e2e982ca9333192432786551b9909261248335068626624c9c99312e6264c19c8b26897311d429684b89a672eac2958e2c9a3f0d4489a47518cca11d429386890ea212e245dc7130f4222ea3e5c4751d221f2a0b5c527089e05aa667c4f921c5022e7808f7b01163b4263cc45508a231e2638c10d023600b2607c0d9236d1656334859497e7138c69e40f1857603c2136c66b1bf102fe05f826c96d31a5c6e041a189fe365a000c1a100012c0e28b8f129147036c70a456d8cf615b2411c5a90c091aae12286aa9033147445146f1a33a333a375c29304c9169627c8dbc88d319ec40c419383263ae20c4c1891a3d119623c8dae83b706bc06c86eb1046007c8db80191c3e01ec6c990bf1c5e142c34b91a51bd601e45f9826703b611a46ea443d819e375a20bc0611a6509ce21e827282cf17b40b3417d8d2e05f2209c333160503de1c2838f094d00ce1dd851d0a3e12640198e6f01ee39c41e383cb1cea39e467480d908c60774313837481ef43fc7398ec11cea104c07b4033893214740198efb07be3b0477f40338a3a147c24c8465090a2da473e84990a3a00cc1ef83d31d96409487f9027082e03de638852b18f100ce242851d0a3e12642488ecf0de200cc8148f731f3a33a406c846302ee303c608812a80670f3479781ab02ee00a407b8ec11e7640c411985830b4a00cc7df4e7d8a4a44c416882b502f602ec73e83df1e5e022c767cec11d9d3cbe7608f769cfb3dcc0458eca96d307fc16a8b6888cb032c6cd82d51cfa2da477d83df08ca3bfa73ecf9d07be11947d04b6985923cb45b446f18346022a070c0cb020d022e04586f101c133ee02891389813191c6044b2399f62c8c1eb83cf07923a0267dccfb1cfa0f8c1ed8e8a9cfb41141f48e7c99f733ec8234f2b8a2e14042ad45658c8a194c32585649e4f04747254f25a32a1faa78fcf891d6921be295886e8f9b057c3e64f1b8a5221ba78cc5f710e93ac62f58eb08b5b159c30385ac83fb08840fe41cf8cb6073a789c50109453c2628b8501227a349e69387390945095e0af82569df3159c12a47bf86da1efa77bc52d08911d0627887409de313f426a4eef8d02007272dc3a51c4d36a61cc8e2699f7396c82b4cf98b8a21b23c6c5e50f192b5656a8da913fd33de67b8cf90bf233ea67bc5f50bee33da773c67b09b13b3647788788b2b157c2fc85948e5b0d14044872d04b13b262b7824281e703cc1604ec58bde)))) (q (q (ReplayFast.packedGroup 6 0x36cc22180dd0892438c178843f00b60fe2175cb431c4e369c02a867d003216e41d6829f220e14247a783850ef62e34223876b101a0bac60880e49687389c6d380550ace19f400c85b9074a0e842848f4f0e3208845c6802d088e03b48a08213167b3abc59cc4250d4126264c48e271b4e015433e80190b7220ac1108b8d16722bc4702802c9673369c00c8e2700aa16e41d6829f077a0ddc3a788489313389c6d3805507420064376825106b62622593c39d0bde1f1a57cc5e707f6372a567c60b1bbd2ace19d8b3a955b0d0c08081ce943f0c1c5b149579b621e4c096491792ae245c19c8345155926d63308890925b24b41a0833513ad26366e98a52931300644b2c1d50171071e0e380b8925b27bc19b89d29243195c34f84a28763143437843a783721ff2091c3b10fe9044e0918112873f14741d384a309420e7c42c43a78a3a11ec0dc8859074e12a248bc33f12ad244e42f84a692130adc1ab8d731b711cb62f7872c8227044c016463f8a5a11d417b82fb068e049c31f490185762ce247ac52b0dc923ce2378101164e122a475c47f1069233e2fa8eb0863b0ce41a88c510a52057c18e48b189ea37e2457c15f0fc646ac8dc48a783f2090244fc479106909fe08e827e912b04748a042a19866066a131c2a104c522361328269019a0a8224bc72105a1000e00184969113000c59e4885800622ba04bc003012d220e0018f6290f7000c79d481180062042019c003006521e60018d2490bf000c67d4859800631c23dbc0030f6d21560018c0e909b000c766484980063b0a421c0031c8d20fe0018e94907b000c755483980063af2077c00301dd20de0018900906b000c490483180063482415c003116120960018b98903f000c642480d8006233a3b8c0030ee1200600191b68fff000c6b347fd8006313a034c00300d11f760018d388f97000c7b044c5800613123d1c00310f11e6e001879a8f43000c63e40f9800603e2127c003049d1e3e0018b78832f000c0cb46e180061b823a8c003177d1c860018c6c8e03000c60f46ed8006317a338c0031e15080600182008b17000c3d1458980064dd226cc0030b150ee600183b8875f000c88b4379800642da1afc003217102e600180b8805b000c01641b980064262050cbfb0142033431640bb855e00ba05bc8fd0136005c87040b1873e453a051c003013213ec14a852119fa066a033c221159d01966ba85c10f0e1bda031cad300c3053c16a401f8aaa1a82001c0030b1219c489b8d78803711bc0e7400f841a2272001c0030896007c0588859001e21242358b8909e61a84212854b0f421f548a58e271099003e001801f2195000e00780030a2e3612001c00f06be216400d800f00c2018c0aa84df016e072c32c884900060b5416880a30caa200419c820d104a2c1c1bc883c8037003c1af800f023a000a007c06700c2216403280fd001e13642c488490a122c8c36783990aee16e441f8d1d0f02000c0b787d30175003e032800f00ce018c030801b16461b3c2bb82cf0caa34ba00dc14f00c9003e05b801b001e072c092406580c2018c2c481550a12137c424885900ca0ebc17a81b9068e149433086e4875f0184031815509be20c4181882b05a2355437685250e0235942dc83ae8e03149479246ff8b9615e21afc4f906be1c02287c50f05a502ee05d86888ddb019c03188f28bff19b41a886e48bfb0ce46ad458983b202da2b0c5230d41143e32a84a689f7026413544b9869a1bb21d7c91310990d7e08e887a8373019c032806318120c6205ec121031a35fa05bc839075e06e405b8af9029e44c205bc1b9016e20e425c8af9226203f442f865f00c6019417a83471a8e302400f8d510ffe019c0309145225202f440f8909125a23d419f83b308de138c7468fd11e960d7c24540bd80c60194604801f1aa21ffc05e84d989e213ac47540bd80c60194604801f1aa21ffc42180fd1a8e20fc46186e70fb602f225cc839075f1c8405b8858837302dc033806500c6225460481b9075e12e400188a709b112e60308063016e223441c87fd00ca0bd41a382d700ce13ec0e68883101a13ac57c8df3111226242df914b1d1a3d2c84f878f0fba17fc2fe85330dfe47bc1b843af816e20e4183885886bf1dfc3c4909d0dfe1abc1b88533037d06e60318065016e225417a83471072137c57c8df3056e0bec32f867f114e0d7c183892d1212140c1d988f503720ebc3bf878b0972245a1d7c46f0ac10d7e26f888d1112220c2df878f0a5a22120dcc101039a207a05bc06500c602dc6048d511c3a2be205bc831016e0d940dc88390b922d0c42a8609069a019442685f706be36320dcc0b706ca019c032806310620ebc0dc850f07b22e5479b450f80ca018c0308e5705c238fa1d7c06700ca018c03083af05be0b7471d83d91e4113ee0328b8715f10ebe032806305be0b7479443678a2e156a0dcc06500c63ce47e240f789ca226206fc96506862a5a05dc6650cce227a047c3370672259a019c1b9224e0ad432a8f8d023a0b5401984a700aa32fc01640338066037c8938653093215e2019d129023a00cc8a0808b83860d9a019c5b907fa037c27c84df023a449c32a8cb90146192403782b50ca645047c682d522520dd41118163011e0fcc22c8589094e35fc559928902f607540a586d90b6e2a9c01983510ea2) (q (ReplayFast.packedGroup 6 0x84c8618386894f00642dc841708ef181c2b6441780aa1bb41d6825117ea086207dc5b91166159c2bc80550cfa1a0400c83a5074203ec7a787190a1208841aac417005903ee00c85b91166159c2bc805507421bb409d8355025612048a2810b01f50d5600c85b90ace15e4459805507421bb409d867d005a3e1417d41c789e632ba062cd6d008f011c00c85b9018a145c5788355038e0ffc175c1b910b232e20e3c0470b720bac318911d0b7218c414b8019038d0d5600983ab06aa2f9a1c3cf850e310bae023845b0d0200745fd844b0b720314578851700320bac4d083990af216041aa86510ad604ac08984a686ab16e457880190af21944325864512250bae23085b915e2006433e8e271b4e159c02a915901720bac87187190e56088431281b904260e9c378882485d711e427a8534818b011c2dc8355018a1a0400e80e305d632ca1aac047018a1a0400e85b901c60bac62c804708c203142dc80e3070e47b4256850d06a90e1e0238019018a1624340801d0b72038c17583ff044a15ec21d81b70c5d0bae2dc829f07fe389c2b3805b08ee367c12182eb0c6210f413342eb8b72389c1c2872b1b4e2e3400c86250b16002c35085550d9d038e6ef860b1b260a4c22d8e271b4e0e8485282eb012103162dc80e30ad215e41cc8387008e1a0400e80c51966112c4d0c6590b7e27944a487e5148d038e340801d008e03141c380190b72016c32986450ad6089431789a10c62118407182f6934316e41c3805b008e1a0400e80c50ad608942d5843a901b04044a44387808e1a0400e80c50b722b3a062c0191c4e369c02a80c500520e841c4838721861b044068b8d13130ec400540c59b4e159c2dc805b1b263c0494480c4912b2b0c1a289a0909b04f40fb47378b12099a1aec13706ba0bd2399c85105e913960998068892730d462284e5187103ee07d87fc882f04cc5c682f1888e0376076815481b319fc61d405b8af21ccc2bd4047808e225406e805b173501266cd8266808f011c2dc829f01ba016c340801d00320bc42498133027604dc39b864b0c8a15a403485650b720a7c00c80490b02105c06c40498092036239bc4930d02016c06e80470b720a7c178801d027616e42bc82890af604dc5c680d889271a0402d80dd008e16e414f82f1003a18bc2bc857b073601541d68385044a0bd420381af01b3077406c86ce85e3007400c85b90a1204ec39b862f05720aec15b82af0af215ec7a1805513120e145b8822516ee31fc0dd81dc82d71d3c65940dd85e216e4340801d00b6011c06e8493109a2e645c4839902d521362dc8af1003215e4328856b1105124e24981432281124e2dc8b99109a430c07284930e6615e2249c5b90c8a15ac249484d8af62e3c3298645092721340ea837318c903765cc85b9092600cc31785790af62efc072849f0e520372317c6530c5d124e2dc8b9909260abc06e86430ac1124e249858115423854024815489273afc5df42f18b72016c5cc8b890d0214240a5849282d716fc1788a7b14c229ac0b58a4697cf00642dc85810af60eac03444938066124c07280dd0c8619145ebc57909321a82249c5810af6124c32586530c8a07da5c4c7490e6e07c632981f0846300642dc823096a703f41fb484d844a0bda317c64501b908c60168069238d08062c083a1040107c6072857a808f006402383a107521bb402d81f105121a045c38509003a16e442682310c5e04dc20386810a1200642dc84d90d9d18be00c86ed109a2efc317810b06f118be5df8b870b723afc1ff80190b72089417a81af03ba136414a862e909b00642dc857b040219443258645171108c602385b90462101e8ac81630c6108c6340801d008e0ea400c83a1109a2e6495781f1170e142475f8bbf026e16e41098f8500b60a2416b86cf06d20e643408f4f0a12183400c844b04620ebc2038b530b7e0bc45e2c23714c12efe5c68154909b08244264b99803216e45caceaf10aa304206ec0dd05f5011e02d85b90af21914329864b0ca200640238069171304cc0fb404780b607c42dc85810d022e1c284820f171200642dc8047026e447426c862e971316e42c085790032011c09b895d08760dcc26c8630970f00642dc891f95e20e9448f85790ad621625bcc4f91ca52d0e2b48e1e83e300640f883a107521bb402d85b90e6d2626376802d012e120407dcc0d01f51cde5f085839f0a1ec226cc45f017107c62dc85790ca616040f8805b17c10bc62df8a7281bb3e14112405b8d0200747138da700b6037407ac0550ace19f400c85b901ea2bc438c86ed04420e9c01681b910b2020e606808281eb01542b3867d003216e41cd83ad0a123d3c1c2877b171a111c39b8f7502a903767138da700aa0e8400c867d0b72159c02d8719044200b434083a51e9e14245c6844701da03d40aa405b8b7219f47138da700aa006409d805b15e211e427c82190dda15740dd825080b704ec34080dd0b72016c7138da700aa00641cd83ad053e0ef46cf86c71dce2dc40ce8313042606c426c879b04cd037600c8e271b4e01541d086ed0ace16e433e805b04a203741758bdb1c5620aa175c6970d3e43841b186310862098495140dd8032389c6d3805507421bb442a825080b7389c6d380550ace19f42c182d7003216e44c48b4305d62bc438c8221171a0e9c016853702d2) (ReplayFast.packedGroup 6 0x1f8c8d5830313fe2a5c7208b2c81ef2f945548b1f13162e440ac815f17a9000e00180470b7237145748b990007016c00c85b91c4e369c57883ab000603dc479820905d503de0ec80038d0e000c02d8e27075616e45788da70032011c07b8cc702c2011c00c856700b603dc34b85b915e2389c1d58cc7112e1a04001858b003a196469d82ad06062a4c58286a50f3e1df471688cc855b159c02d85b91c4e1a041cc858b003a011c32c82fe81ef1a04001805b1c4e0e642dc8af10ace162c00e80470cb2245c15680f70cc20bfc8718dc70be2011c32c83050d5a1cac91442ff9422275449c8ea314110ab60018681003a389c1cc85b900b6159c2c580470cb20ab4181877d060a23345448ea312d90ab6023800313da0c1c50340e58e42044c16840039c4e0e6402d85b90ace162c340801d008e1964019800307ce13cc4a380e5060627ea072caa50fca2eb2001c0e500b6389c1d585b915e2369c00c82ad1b4e016c01985b90ace162c5498e27008e000c2d885f1125a19641818b051da9039602d803300b6389c1d585b915e2369c00c80e5055b331c880832906b20ebc43d40e58b72016c340801d008e000c5088939141e28144ab8a0c8007369c71385670b7219ec23c84f90006039449040038b722bc400c8003080e111a02dc05b05fe16e46e282ac85ff0bfc02d85c114b10bfe02d80470b820bfc234d08314750bfe17f81d305fe00e402d85c1008e27a450b8a8102f228a217fc5b900b611a416185c10d06076417f4683a12a22ca17fc5c108d2016c17f8589929a0d144f442ff89e2170402d8567003216e417f8209042229dc6eb8a4b238e1e8a17fc2ff07322d4c16a453187320bfa234c05b05590cbe5588b6e81bf037c2c4834512f10ab602385c102e3285c1818f1c80b7011c2dc832f00b63714574405b865e016c02387b480b71a1c02d40f79b4e082471380550032159c33d82ad01ee0d846d9865709021dc207bc6971b4e389c02a85670cf614c202dcda7143a08241978e2707321a0400e80470b721a0c7aa85d102e2088c02d8f650b621c6407b85f10c921dfc84e86ad02c344040b09103036a0d9202dc5b91b4e08241118e270ace11a4594805a8ba30d1419f89d882e3011c1978681003a369c50e8f551c4e0e640b882b12262440c07e81570e1105c6023832f0d02369c3418e2707320d843cc81710a123d9423780f70f8e1dfc84e8ca50d5a3fb493385d114e91ab665286ac82e3011c6d38a1d1c4e01541cc82ad158605c450a8abb8bd2275251fc3071529287619788f3808e2ba22d8d15b0b4f1c942d8432f973223cc34b85a71b4e389c1cc8681003a011c32c85b912820cbc52b89dd068a293c2f486a509d604b452990a5147e29441fd8db691e7011c2d386591416295c4ee803f1439169e5cc85a690ff0d0c47945a790fe093434b84f1166e369c71380550d02007402385b9080e2aec10482b1044638c438c85a7214a441c0bb835915b1169e28485a70a452aee09592af01ca440c194835902ed2a4e1818a9490ff13c459b8da71c4e015434080470b72101c549820904461c640ec8509088e1a8443f85a7884a1b3c2d3862890ff0eb41c2887f0d9d2a4e0238e2707322aec5494b379732369c7138681003a011c59b832f8d2e19ec02a856700320cbc10482ad0a630e2c3ee432f8d2e00642dc812b255e039441a832f065206d42984b89868a0d044b54b71854e3dda59bc5b91b4e389c02a83990d0200740238a9315862ca41d6915b08d12ca61d090e11e012b0e6d38e2700aa0e64340801d008e2aec1568ac3159f29d4513894b063a29b2561cac3159205c42f4893513c60c744f04ac986720cdc49a417182e20fda561c9d7127628842f483451c152aee18189ff13a605e44f74a93942a275450285e9066e382c50742ad803216e415683bd0e4125d61ba81c3075d1d461d1875092270cd450d48dd9d2227fa38cc5670ef60e1438c4825927a286c0af8a329047033c133472b98ba276c2f38ac88c4b194c0fb40fb81f633d42f38c8c8b5b04ec77840d989020362253c3a3094d162e1d285788b130b0c1a080de8adb0d0c6ff4535a13a09b21c3c2b70f490d565498337068a2ca401c897481f717942f58c8a818b0d0419a8343156e00e44b0406786820cd406f80391575011e02380f5008e03141aa80670b7203ea033c51701ea159c00c85b910f2181c0334355808e03d42e085b90ace15e41cc835502de45146e282c3008e27a44a68a6f14b20d142388387212a1f1a23bc58f26c21ab220bc52d1b550e1e2e084f114b10d5606280471e3a076459b40c5808e031407a4103a12e27a207ac5c10b7e29f2062c0470b72031407a80fb95e20e1a07ac681018a14247a780fb0b72159c2bd820f0af219f41aa83a1070a03d43bd8b8d088e040c00682ee86ab1a0406285091e9e16e42b380fb0af6083c1ff867d00320d52062c687027603ec2dc85670af6083c1ff867d0032031444283bd06a9031609d80fb0b72159c2bd820f0af2031433e8047003220ac23b864d0c9e1a7c188853506ee43f44118d3104c20ef421884168a6b0b642d644778b72159c07d857b0032083c02383ff17b611dc01644ad82863d7a177c2ef02a9129e2b383ab074d0e1e87188dc81f716e445985670af2015433e80470d0203ec25380f5228a))) (q (ReplayFast.packedGroup 6 0x1d060e686830d0203dc574801d1492063489982c70cce000c431468381ee2ba4234c2e5041a0e0e169811902161f2c1d08a1a85a7083416983830ca63daa1c1c20d05ca0b4c41e86531a110b1e28e8f26816f146422d81d7016e2b9a07bc305145a000c07b82c715b60e0c32c868d0d92124c23440f7860a03dc16381cd07061a0432c8a331eaa276451683fb15f236dc6d48a36870703dc0c68ae90de60b1c0e6895109e20e0a163c30501ee0b1c10681cd0e821a0c2f38a2c8d07196434e86fd21da1a0c41291b8858f1d04163866700061a046c088cd09e22a6a3a0cae9041a1d043408f5521da3d623a0c1cd01ed125e61f8c310e82314a163c0f7031a22c41d184090a2e1adc1268361001503de18282c70d022d7c24b8a1d0f260b1c43284f313462b1434086590d3a1df437e912901ed219618289171a762564277912912a11e4e18282c7031a43a45a24497860a125c163868107fa2d7a391c0e104d5125e163868109e61df2163c3050cce000c1638a1d153e1c8c24b816d0707199c0018921122e254434487d30f021e4c1c189170562440c0ab8de31129125e3918a9f058e063427c811d061621941d183ab092d2a7e1638a1d031a199c001803921d2218a391c2c7143a199c001879902d90b1e57483fd058e199c00186590d121c8c3e942c786fe0b1a3b4cc25156230a2163c18d153e1a043be88cd058e1da254fd0e916312a6e2f3816c831b0c140c64383876a0e0c07e81190216123c0348ade8e030b3c32982b5056615fc1d083a90059143e65f850f07561c0245cc4f109d62d4240cc0e7011a09aa2fec8bf1bee0e7a249c5f50ded06360c6881915d22b94249866700061a0432c86890fa61e047b28a2f0d8628b43918d9113b217a42fe418d831a2ba241cc51701a220e20c6c18d103121961da880e9073140c45c815508fa07140a048198926199c0018ae91032421432c86890fa62a6c391c78105ca083443490ed059e0b541cc82b5056603f408c802d091e0e843918dff1849206657484930cce000c08e9129072220e448b881890730e442f48a1d10ca044a1c8c83905ca08343af8391197e0eac3904493839a124a54ec56306f20802032c5f500c9124e33380030d022a742498a350d121f4c3c08aa9153e28bc75a85e915da0b5410689d89553199c54e868115522bb41bfc11506fd2aa634d80030072218a54fc0fd022a0c0c599870b16692a7634080bd15d9044e08982d094371c84167493d915a1602431ca35145e276450d83371d6913ee39384fa823f113c5a640bd817a218c1d1811e8bfb24f450d85fd145d2a6e32c893d133e2762549c3a30e412a262f389da852b0a544cc8264950f0cfc19d89688ff317942fa878d1a1a3bd43fc8618949317a42f28aca943b17a42f38abe940b17a475a49c58bce30c207bcc4d01ee2fc22f9c5f31d6108e6172857b0ca608e24d2c5e7176526862f485e7153d1e8619f833d12b508e611c87a092fb0cfc199897c92a70cfc19e8952933f17a46fa475f8ebe1f2c2bf865304150e3e119838f09411e663cc8d3a932b159c5a1456d8cba15b24bcc337171125b622d90d286470c8c4cc416582ca09a240fc07f103d25ae2778f1e905719fc41547dd8d2e1f72262c3b50989210e32c8eac8e8f0ccc3a3454f9e2e153a0f0c96b03c120e617288428f970b9441c478f9e2e1f2a08fc78f023d25ae27884f315c5225e2b3889692c325fc1a28a9c92b332ac4d1495797020ce44bf495195820d144cf4921924226741a28abe92430cf419f895891e7116421648dba06a39e41e6902c88cf119c3674819a11205b20e3c681038d063608e818d1971044e32a88190566044c752872090f7400c2618fe290ab280419a8a2890472b2449d834513ad1f1e791834106762762308c6111e5d1ed65598e6116751e6601c83ae883317c420c40678072019c5968337152d1dc63b88bf7167d1dc6199833b16591c262fa826c8de70474401425788ea14b412b42318462254419b896a896b179425a46ad8bea3b62355cd7b06860cec4d246879656236a341c32114090bfe33182fe8bb332f42948d2c8b8317044b08339156d17061a28337132916262c485bf86860d0449a45b1927e179c4a54589926e0d144e941b5a2b21bc20bac175036a1764168411f859e0b5408f8720880f101c19e83331535101e5c0833715390ebe5d386ab1a2a2a22190c305143508c61a28339150d05c61ba88550c6103d62f48a48800705c400180f482e305c41908eef04610c862dc800e85ff19943338bc8846308c42df81710006011c5098305006628da118c2310b7e000c63089e5148e0bfc190839d0bde382c535432193ca0d144a4423182e200642dc889d0422082411880290f450bfe1f383e113410ab609a8b4280930124132409589f609ac04a8aa082e3000c5be8003008e16fc37941618196099a0acc82318c903de154822f02be0c8202dc05b067a0cec54b405b95960d0459f40038b82000c07b81d90006170402385b900b637140b8405b80b6000c2e080f7808e11a202dc5b900b6159c2c580030b82196407b803902b20f841f384f315fe321c3f289c482b303dc01c85b900b6159c2c580030b82196453b8a4b13d2162458340f780b600cc00185b900b6159c2c585c1008e072c56d865901be1f8c8d580f70cb2) (q (ReplayFast.packedGroup 6 0x7647a7814302160da41618373220200dc4ae80bb00322a74632403786e63d3c2238e270c621a842128c64806b222c5ca403194e62f1452a402f811616e403186d9005e0b3c16a80fd023200c40ec83751e9e14240ea83230dd6026c12389eb13be1b2c4ee4031805e43b4031816f1bde0b5408c82cf05660ad436c836905860a4c14b86230c4e088c8c3809b028600c40ec837302f63d3c01a844110cd00d6201828f04ea02fc01a80a880630184017c6d903b214240e1802f2282130a017c45906ea07540e1802f098a05d2017c0630db211640ec85091e9e1df41068577220243240a182cd06d2111c30682c3006200bc1e14031850e00c472282e1017d00c6056826f04f600c401b477d83d6170c11244598db2116439ad14103b2142444a470d8cae15a442f445980c6189c2bb870d08b214343509289085e0764291470d80c615dc313814f16451b662e480628d772b3c50a46b58d6a39741e78e588d6b0f5c1f48fce850f0a1c72f440388060b8416e8f3c88071c6c7e0428f9cbe3f441e98fdc84fb222c400427b81860a3c971840284eb09d413e827b1fe116862b282890af1130e66d815484af0ce412b4309886a48e216dc5d720f50a1e7e583cd1fa1022e5c687a280c7018c3d18b8d00c70c241ba81d900c61a0404582871e9e0b3c32790ed000620e416d430981160dcc031868103b23d3c16a90ed00060a1c0c98cef05b72b6c35d428785aa046416782b321da05bc2d040bf8612130c39f8e3d05b63922054c30909861ad475b86d50629022e03180030d020da4161820d04120844143808b03aa076404d8f4f1d3e02a405f90410db2088c36a8fe30d6a0b7418440bf9dd20da41b991012042400c05f92e30db102a60318003042208340ea809b0d0207647a78ee92282050c05488a712ba0bd2054c37322024084801824b0151022e14381d503b2022c03186811e9e111c108820d013615dc3508b2308b210bc29146bb90460642143c0630d023782054c0c306d20b0c16b91410612050c38686bb1eae1cd48f580a9050d02ee7ab8fe305c221ea031c1d900c63d3c3be80bb001e2a1452d894f13d629e432d83451abd229e25691408db33a7c18a8ee884b7096c88040bb81761b643d1c14d05a91b665c680bb80c602ec16782b30c92193c32a82d521da05bc3be8119119a07647a786d9127a235c00488a70f460e84360824712ce2bac5808add157a0ce46eb48d7a1da373413246d9817605bc16a811900c6172c16782b30c92193c8768567044624f40ea86a10856043c00486d9088216da466c0bb00c1168649e8469074200243d140bb80c6172c0ec8f4f0a12022c2bb80bb0b4222561688155056a070c0a045a1888e0b34591802f8b4200ba05dc4470cfa02ec591408b83b235b2031c08b00c61a3c32482d1029e1a52045cb8d1129018e0458062847f196c11f408b8b8a022c10680d70539022e1048225011644f415786790331022e0ec85770116053c6b687fc811744c404543c79cca0f1c733408b81160dd2029c05300aa0b5244acad302a20b5201bc0371dad222644d88d690eb111421083c7087d21962fa88748c23184483d90210c2a41ba3fec3c3164517862f087fc90c729341fd8a70907b16f453f483990d2083423482910d4210ac1cd90ed021d20de2278c948ffb33242968cd88f970e743f2477d9d4e11a463547418e82246a3b7cd1918591d0645f83a50a3a32fc77e804d111237dc04d80cf21c24452379c76f106e1ff2203c6630cca311a1fec66509d205b2171c91313e103de07b82e314290fde1b6861a85c703dc171800315d21bcc1fb84690e823b7c1fe43f78de603dc17180030efa0fdc3a083fd83220ff407b8ba087ef03dc171877d0de62ba41fe8659041a21a487682d5059e0e643c980fd05461f8c8d5840709e20fda171c68105c600741fe80f700061f2c05b87411342282c412c4f103211f2e5748681003a0ff41068469171e43b416a82cf02320a5404e810e8de7073417143fd85c603dc0018681039a1f2c574811307fa1bcc4d0866102da13ac7b2477d8bca2692203cb9713022e145dc815f08250e4645f891b04aa043408d806885c70b8c07b868115d2044c01d82e315d211a407b839100062aec0c842c7858e248a171c0f70d020b8c01d840705c603dc00186590efa2684353816d0dce18e44128bbb175a20e4244482581ee0b8c203877d13422094504883981ee0e74505477d800603dc17184070efa083443482d5073203f441c8bbb1d722eb241cc869073203dc41285e71411209607b800312d6282a3bec6810efa23346c085e7073a25aa203c0f715d20e461c8874103821e4a1c8c37f080d0b8e07b8003072220941fe80bd2252268441c84f3130a2eb45528bcf17160fec0af822f05c520e607b8003072220941fe89a1023a05b441c84f906160e8c1d582d110661c8241cc6650d023d92412c6810efa23342f384f303210e4607b86810f96045c203839115d91f2e3a083fd150e2c441a1897e8f2725f44ab474192a62582203c039080d044e45f811d02251a0e03e88928ba315fc32884a48643200c41c40f7860a03dc51c42c7841e222207bc30501ed063603e807904d103de32c868301ee276401f832081ef2ba43a08683031a03dc163866700061a046c88f55146a28bc4ec85d11409) (ReplayFast.packedGroup 6 0x16144ff85e70006064217fc4eb149d0a1e2c28f6c832713c43bc402f8f421c342c28003005e16fc3dc82871b4e232c070819306160bfc4708f2d0a560c0c50642878f4200bc2c285bf0f720a1c50b89ed141224e42f5834310850a1e340893d07321614001866706061a244f98a01050e1f4c3ec85eb0e221b2420e84c30c3d1ee67c089fa805f1e842c2802f0b7f344c18187b8805f000c40583030b7e282401789d4901716144e9858500062a5449b834503211f3e2f585ed151516c64ef8a411d8a250a07ac5b101ea2a244f340f59d8a03d23dcc4f314211e860ec870c8efb285c1818a008e871d0c1ba83471a191de63bc83430682256a3bcca8d068a25c239ac4f30e6a257c1a089728e6b0d1439a474393fe0d0c4b189fe8e6b0d0c548473189e622f2386c58515d1131e572830711710f4e1e983b3098d1aee35d81548e071f0444646ff84860b32375c2211be22dcc371c13706c51b860468c688143182c05046d989e2144a365c5e914ad16160b785848d7706b40a045dd9372302c18e8bcc898b13143108b22843701e410d4467815e136c233421b848e086a131c07d00f202bc131448380420094241430b89f20c2a2d9c94f149a02244f545a9821604640164309a3e20c222c3c9df118627722c2c00701ed082e5758aef09c22c02102c9d7144e267c49d40e584160b3c10280e481df03bc56e85eb161911662908efe87bf11644d5833917f10f1e60e83df078d14fe1c5857e8a1f382424644c38502368a22fc52d0eb9116619f8333133503be2f785ed192903a601680ef01d2135a1c5c38b0e6108d627584f311fd03364b6809b019a08d2082c6590d4e05b437186e70c72198c082444182960bd2188c19d062110be381842c820b122c4d88ca3020a3012191c5ef0fd108d63058234856b0ad41918acc884738c42118eba86470ad41914423847a22da1f2c329116e0d921ecc8db07ca39bc1ec902487cb0f941e58e7082f310bc2118178885f409473783d7205510961d58a9288470f8c1e48e70880311fc70043eda08640dc1ec8e7a87d735246a743db8b0e16147dd43d3932e0d445b68bec871b1de41f588a51d1d0c8e19f896686130c8c714830920a20f3c82443239efa202c82783d1208d0c261ed83c920b50b6e2838ad2859b37f413242bd8f42254215ac345067a26aa125cfef2012092c769427da07e39dc1e9903282f339dc1e6903282e3234447b892709c2242a0a7caef16022aac339886e817719a478c40ad88a612da003c08b0396001a038d0c50d9d00be2f78190800f076400340098d3e002c6d98308800f00bc003864f059e0b4410686430c9a43244c490fd0579001e0179137000e05bc106800880a701e402987ce801300bc003816f0012204a029c07f015e38642174009800e00bc33f83ed00121a843b18e89068e0d6c41f8e270b86006421286290a763a6409d85f10b52338c3cb8053123214a449340538032427a004c007055e23bc8a0816f07da00bc44b85670412207c26187cf00fa01e40578019015a3864303842f029e15dc00481e11e660fa4736890f1c6d002600c807d0c220b6c497400787da110415a800706460dd403884cf017609f41f682b5000e0024220832300e2133c05d837502e21b842dc850f00a61aec16688230322286452d8a2b02f227aa166c5e91576278c4f08935063a275a05dc45f019610ba047c08f0bba266a038c3ed056a001c22083231c4d014e64c8cc2800f0ad422083ed052602ec00384cf00e20b54168928900a60b342174071800e0ad414983ed088238d403882cd8c4e158c8724071899e1b62003c2b5052602ec003807112e9001e15a829301761104017867b07da38d4166802f077a19ec14980bb059e19543298053000e100431388a308450ad622083ed056a00241c68d6d08b20b4432980530dfd116622c84cf218a10bc10690c888b3172c00482cf0ca6014c2bc438d856a0024220802f077a16cc22c400980fa01e41da826700110ad622083ed1e2614fc36582d505a24a2415a8053085e0e341bc46cb87da1104789853f0b66133c36592890db3431421746cb8b961b2a2d9c441005e16cc167805312790b36166835f02161c32365c2cf056a2a722d9c051041216ca220c02f038614ec22045b3859a03bc08588348a1f1d8c1f644d589aa137215ec14f057913560a384d288b30b5416882b506f1110622082d10caa192493e44418286053c26a4071a26201c21f6c0330ac1014e029844085b741ac16d9002851b1b3c146806388b2018c1f683e107ce3a02262cc3d113623944444001a0423e3c80190411e22000477444c1898216ca261c2090ace11de38e88eb00590f7e1ef83d320151166031845907c60f6c74d44599d0a0fa482844338b9615ea191c6a1084a18c470d862c856720c42874287850e113c22a8a4a850f1d0c53b427b932a15fa017c1cb005d018e031827b07ba0f7c74f427b9d2e0f9483742758b9200720bac56b0afd02fe23b93610bee29ea017c033005d02ee1da8008815b02bc14e40a98a3a10ca031d053209e0fac74140619caa3eb41e98fa6806f1a3c2aa8728805f022c017889d005e00dc16886490d1e1cd201bc02f00c6014408581d9029e050c34a8f4f088e00d401b83750f720bd470886a1153a148a01bc063005e00d40ea814f0d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac0b48295020d07e601782b70355078646e830703c2271463141e18bd6179461741c78cb21a943e98f890d1106ae5c78be0832731242f38c2682fb17cc21941759352342a0b4c2250cfe013c21d81b706c5041e083857e82cb1a6c4408687070e1aaa097c6650cc6287c20340a18912122c6758101073a267203ac0030b0a00e403a80a1018b1a045d84075818a0d1c01c85851a76000c03a8adb032204bc3428adb0cb22242097c4f107d501d606280390b0a34ec01780030d022e3c03a8661098e04bc2bf82250ca6191462a8ad502da18fc7c3412f8b0a00bc01c80c500ea000c1cc816480eb17cc2bf90c50b5a16ac03a8c688143198434487d31a761a0457e8c4101423ad2062c02f018a15fc322865304060bda062c12f073200e42c280030d0203141cd802f044a2dda097c585073200e4017800302d2002c862812f02cb131c64e412fa18e16b2062cf4f1939013e328864b0c4900ee56d80df0d4900e60e580c5007200bc2c28681025e0a4c148893d020e01ac01d835502ca06ac49485cb06ae013a01dc0c5025e0a443408293127a041c017803b0d6e1a5c0d5403b805e031409782930d0224f414881070736441c01d810e8293169409d90e5132a0e8c2bf412f807207640fc85850e6a03141408003029205d409784f314ed052601c81d9005e05246d3817d0b0a07e439a823503fa0d1c4ba417d80ce02d41ad89748293161401c81930db2031414084df005e000c34081d9195a3d3c09d8995025e071c14b81fa825f17d409740c5839600bc0a480c482eb13cc53a40c5805e00e426f81e1038607643408da500ce16140628175046a24f404acf7f012905d6340802f09be019c2e58581075624f42e582890af61d0c23384e4818b097c1ba81d518ca05d4035817d018a1a820bacda702ea15fc11286511a96050c25241fda45613bc2ec85f911bd07e62798eb283c3072c0f08039005e1614340826b0086137c0ec8f4f06aa04ec13d41e18d0200bc01c81f90b0a19640ec8cad16ba078460182a71aa601120fdc57f00d60d520fcc2b706ae07641288f4e83ef172c3a141ab927a0a44035826902ca172c0fd4039839600e2078c057094d013e21d857a807300e4017804f0ace06ac148857f020e01ac078816584d201f42b3857f0cfa341c1d18195021e3284286841d03f103c60d5804f0ace15fc01c8291020e09a4017839b220e090c0b2803b0ac1013e01c802f0d02013c0d58293052224f42e58107075615ec1ff82690c8a090c03e80f100d106ae2c2802f000607f41ab87591b721acc0d5404f807200bc34081f70526013c2e58269125215ec0fd8645044d07f633086890fa6037c050816c83ef07dc2c280df0006198434487d3014206420fbc02f0eb22e3c11e4039839600e204ac56702d205f4253918700ad00e601c8567012a09ac070857e832b1a5c11d83a681bf08c44bc834312a9025600185850072369c06f8adb0321015e15c81fc80731a0402b8095003a00e41328e510bf500e63408039012b00bc04a81499b4a09943918194812b02540ec8adb005e16140018da50b8102562c2825f005e025402b40a18cb203d204acda503b20dd48c381d518ca025405081490cce05342e8414982fa1a84062857f02ea19442b4821b1105031624a8571093e0bb40aa40a18296054c0be86a10922126420781f6812b190c32282f30d4215fc24f806b09320552033c47909f219fc09d855c80af1a0402b806709860252033c68100ae00e600e8adb03b2161400186590fd61f4c3ec86c90d4a00e4062806680af00bc340805704ca09ac050804f8b9624f40278aa081432e3c60883570485015e3a88681005e36945c7824103b21b8428480a100ae091c0ea8c6480af15fc328864b0ca619142b481f7026605240a1821b00ae00b2123c681005e36945c7824103b21b8428486c1048e15c42c28e150732000c33086670d1205543e9878106ea111c176846d091227722fdc5cb07fe090a2e0c7790322264c2e084550bf51de612481908ea32b6c2c2800301be06423a1c62f0af51b8601781d9171e148c5638be08ccf456437040df8e86037a2f9c13b09fa2652277c6591369130e00e85ca883b1254350435589be3d3c70a8d9683671d646dc87c1035706cc17a403b849a36e40d58db4805f1614574803b06aa00bc277841d098500ee2c28ae906aa1a04277803b09871614340802f003a13bc1aa8a110efa285450480030cc2130a277c1d3005d0d56017858500061a04333830306aa27fc00e88dd09de39443be89fb13e627bc229835110c913be1aa83030b0a1a045ae858506aa0c0c340802f003a199c00186890fb61bbc3be89fb119227ca20ed0e9210d0d5601781d301ed0d16228841c818b0d1419a8341156a031455c85f3155d0d164ff834509de17cc1aa470d9a0e1d42143c2870fd10cbe1978b5a89df2a2c19b8b24868b38e454842878f9e2a5c2f78b4c805f00bc14383451415130e3448787119d0d161438585000624e450a8a0913da0d0c2f38824850f00bc38685850006199c181893713ea0a1c3be84b5068a1de427784c28ef327fc416882906d21a243ec87d10d9242743fc43458cce0d1475a84c383b21ee2143c02f0b0a0c0c4fa893713e61c340018da713fa27fc261834513a630440ec8347050e34a2261c30309e2) (ReplayFast.packedGroup 6 0x3d0c13d44ef809a380a238ce271b4e0ea425f85770b06084a0efc10103be1f32233c0ab08ce280a0a4c4f90f6e0522233c06701562a144f5801d129e119c27684e70a6a296a233ca7109de296c2388467155913be27785358432299a277c3410cba3674233c5e91505107633486e4871b0e343cb42559bd212da033c06701562bf453c89fb13c617b41a083eb14be00e609d89fb13c60d04023819109be13c43db899514a6095401c43eb808e13ac0c841678cca198c662406780ce1f1c0b38c830bda210a0b3c0ab00ce27ac501865d147a11540b3835b8bea2b52033c06709e6011c22a835b0bda385c29489e086b7019c1ad88431a3624b21adc067008e13cc22a8b4b1c2d019e0558a0313d617b41a0865d08aa019c52d84ed0eae14a4538406793d60d042f6865d08aa0d5453381c300cd0d5627387f085af115420e40ab81560b5c2ef8a7685af02ac59885df19f244dc5328a5914fa06a627680bf8a56063c1ad40ab817e1a0416b80ab19f22cc438289e30bda06a453940aba26e02aa186c52909d102ae5988455017e33e41aa80ab0bda0c321aac4ed09ce293a055c0ab06aa0cf423385bd1b820faa233c4551e0635a43e1435588aa0c3618689de81573754055430d93ca09c629584e8835317dc33485bd08ce196c1c3875d11221a3435284570d920d5430d88d311aa0c3413881a90e7d119e5aa8c390cba119a274c5450da2355a055c455015616f43da84e8815713bc3da80ab1ae113be1c384e98bb21d5a272c3471e3510762de8386817f33e42ef81cb226e19e4037913d083a070c2728347017d139622081d526c502fe06f81031b821f8c84e8465017e2242220c4412279131e32e82568207040c2f685e513cd12fe1d083a90dd9129e65d8cd10dea33c224ccb0115de1bd4575449794f2296c37a8a668927273c0808cba86af32dc08089cc83670d5c0d9867d1211124646c8e4c891f040452d448995d604044b344818d9a1dfa123c691028e0abc123446786760eba232c6690cd62982171c2e306660cec4f743eb94e629841f58a5488770ccc19a8b4088670aec5ce4319827e06c4731831886ab1ef43fa8354885f138c7a8441d856e0d5c6ed4325864a2cbc1a1899a881f103c54c8337165d103e1a083351579101e2378aac87ef19bc47a42c5858a1862091c12304d90fae2708d9c875f19a42fb868d0f7e22421c3c5f7069d0d562fb835486df14d43bf435d889e08da1adc4ed08de14ac8a1435587ee33fa1a2d07f106e33ca197c51d085e02a2191c4e91182243412b881683f727744f081fb12690c462c389dd020224d217fc2210f610bf627882fe85e71bac37942ed93be345c4f142ad860e280478189d2852f35144ff4295890238ba088cec903e60442148c67d0dda0bdc17c8221182d085625f821510c10a1e07391ed01aa10d213dcf7f02a9098e23285171056088443c4219843206c4033425f920200b2123c95d05f509063a588c314b904f609e83111a5504de09b899905f508f61ae81370e6508e6873802c846b348c8a942319b0e27fa113c7eb0fa24274330858f0eda1e3210dd0350b223f120f2d2b903c9080e22a854a83fb14ac4d9404b8096043a0fdc10103f337ac3f541e18fea1ef42a185ba81b300a406c40578ade015a0e3c20d04710696106875e816311ec05841938baa2bf20b2c5eb034904be2b3862e81e3159c15640d19b7a2932062c14d01a10256335886e80eb0d0c19a893a80cb298c40a8a5680b717dc37b402f8b0a00e403a8da700b636f434082630ace15ec2bf802f0006198404a8d07074601943768ad503c2028462a84eb0fd61f6436484930ee205b2050c5a50b461ec204ac02f007201d402d85851b7a1a042b3857f0732000c62084f1193a1fac09d87d30fb620643c086ef091e03f40aa84fd18862bf2032c5670afe0e8c6838697032a03c202dc585007200bc03a805b034e369c56d86810536000c03280a109e613ac57e8c55012a22c2050c3af03210196017803900ea016c2c286811b4e36f42b380030cb2202462a84eb0fd61f643ea86c915aa1f1c2498287060e04ba02dc03900ea16143408ad51b7a369c56d80a100060314330816d00ca016a050c0751b4e00e42c280031a762b6c62084f1188219640b687e90c721e0c0508d7d1b5d01d6340807503f2059403a8681003a24f20b2c16500ea00e42c280c5839a03120b2c6810072071c03a8193003a16140f08399000606443f587d303f61c443c0828106de0594135876901020d120fdc7d30fb21e0436481650c36187c1f58ab118f1071e0e680748327161401c8193073201d400181cd0f3203140b68663038e35bc5ab41f98a3e00742e582fc82cb0cbc1838496825f30c41918aca80eb161401c8075005e05240b2812f000606ac3408afd0baa23820d5d085060e1cc20b2c02f00ea052401c8585000606ac3438164834f20bc41d4165834e04bc0b6812f0d021a243ec8ad50da6179c6d78164835714e403a41a789d631520c9ca3f0e5505f63328663120905a63f988e68097012c37f41658bce1dbc0c9414989f20522083c517034d01d62c28039188201d462a846f0d022b54263802f000619643f587d30fa21e043d9909d014205946ff8dae80eb01d42c28039005e000c34081f90d0e041c0f0819102fa0312083cb8f021e)) (q (ReplayFast.packedGroup 6 0x296a102c20514e108de1d0802d026603b413d41a18342020c33e825f1dc205840d58afd0ace0b140688463050e005c11b85b911662e341464237823617ac22a823704b20e744bb42c582c2020c33e825f1dc206ac0d0856700720b144598563171a0804178c13305e10b1657e811b08aa027c2dc8ad50bca17d41a78d3f0d5a315211bcc9d14ce08dc52d425f8342020c67c8508847b181c6b041a18106159c0b080390372341c5988afd023611540d085fd01a2118c2f581ab1c4a388c1d38d9f0d0e357a0d5cafd0356139c53341a18072020c2b381b91a0e08f42bc85b909be05845988afd023611540d080d10bd6096469f81931c2d096608d84551086299c3f8865d140508f62b383a3093a01d20d0cb3102c22bf45c3819315aa15142f285f50589037e2bc856904bd034e4958a7e8107058401c808301a619fc09d8be1009e195432782bb056e3d0c34381a115fa172c04f811b0e8615e412c8455041e095c26f80df01a20e142f583770a4a1d5a0d0cbe1056e04ec0d084ff01ce2efc08740d38072058404183111e9e1424112811b0b96168411e80d307520c2449e43a9a2b21824308411b82362a1211ec23d0a7a064c5b043118cf20c44348432f977e15fa188c1610cf20a62183c1fd13750bae3938722855b052c11287328533052c11282fb05ea0adc428425787420ea412b408383722cc42e5808315e200b442c8ecb026630340978bd704b1078625083a310b1025e376802d012e30340f04295838614ea130c5670af204ec68486ed0ffe1ec423b859f0d3e34c41308efc82b7118c0ad4287850e33747a180ed127a2e34223428788c600e4143820f02b700bc1a28f0d02b63eb2143c02d075a04cc5df893c84bf15e42c08645041e097a0fec52903f908061ff802d041e080212ccbbf0e85095e0168225120109561fa84491f06101206fc67f0dda21340164083841e0eac49e40758dda0e9c041802c80cf306458285e10cb201d425a806701bd08562b582070afd06e63288d07037105860e1896480930584024416782ce0eda0fbc09f0eed059e896874a829319fc219409b82aa06bc08481dc80d710ec6c18b2e809b14ac22a84e8807300e4026868100d613f409d87b70be600bc0fd8ecf01b2059c2bf801d03ed01ae02686810292007404d804d00d634ec6418dbd0bde0fac62a406b82920134340801d029200e422d806a829300e40e68148840b28cc18389f88293026c69d804d023631542758c830bda011c0c840a98a2e140c17581b907461282026c039039a026c69d80391a6a27ac4a7804d015213f43db8da705363d34542814903f7369c09d893d11660ea425f87b10442168c44240a9809a150c026809b007234d44a789eb1a760a6c7a68a850152052606880890bda159c228814917f634dc39687c50fca07fc2dc853082933b1c57d86c11ba23aa2054c09b007234d44f58a850bda3d3414d8a67009a159c69d8519029224f42bc81ff21860a1c2dc81fb0896187c3de870f1ab6096452d808121c202a20fdc8f3078d05261cc83a5085e296a026c039009a19fc27e813b0f6e0524027853483ef24c413d4167827607da026c09b007234d44a789eb009a059c225845b01a202240fd809f0f96296a0fdc55708b62fec06283c52195059e01c809b1a6a01340eb806b01a20a6469a894f0c6216e456a805f14ce280c53f8d190ada1e9a035c1d70a3223f44c890e0809b27ac69d829b1e9a2a142f685cb009a112c41e8254809b27ac54285ed03ae34ec2e58167129e34ec48f804d0b42027c52d90d3073201ac35386cf0dce137c8848d6316cd026e0ec8038809b026c009804d0401078615d829482cf280c53f8a85149a19740b341df89ea394a0d9c51710f1059e2de85f719a9016e2de805a81bf297c5118a6904ae251a033c3fd14ca019c53040ab8bf217a43ae40678cb2064435281e0807302ac23380df15fa019c4f18a750bd200e2033c46701be06cc033816714ed06ce2758a5e82cf150c539854302ce011c34487d10f16297c5e98a68823728ec1838a0081bf06cc08d8467008e02ac33080df003a34ec56a821918823ad42f48c8281eb21443ff40df88ce011c27987eb0fa606cc08d867f0cb202ac6ee801d01be1a9407a811b08ce011c279867f1bba06cc055801d043211c432c87eb0fa6037c35287d1213a08540ef89ff0bd2470c6dd8a8e83bf1fac3e9865903f608142f48a6d03be252a10ac7eb0fa6196410a89ff151a267c4b842158d9607ea0d9c46709e6011c03387eb0fb21b240d982ad147506ce233804709e61fac3e9811b0cb2346c49681030d49046e23384f3008e15742a186610d121f643e886d3213a1e2c08d8c551256499c1d9852b068e085428840658f020c442b785e900c9046e055811b0a12157400e854308ce13cc02381b30cb2198434487d301be1a943e8909d065e07fc2b0856f8f02196418882050bd20a9c52b8a6310fe252a197c5370cc21a243e8909d0fa61e04197856193fe2c142f491c311510cbe1888b4b0bd23ebc032c2c900c9046e233804709e6157433086890fa602ac00e86590366037c0b680f50aba02ac00e83a50e820e4408d90c321c20cba2aec06708ce13cc2f080471e49119e23380ab14f1150e33e8e270b86369c38c805510f914e63358e0f0ee6346229ac0d90afe) (q (ReplayFast.packedGroup 6 0x28f45158a7f13d61eac54140a196160282054ccb71962327c60383f68143293452d8a6713d611bc593409b922e040c0c84097922e3a9c52d8a3d150a29fc32d85bd075d020e106816e80eb00e402b8679048e05ba02fc16f0071015e8a08038807b001c01cc03d039a015c02f8039007a058403a809b0b8600f402b84fd0072058469a805f00ea04ec04d8083027a09642dc80d1040a046c04b8d3f115a13c40fc80fd177d026e09d84fd0ace098c09e8578812f11442f5803d1a6a05842dc8083013e0d6c1a7408383660ae40504075827613f42b3867d1a6a077c68481fb040e2efc73980e90fba06743ff4057807a34d40b0805f007203ac02b8da70b86081c10780e30152034412c86c30efe2b543c887150409015e01e8d3502c203ac02f811b00ae096423784e30ace00e403a88b30af2083c04180d1053e0eb47358d9f0d0d020e01e8d3502c2159c01c8579073219ac33e8563097e0804099820505f214b45588347090101d601e8d3502c203ac02f811b00ae096423784e30b7201d4068839d1cd6327469f407580ea00f402f8697056e429c3b54075807a34d40b080eb00be046c02b825908de138c3438e6b01a200f40eb8d3502c203ac02f805704b2138c2b3867d0072146468484db0106111c17890cb00ea23cc59140838aa21a8477b820480eb159c33e84bf05e608da02bc03d02c2159c33e80391a0e02a401582070572088402b819505ee04dc1b1405f807a017c27e813b0be6041c06c8f4304f60cba02fc03d1a6a0584069803901d60ecc337805f04b2138c23780750b72011c04b894f14060e640808d630efe1e2c25e81270e8607fc2e98a2b0106093203ac03d1a6a0584075805f00ea0962041c4e30a320344102839d082d01d6271803d1a6a0584069866f15aa34643d686e917a60812027c5bd09c6013a02fc03d1a6a058428b80c501a603ac1d986b7078610fa027c5f708de0ecc33788991b563bec3c2877f0a66115c35f86d3213a1e2c1f8859919fe16d425e403d809e072c01e804f21d2020c12c803900be04ec097857b041e026c06885630ea603d202fc08300ea170c06f88ad010600e4027803d039643a412c80bf042a04ec33f80c104c202cc1de805e81bf01d42e1803d009e43a404180390aee072c12c84fb017f034404dcafd03c60812041d1370079017e23f853b09b900f60418567007200f42bc83991166083c1ff805f013603ac57e867d009e06ac5c680bf01a2037c386835d04b1037e2848af1052203e442840bf923e14242238236807b017c04d8afd0106013c01c85c3007a02fc068846301be09642848af281bf085428f8117058d02fe01c80830b8600f402780c1039211aa01ec05f01362bf404185c3023611540d58039009e05fc12283990aee206405f80d108c617ac222803d1c46056c74b811719ba085c1c48d9f05c61f5a01ec03d0a1102fe2bb85c309f5026e67c808380be00e4027807507fe025c041809b01a603ac2d083b3003a2bf4068844f0236118c2de905a813714843948256812f0ffc11280de810721b403ac04f098619e43488039009e020c03a805f042a089433c8199056e06f41b140838072013c2ef867900be15dc38181990c9e0d4c393826a80eb013c26180750cf21a440a5859b05e901d62ef805f007215dc381844080bf072c027c03902c2020c02f804f1b4e389c2e1820f043201d414f83ad077a367c07088510632044439b4075809e017c0b080830072369c1038e27012e026a027c16100be04ec33f804f0072086403a82150afe2f8415d8bef05322efa03ac1610106177c57e805f0432096427680d30cd204ec03a801500561ffc10283470a521b9203ac13b0cfe2f8412b82b7055a04f202fc1610106177c0758afd0356017c12c80750cfa389c2e18567073214ac3358123083236aa03ac0830bbe017c0b081ab01d6034c12c80bf15f9017e041803900be369c7138567040e083c1d181b910b201d202fc1610106177c0698afd0072017c01382071bee2f9c09f40eb98aa299a02fc03902c2020c2ef81ab15fa017c0758af1123e03442278151041e00b4112814882a3034c3a1813f02662f9a075c0830bbe058406981ab0b7203aa0a4c13305ea1394102413f805e299c295853915a903ae56a81930bf214e45c18a668107020c15c803907fe0584075813f05fe172a09fc67f05720ffc10385c50e063c1417d82f7047604fc1b140eb8072020c15c820702c203ac33e822100ae0bec17b823b0dc503ae041803907fe172c33c86910072020c1ff85cb042a03ac598839a81d700e404183ff042a0ae4103856b004e00546fb81250b9619e440c880504aa14fa041c0830cfa058401c81a1027603ac7708afd0136118c10c80d104be04f670a827a813719f4770813b0ace07ec1cf8d09177e39cc7a187dd04c21ffc7bf8c7f013503ae0b081a109fe03ac0688afd0236115427c809f09be020c2b3867d0072054449e8579041e04f423f8164827b1f7401686ed02920c5c09e41518bd6027c0a888b3053e083c1d68165877a367c1bb86870a4a05920a8c577005e34fc0fb40eb8106159c01c8161034213fc08d8afd012e24f4130847f077a0e5c1f982050ece2b5204bc5670072342427f867d074212fc3ee8097005a0a4423b80eb02a231cc102819d0a5d097e57982599882) (ReplayFast.packedGroup 6 0xac431b40399bca00e40178b8d06ce018c02a85770519018e0eb8de50ab6146c01c802f171a0d9c0128063098a017c87f80970c461a04400837504b1025e0318623005e025c278851503ae20041ba80010ec900960088025051a0eb438b84c4807310e401c410788ba041c86285770d9d041e0318107098900e65018367013e156c28d8de502260e64713811b00720d5c0ec8d3f021e04041ce89ae821f31bc57c849280730d9c0888de506ce156c089811b0732389c01c851b0be20e744d78c8f0686043c3c487af0e960f241f08c930abe19a42c9411b99520e7464041138072156c28d83670236044c65489c10202043c3c4848d0a1e11b46f381d91b31046e0ec8d3e82270d9c01c855b0a36044c0888101129d044e0878789103a044600081d91b01043e0ff86f9059600041528a18820f0f0402f4039807204160ec80d2820714ac3aa826c81f3000450640f594ce0c0c4fb40f387d20f5c81840eb8d6a0a3a06ac489153102ee24888d912f500ae00b8025001202ec015800b22c22002015c017005200ac1f990fd049e132421088750796461417386270c421bc422683bb0d5242fc22440bb8056088c00b80090c0e02ec06a850c8177005c004840b0c0e113434b802b082a03540058443068e0d841218007081a2da42eb90c31502091430986150c1e02ec38f40d5889a102c325864307e643f460d84c880131a5c07384db01aa457c00440e98396251a071c35104ed01860308dcf07d20f3c72740df841e081c01640d9841a034e0008aec80f72c6c58a807b162d03464c78aaa819b07bc07940cb93ee0c0450640bf881242ec1ca40a986a2025204dca3d069628aa04bc0cb1b3501e603c807f086102165418a7f10c6384a041c00101ed01ee27080678a561b5c136406588f20e8c1d5881080bf16741e140579ece3cd42578f3080a739c41e78e74808f277c518828314c900f60c4863680771a5c1b0800b07e60eec1e984c8807317242394021868607f2000c039000201fc00580af00f2004426d83b0800300e4010803b00023dbc1894001807200841578001007a120c3b5403d8002008401c80af00760ed48a2803d1a6a0b9448b8f6f055e006405a881b05ee197c02380850fbe216c17e816c808f0ed400c809705fa026a000c03b004200e401e8d3505ca2b847b79145076a006403c807d00f609fc08e81130a06145c40784a90aee000402384eb1089011e00c807900fa231c43b834b049500f601c8021007645143f3403b800e0086010803d007244dc01d403d804200e401e8d35007500f60108039007a177c01d403d804200e4012803b21c608f401c8021055600e4010807d112600f201dc1a710b5008602b8cf9007600e403281cb0072004405784db03b2086404f813b00f636e400c8021024a055426f80670cc21fac3e987db0dde020c0298911008e0a040b682490f1a18d2029c13b0072004405784db0042076410c812502aa137c03d8db900f2008c02983991222043c1b981ff04a20a8c02f83b70a96115448a408390ba1fb43524067864a24cc49380bf1abd00ee01c805700ca076401d40658022008c44588708077072c02b8cf9007201940b8809f00f636e400c80210022049403387eb0fa6020c023803b03222444124863505021e32041c6070ace19f405780250042004402984db21c614241c582ef0b6d019e447890b104202fc20388f680cb00e403d8db9003222fc0e5804700ca19644228665063e0c8c0b68b83049217d431a4065918e223c4858821098e246202bc039016a02bc40d8065027607645bb8c0917ea015a032c0390022008c033888b0bbe084c03280850105019601c80110046222c10980a90bbe01ec6dc801d02e2217400c885b02fa1a240c887d300ca1fba054c5df007222fc041c02f10b5019e0ec803900f636e40418067002202bc0128233015102fe19889328153172c26d846b0a121b3a033c0b50a7a18140128233015e206c00c88bf0396238c03385cb0dbd020e01c80b5015e206c03d8db9007a24441b9844080bf221c4788f77102d015e01290e506ed011e3f981690bce24ba01ec0af08d61814008807d0046084c14e8853109e215c4258e0d0bf211547ff403980720abc01e804700ae193434b82d1000e0c4c74c8221033a16a41de837680af011c01e80390ace065c0b74047807a1d2401c403d8072017c01e80470106389c2e180a90d2e36cc670863103d206d2023c057007a00e4041829b00be19f48a280a9252605bc0668b8d082a3d3402380bf05cd033634b867d055e37c417b814518fe39fc37840bf82de047414d859f171a34c420a8f5f1e9a051c17e8446815300f401c805f00ae0abc3b591451ee605bc157808322062144256405f8072451402f407582860bd202fc0390106017c02b80fd000e02a403a8659008e198417e80bf0d121f4c3c088c30b6102fe15e8513032101d60548039000e020c02f8075056a0282054c039023a015a02fc0570072017c108820900ea020c08585a9153a0e842e580cd0072017c1048057010601d408e80a9000e198402380fd055e3d3c34487d30fb61e043778423122e04141208a570bd20bb2054c03900ea015c02f82090422047400380fd0106042c2d48a9d0742172c0548d91092d02a665a80cd056a12647a784a7015217a40e740b394b6)))) (q (q (ReplayFast.packedGroup 6 0x1742e484df025a1e04055889907323572055c4df141601dc517405d8b92137c00391230a5619ac02e89fd0766141434789f50c8a04c46d5405d8cba19ac29591230b92137c282868f006a191409685790f020e648848a5513ba0d040558a5680ab011450080f7129a0d0c02a8a770cba048c542913714ca017403786430ec6041405b8d9c820b01145008123150a015453b913709ce299207bc0451402072c089407380e62a1205bc28b150101ce022807280bb44dc5328a5900aa29dc0228a0100ba253408086f480bb296489b8a6508de01540228a010cba29dc335812517e6292c3fd875304da2a0442a8a290d4e0a9c2e68640808b015453b80b7150a0114514912914b244c4085811905621a5c0038a3b01ee000450b885700d2017420084b914c9011602a8a77000e28ec0008a1706920aa408280fd023a296432d8121149611a4022412189da310c1ce887280bb017450d4105816e2a1416a82d10c9201bc52c865b0002285c154800714760d241619093008b27a40228a8081ef02dc54280f702420b4432a85da81ef015453b80071476296432d84ed22662dd45148333178601545258a77160e08344f440b781ee001c51d405583b2000451d8a1700aa0c1454240558002285c0ec8a3b069a02dc5378a29030a29943a28157020a01545004125873a0d72091c0011b11046e0008f64822b00047aa411380023532088c07316fd043e19c88ae820f179c2e340b794de07344a6815f0002285c0c280b714c9041600081d91a9903de0009082815b0a042f580ac81931ee401a85c914f102fe00087b881730004508841b13f502de1a88744816717b457d40858526056475740838bea040a03fcb230192180a03ac2c301a501b6672857a80c7001c041404b800e21aa01bcdbf0c5100962fc89fe803f076402585c3003e15dc03185570aaa1534012862d0b36096c28d8517006e01fc10692a30b5601b448b80b301ee01d48a0407f83b200dc069406d86520cb415f8db480c7076401b806308c2000407b81c510b602e2031c01f006e036400f804b006e007427785c3171a15dc3508875099e2622025c0630096156431880d7038a02e2031c04b0ab218c42aa80628097012c2a9854d109218c4031c07f186d012e6f2804b017e432c08381db00da18aa025c0250c5100de2e480370ab21a5201bcdc91c0e172401b401f803e35ac2e4822a803f07640828585000243b45a3836100c6012c0a983bb003d018e000810503b243b41b08106809704140ec8585000243b41b081cd1b4e012c2ad80630a4a02dc7768084809704140ec858521da07341ef85190a2e153416782d5171e195432481430096135c050406388d2018a084c5690afd041e22d855700c503ce00380011949039e33480aa81c729fc1d98a6681b7172406940c79c1e1dcc2ca40c38d1e034a060c00114310266270865b1b3901ce000877c80834564039400d818202646528dfb001a02640608ca50082053473b40418132025c0608ca51f82010406190068083030465280fd0132025c14081430082100c79e8f79140e1e4c49c858d06e243bc3ad86d50e0e0c540c340c3818609bc0a180411e7a062c7bc40c181322ffc0c4913080f301e49b040a393fa28dc1808a12813306bc1b24097812e456c0fa8aec812f3b8c1144093800a2cf2048c5e9045e0aa407140798bee17d453d40738c62058c2bd405d86f20492015c30113e9002e85280058c9601c46068697000a15ec2c5857903fe08341cc800b2512121c21380e70c62105422282e70c2e0f441f3843f088e0b642978ca7182626fc5b88b6e8017002c046919c80170b9c4c483f3083e13241e88444800b1a5c002800b040e090a005c00500e23034039864b0afe0e8440c83bf001609ac870850c80171a5c0f9840b00ba01f42088245090e024c213825d0016110c2228415086e031c137802b089a1c5c1dc843f08920df418d81a31a0500ae2f8861504e618b49bb8a6e800b192c00282690afe0994243806c800b1a7c2bb8c4b00560014133843501b602e2002c57700e21044122928900f246148f890bf001610841df840d088611240ed8d3106f60c6c002840b0eea175c0f240798d3e15dc21690fd01ce21d2015c02b005206bc048402b8d3e15dc62580df035e06b4321864f05f200aa038c1cb013214840de80f3012e030445a8079074201c40cd80a301be05cc11a40a3814613ea038c0f3012e03041d0852100f20424100827501e6025c06083a10a4201e4084807081e7045416940978396025c083810f01e6172427d410f812e044408782008223148403f8c371221043e04b81bd039602642908109033605cc1b184592176002c85a4107839a00746b640f38aee116204bc1cb0132148401483a10ad22c242bf90fd072647c435081bd039a1a5c3219157054242fc26a8b0f08921a440c940718396037c27d406395ae1a8201cc66d06a239a2012c063007200946d387a3012e01c42c040978b92025c70d82cf000e0ac41578361168e014e13e80f300a5025e2bf84c50ad21c5a012c039000e018c2ad851b0d3e0d9c6f28b8d041a08440838025056a0a342bb85730b86131402f8197012e0ac405940978a36001c15a82d1007a02ca031c0390ab61a7c1b38de5005e2e340128211051a15cc0038577098a017c0cb80f680ab) (q (ReplayFast.packedGroup 6 0x4dc017838d054a3ddc18340318002024c02e85c91142448c659844b0c1610e428283c3026608a49518365003e01241ec83ed073200c2024c60d003e1724450843900920d3409e4049809228d2049c5c90c56448c3054017802e430c578856315410176009822b002615ec1068005003e183400080b901861a5402e8677005e28c4180813c810f29fc20e8a78810b0f9432986490fba24743c7404980ba28c2017c01f0c1a04ec4fd40138b92001406c8013031a0e0c0174035800a034a017c00501b5004e01780130b92001406980c1147a33bc04390ed050208b43a38a2a8027004c2e4800501a6041407040138b92001443480d2800b000401a8c11000a01240ae8013003e222c363835909b21d3a009c04902ba021410a844b04ea17242e18005003e001c06488cb0afe033c328864b0ca61a843b08381013a148c0178ce90026129453f824302ee137c334832b068e3c6c538408584ea15dc21e88ca8093170c3054005810a09d4024829304ce00143b0862d0126182a042c29304ce007c7578085000a1d82049c01f0b86389c049808481cb0694084842501c904ce0b18132806300c41ed821a827b007c3068a0d00ba284209dc05d13ed00de01b862a826f007c529860d00ba293a084c3a3021104ce0468580826306e40f084a2825b456c0fa411f88aa047a037c06f023a1ae2093c505003504960008a0e824700041818a0e820719ec3bd40fb891e280a07ac0010df503ae07a80f881d3114c04140ab8cb61a72044cb4f12f6022454c407b8c86192c1738607000616bc67b844c80cf17943524061841a23e2024c2930091016e63580711d4d013e0f781ed1b2a4412014c44707f212cc21f40218cde19cc509401b8d2a172400383c1003600844fb401b80aa006c09880218d2a172402a80610732197400d80210d22191c34a83c1227a00a40ec81cb00ce0d0c0278dc300b6008c16b85eb1751013e0278bc7176e11542768a24809f013c09140679306008c4c2402980c23dfc34a806103960f0477182890aee076430686910c8644f40ea80670d4200a4114842b01d609ac16e837300a5019e34a83c1003617dc32e82c30b721a4432f858900ce17b44f1802313bd019e44886a50d1501863488645003618342fb8061171a15fa030cee307820184771860880c30f0c030906120aa0f34750406180c2412c1eb8e8680c30f241f18e9280373b8c00d8a730d2a3b8c2e48a7d07823b8c53084550d2a3b8c2e484e700f2040a014cb3908c5006e348801b0c861ada00dc01b1dc61a542e48a7c80373b8c00d85eb148e18cc348401b83a600a40108ee307822954530801b0686252200dc4e3003500a60038ee313f9008601086910c9203f41688ee3005201ec5ab806109c610e40ec89fb052e019a03dc02903960084771880d14a900a634a85c900423b8c07e86910c8e2c0c214864905a200a44fd8b6b16922dec77989fe80531a4432380fd08522c0c49280211dc600a44e189ad137a272c77989c880530d0c32e80fd0d22191c0108ee316060f042ec842900c200a46468cdf08ea42cc67a40298d22191c07e842900423b8c07d80211dc603f4348864716060f042ec84a5085201ec34a85b90cbe44f4916834706a20dd4140808d096e1aec0aa8027002600a42a78bfd08a6288a030c0210d22192407e82d10c8e3b8c1e08b630cba018464d8925160610a44db8cc518ea17641a18439199a114c09640618d22192407e82d107823b8c0108b630202072c4db402188720f0477180fd0d22191c34a864905a202ac0108a4f094a0a24581842908c615dc7bf89f705920182010c0ab0d2a00840ec8a530046172402a4021804203f4348864708522c0c32482d10cbe1a542e480550bee008c4fd8a4514d219741a185eb08bd00860e580ab0d22192407e82d10d2a16e432f8647078225045818429128e24dc49f802108720152055c1d9078202ac07486910c9203f416889f681d3040405583c10396250a055c0ab020206a407440ab8d22192407e82d113f614ac270846f00f61a4432f8ee3227a02ac0c784ba8157049c37282e904521c6a03dc3c1227a10e403d8137039604940808983131607640558984824b072c099913d024a260209bc13300f63b8c89e8bbd0202072c4c3413380f6197421c80fd0d22191c77183c1227a2494581842902662f244c38baf17c62f645e883430bd6114c2cb41338d22191c07e913d08522c0c492807b0872197c34a83c1142219740998bcb13162ecc2f08bd5068611d48598be4826716e40108023175100862fb865d0bd6114c1c38021222501ee21c86910c9203f416886950b72197c3238ee3078244f458e8b1f0bee01ec581842913f62c4c582872e80f703f4092807a8263008c097c1d913f504b62f5912a80f71a4432482d11dc61a541e0913d12d22c740e985c9163e17dc03d41258d22192407e82d11dc60f0489e8125162a2c5c58e81d9035227ea092d13d0d2a3b8c1e08101176e2ef40ec812394a617240118bc082430004508411993b60a0c516405b8cba3d140378c911dc6261432385c917b20d0c6e18bdd175a016c3e485ed0bd62a942fe8bac822714ac2a4826c8047139c026401180460044109410b8a521ac2082c275038d03de22585251e5502de33a85c50d2502ae270804c80bb015400085050a56) (ReplayFast.packedGroup 6 0x164632804b0109009e0018803115605aa004cda70af643944ca8d77027214ea001c043000613dc5bc810d00c60e641d1808d0012037c00c818d031202fc0118451020d002623c84f70006010c02890e916f2018c0468577023a00046e881f100f600247108609035606640e6802680f7010c00180630aee047423c84f721d22de41d1808d03e24a946e884f900f638840d581cd034e38dc77483d721ca3b72046c4f7011a00145bc808e811b13dc046404389ee010c0a184f9132a15ec0098391011f007c0018063073243a408e804e80870e4427b8043011b04740694043828613e4021880703b20a52021c4f703b206742318479008611140e18e210a76000c03184f9218a363a021c00321d2010c27b81d9033a018c1cc8007011a09ac0e7404f8352073a013c1a71dd5000e0a1800109ee126c4ca8003093e15e42bf85170d3e11e42e5867b037a135c07680b510bd000e24f85790afe147c0098003004a04746804025804e013a001c49f1c4e15fc0d5851f0a3a15e400981ff01fa000c104808f017e06442af80250cba1cec0b4400380063402012c0bf02a603740aa8025012105a616582a5019d02d605a853a80d701ac0ee8194826707540b14105826617ac092404581ea17bc2f580d3008a041406d40ff837227ea077c753003a1a5c0f2821f0046394406681df03ba03bc003819d01fe0d040a5865b09da14a43ab40ff82d22d7407f89fa83cb035c00080cf060244cc06c41b9837204420c5c3b50315078e00380d883c3000408f4145827e11540a240ff8a520e7407f41df81b607760e080d9039601d20edc5f700a9071e1fd80be820f041c10e81c681f703ec0b041d78a0e006a0eac7e5027d073e07a80db01b2209c0b041cd8b7a01520e4c52b09ce151a0e3c5e518b5003e008800e812f000404b41bd8cf63a72048c337012106ee008801c8373114c0b440898cba02246a140c98192064204cca0b0132284201ac011006906d615382a5024500be29485fe8007000c01740938006024a00bc003002d06ce00185dc835f000c10540898006022207dc00301f5016e001805a8183000c06040d580060352071c00301c5034600180d08357000c53f409b8006026a0d4c00316b1069e00185b28143000c050406b800601aa0d2c003081d02ee00180ba8347000c1ef41a180060ad20cec003068903be00180ee829f000c0a7408f8006023a0cdc0031e9906660018cf6832f000c5a3419580062faa0c9c0031d4d06460018eec831f000c719418d800623a20c5c003111d06260018932830f000c669417f80062f320bec003181505ce0018cca82e3000c5b3416f8006319a0b6c003176905a60018b4e82cb000c63b4163800632220b0c003129d057600189ae82b7000c4e34159800627420abc00312cd05560018b2e82a7000c590415180062e920a5c00314f10526001885a828f000c575414580062c3209fc003160104f60018acc8277000c679413780062f7a099c003180104a60018abc824b000c611412380062e4a08fc003155504260018be88207000c51540f580062932075c00315dd03960018a6681bb000c54c40db800627aa06cc0031405035e0018a3c819f000c50c40cd8006296a064c003000a31aa05fc003150501fe061811080070004001406da1620dac3ae406389f204a2020c5070a2e3cac7a380c500fd00b609a84d10471000e00180630462018c3f0868101a60324016822700a900b6031823101921a0433080030d121f4484e87d90da61f4c32c8035003e007405f802d01ea17e42ca909f05ba27544cf8938805b159c6d385c31c4e430c095806d03e2010401682e703d603340758ec10b4d0336861812b005a07ac2b3889f1c4219ec26081031d7e133413d40c98d02018c06981d90b7d01862948022807f195c87387210ce20b0406680dc804700fc51981cb004500fe0308023024a02f45288b752266196c106803e80c301844fc403f93c2288401f8a6c818717d44ff406186020492011c12500c20c0451980c3004629c2061c12300c301844fc40238036141c53491370186008c0088d59198206a466f402394d244dc6ac8a5d004629aa061d137024e325c0088d59194e008c65140818cd612c43574061819e083417280e5019e032403080810062339a040c06100220112030c0cf041a0b9438080cf0002001c04080c300c22942061c5eb148502062dc85bd1b8a29aa030c65b01861a943fa80cf01ae01840408c7b175623ec61440818cb611441ce8af70fae0a040408cee81af032453840cf800e000406780c9018629c44f08045141e28cc2f6866d069a01bc528865b112217d453640cf8192004453840c9800e00043dd40c3818628cc19f89448187001c4a2834313f1005e0038001002e28f2017c001000e28f401785ca813b06ec1b24093984617d4610408785be0c9a02ec0d703b9012608f89fa806f08ec10382cc801f004c00780348063004c007402f802e0da40694017803e286400b827514e2253c1a68a790a520c740438a2b2252330a00bc00f06d2005a008c0110b92007c4508536802f182c01b401180621724648805d000e1a3c3228d6b0af201b400b83ad0022070c26c85c900621a3c321864500da01740038017192215e41d690b5073235ac0ff88a10bbe448c11980930266006c26f801f027a))) (q (ReplayFast.packedGroup 6 0x8c00f800902e205cc0c3817f0366197419a8039003a17b403880ea8013007c00780030046063c0008aa7000a004c004865d066a0064012813b026e0d4468f8f710fea056c02286a4804b139c012810908aa020c05f402589ce00ba004c9fb02a6002427388468033005c0008013034a007c01180050cba006409d8137027e17b41a889a6803306d432e8475001e000c0c78aa709ce009400c80be804b003c00180d1028a053a00fc00f0006005c0028125144605f422a8093022500760078003033a00fc082801f0bd6061c00e8108803f003c001816502da007627380a8802f005c6c5800e802f00740098017003e036200ec0c9017e004c06c8001000a015432e800f00062a9c2fa875d031e008a00bc00500aa00140c9800f003a004c07780171df200946808740803b004c0778005005a197407f807f003900b605d86a50fea003c001814b01ca1c2405f401d801e000c0b8811313f5001600b800f1cb60014009801d017600ca00fc3430059005e00f8005001e000c2e585a1002d00ce007800301b2036c07280f5029606a432e85ef06a900c61d98840803f004c018801f0356003c00181bb0176008c05f818f01b2036c32e80e68063003c00185cb0062005c2b282890af900c600780030026430c1198017835607342e5800f0006076c071860920cd004e019800f801e078c021810300260d0c00b81608027013c0a580230cba00c435287f50d1a1b6c3f18529017e004c2fa8031021618f42f186a28087010c027c1d9001d010e19a865d0062010c00086a50fea004c09b866d06a2163c05f4043802e058432e8031066a1f8c3c880cd0f9a008a00bc1cb001d004e00b800f00aa001401880cd0086004c081801d02c203ec11f80228087015400f80e5002e03640078055000a036c1a0809f0062052c7a78d9c802f001c007c00f00e6035c0278161019a005c05f865b0bea013c0d180670fea341402180310d3a1bf41a588910c76104c0af8022802f02fc2fa800f009e033432d80bf002e068403387bd0062004c35386e70336187430d83dd07ce2264072404f800203bc0cb800f009e0b0c035865d006201440b781510cda22442fa80be80a3013c18080ce809f013c0778102809f035c06c830f06c2065c007803106fe066c14d8dd90d89003e01880c101ae033400780db067a013c05586fd00a2040c00980a080a3240c05f404f8376035c00780db067a033432d80c100620454352879f009e040c0098d9102363d3c68b814a809f043c0114035810e499a018c04f00a200c41618034809f008c027801300b204a42f480be80b3014402c801f02c200040a5831d019d00c602880d9006202fc2f480da80b3007402d404f817e17a4027805100b2018c01a80da80c70004018811f028e03ac09f84b9027901660038059017e17a40288005009e04fc075814701b200740ab84cb0002034202cc051009e02fc2f4801d00b200140a380eb027e06bc0ab80230a56001c06c80d503a21c2c2e7836e80b3013c05f85e9002e03ac09f81af027a14ac03b81e0809f013c00f807280a3013c02a404b9132029402540458c1a01c401f81d30089013e2f280be80970ecc2de83ee80870004091403f827617ac0b1402d83ba0582013c003145d005e03a81c101b1004e0778017003e004c00182c301f6000c0668023029613b40b340198bd201b200bc0550002004c7b480bf0bea179400b866d019d005e00982c3017619743ae81d900c2052a009c0d9000e036400980170342066c14d81ab056202fc0c981990c0237b43f1909d0d7a1e9200bc0d90d2e0ac4710818b06bd004e34b818b01b20ac400987951b4e159c38e83788027005c06c400993f61154088400389ee000c40188ab0012118c0ce801309f20c2c01183ab074600642bd8027017e1024078906900d20fec0c640198032000c18583ab004613e4874801309ee200c4558009033a118c016820704f604e409a81770a76093c7c590730a1641a2016c019005a000c18583ab21d2004c27b8803115600240ce84630d823b9401f80070256084c012817b02c206047c5403f83360a6c80e40198006392c34f830b001213dc23c8019008600fc0e681ab0cf6225c2128d40807f0064001830b0aea0e8c1d58e4b0d3e13e400484f7000211e40e681ab0cf600fa021c01900060c2c1d184f90012200c27b847901be073409a81ab0cf643ac26b402d8006392c18583a307561a7c27b84f90026200c4558009033a118c23c8f0f1e1a00641ea8f07004e00b413d402789f2004c2bd80f117cd004e0018e4b0006004c2bb830a802713dc0048027002624f2013c4f7000622ac07a40138ae2012c2dc804309ee000c0118009100600040098189021204ec2e5831d0cf601940924013873213dc0018013100622ac004819d0bd6009c4fd865d068604cc25b828104d5009e27b80030026008c28f8803115600240ce8463004e0364135865d068602b2013c0bb0112009a025c4f70006008c28f85b9100622ac004819d02ba056449e8399020e02fa021c4f7001224f4001851f11560382013c1c7014d004e0a482b28013000c004801309ee007445580270aee0e6440188c5009d009e001830a8013000c18584f90756000c40180270cf643ac001880315e20a14004869f08f2439c455800109ae134c016807d015e) (q (ReplayFast.packedGroup 6 0x342fe801b03ce014a00ac0070056008434b800709ce138c017800d043e0052009c01913e60c04504400d801a007a008c0010022274c18089d48013004c004402580aa11540174021804a0082005c00b014500be00580b8800b2a8c002402d80163292015c3c1000900a62838004804f1a540024021801628c200fc00b145d00660058a2c802f002c1b0401180162762001c00b000a001c001873d004e02e2001c017000e0064006800100420044180800b000a001c00b8019001a009c05c8f2b0a4a2a8c33a85b90002284c00180c71429000e0058005002e001c00c800d003e00040108505001e009c05c8143000601043928025154619d450983b31e9203147458a87127200a407e802b20260db40df8081033e060c3fa402b800a002c00b800700320034000802701723cac419879a8053002c00080971ea6415c7ee83b305c2284a013c0050016001c00b8019001a000c0128001004214142a084e70a560254836836d203206c402e40258002032a00fc0050a0a003c0018001003e128a010c0050a0a003c00181170bb6007e23e80c50d75004600889368033001489b800b000a005c00c800706020d344fb84e3012a02e42838aa30cea27f41e180248033001c00089ed000a007c27184ab0032005c00080210a0e35641e18a13004b0ecc82b40218676121400080990bca285200fc019001600140008007141a061445080b909da001400085c500c213a4509401980620012006c0010019005e0058005003e005c2828a2f09fe28c423784df003a0084012800b000200645d140258016000400c8271173d0086002800b002e001c28380b8802f002c00b8001140e025c7ee82e105ba3d4c81f81b706c9005e002800b000e005c33a8aa30172139c27680271461005e002800b000e005c0018185145e13b405c40178016001c51884e709c628bc00b802501720014005800f00023cac1908f47140e1ce40108f48804b002c0028a3109c628bc00784e700020f5c1d984b318ae2a8c7a386471a4e128c0a68e428043002c00082df013a40c200cc02d0a563b4200ac0050016141400785fd0d0604c400a8036802f003c0018289071d004600180110032005c4fb80050006140428e845b1e8e3c2406280b108ba08cc01486a0802f005c00589f0802f005c0108054804714b40114021867e006400880c3000a19ac0108699074a2e1c020802308962bd2010c02b0cd6009401089fe805702dc0024021800a179473e80f70eb9006600189f7003227ec00881c90f3a42741368297120e001200cc005224627ec00b81c90f3a4274615826c802f000c4fb4011800a004400c89fb0006005c02489f7052e044a00cc0170031006e28b80c48033002c0028d350006145c062803b0d41005e00b80050022237200bc005002219d42e286930006141400589fb08c601244fb84e71c461fc44b7817501d227fa006c02b1415002e00281cb0016006c26f8017226e075c00c8a5f1286293c080800c8033001400b801f0036137c010801914aa01340184019800a008400f81cb0016006c26f802f0e1634440088019129209c402a402f800a008400d84df005e00c60088054805f1e043cf8202805b1e2c84e852b0069008600280210ce6005c0eb801f0036137c539802d14a60ecc237848b0efe42743c584bd00220b7c67f8054804300140eb8121000a00bc00f81cb0016006c26f80170002282c5098939004214ac1d98da11a2100be002913701f100b60ec81cb0016005c4c6401983b2002c00b805508aa2632005c005000e075c4fd800b13e6113c00c801713ea00b44fb801b09be00446ac8055009627f200cc00b000e005c676400b8396007c002802d0036137c003802f0062002c4fd8023006600645304033800a115400d84df000e020c4ff4031800a00bc016801b09be001c008800b16ca2dec4fd866f0a56008c45d8030805f001c00b89f5000a004432d802d000e01544fe89f713a616242f6874d025d00b689b8004804b07344fe4017824e0012003c001000a44dc003400d82ce008a003c007001a06b400b401f9ab2001200bc00d02821ce466b400d825a005c006801f21ba009479f4017801a007c0168017005a003420187a911da00960128022805b0014006806f005a437447684b1149e13b452f402d941a28442708a0a802f284436e8a0c800f001c017400d803e00140038001005a06142838aa30e7a192433a801701160d84008857702f2017c1688079001a39ec1f1902e805f005c1b0402d85b60012012c52d0a52297a00fc01701e5006622a830c802f44c41588001000e00f2009c5c50009003e0028695000a0044002801300361a0c28f851d002e003c2bb82ea802f194423e847b092a037c2bf4013800a16e428b8003003614dc00b8a35000a006c0018a310046145c28e852709ce0044002801b08c6004c8364017800a000c01185170a6e01bc28f801b1662147400c801d08c60a6c00b844f0a5241b480d84e7008d007600880048033001428b806f003602e200bc005003634ec69e800500360a6c08c8455016640642738ad08027113c22a8c30801f180c8a7874f094a00143488675000605343fe4009a1b60016004800501a5002600480bd001d002600780052252040c04d8023001e000c0728f7102c100160ec8013001e000c0028001002e) (ReplayFast.packedGroup 3 0x1d0002001c0128d6d000500060148013001200ac1e18001002a001c010800b0766005c01380050c8e006413c80110042006c271800d001e128c25081c51a4e432402b80231db6094c2bb8fa88037008c82e40198aa6004a00bc02100160ecc1e1802f09ce14ac86e905c802700240018007002600740124013800e00ac010800108ca000c0028647002e138c006801d1b8601542288012802f008c00583b3003a01542288d5700261fdc6e187131b5a003200ac001003a001c004800b0056008402a80150bee0f0c1d9860120c10056003802b0042002400a8017005a0f0c27384e3005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38785 : (runProg 6 (evenMask 217) (s38785,get4 s38785 0) p38785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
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
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h76 h80 h84 h87 h94 h100 h103 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38785 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4050 u20 20) u84 84),Z7682,(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R (R Z5085 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1893,Z5540,Z1893,Z1893⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6600,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z247,Z4262,Z247,Z247⟩,⟨Z1182,(R (R (R Z5187 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z5730 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z6858,Z3071,Z3071⟩⟩,⟨⟨Z459,Z4602,Z459,Z459⟩,⟨(R u28 Z1395 28),Z5296,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2280,Z5910,Z2280,Z2280⟩,⟨Z3445,Z7142,Z3445,Z3445⟩⟩,⟨⟨Z657,Z4956,Z657,Z657⟩,⟨(R u1 Z1678 1),Z5418,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6260,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3708,Z7383,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,Z7728,(R u65 Z28 65)⟩,⟨Z958,(R (R (R Z5107 u20 20) u84 84) u109 109),Z958,Z958⟩,⟨Z1954,(R Z5582 u117 117),Z1954,Z1954⟩,⟨Z2910,Z6672,Z2910,Z2910⟩⟩,⟨⟨Z297,Z4336,Z297,Z297⟩,⟨(R (R Z1233 u84 84) u87 87),Z5212,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2183 u122 122),(R Z5761 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6880,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z485,Z4665,Z485,Z485⟩,⟨(R Z1472 u61 61),Z5325,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2394 126),Z6008,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,Z7220,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R Z4983 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1744 114),(R Z5439 u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2647,Z6376,Z2647,Z2647⟩,⟨Z3760,Z7534,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4152 u20 20) u84 84),Z7792,(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),(R (R Z5139 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1992 7),Z5615,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6758,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4396,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1282,Z5237,Z1282,Z1282⟩,⟨Z2217,(R Z5793 u109 109),Z2217,Z2217⟩,⟨Z3324,Z6976,Z3324,Z3324⟩⟩,⟨⟨Z545,(R (R Z4911 u20 20) u84 84),Z545,Z545⟩,⟨(R u62 Z1518 62),Z5350,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨Z3583,Z7263,Z3583,Z3583⟩⟩,⟨⟨(R u80 Z788 80),(R Z5034 u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5470,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u36 Z2683 36),Z6448,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3830,Z7601,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4197,Z7829,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R (R Z5160 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2076,Z5644,Z2076,Z2076⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6823,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4524 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1349 28),(R Z5269 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2243,(R Z5830 u109 109),Z2243,Z2243⟩,⟨Z3378,Z7023,Z3378,Z3378⟩⟩,⟨⟨Z611,Z4932,Z611,Z611⟩,⟨(R (R Z1601 u87 87) u127 127),Z5383,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u57 Z2521 57),Z6184,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3627,Z7327,Z3627,Z3627⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1832 36),(R Z5499 u117 117),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2744 u61 61),Z6513,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3868,Z7627,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4064,Z7703,(R u1 Z16 1)⟩,⟨(R u114 Z899 114),(R (R Z5091 u20 20) u84 84),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5551 u109 109),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6620,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z267,Z4294,Z267,Z267⟩,⟨(R Z1204 u20 20),Z5195,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2157 u46 46),Z5736,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3092 u64 64),Z6863,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4614,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z5307 u117 117),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R Z2289 u100 100),Z5950,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3454,Z7158,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z679 80),(R Z4962 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1694 65),(R Z5423 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6272,Z2623,Z2623⟩,⟨Z3715,Z7387,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4125 u20 20) u84 84),Z7771,(R u65 Z32 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5112 u20 20) u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1965,(R Z5600 u109 109),Z1965,Z1965⟩,⟨(R (R Z2925 u118 118) u128 128),Z6684,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4344,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),Z5219,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u122 122),(R Z5766 u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 Z3231 63),Z6905,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4696 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1495 u94 94),Z5335,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2404 63),Z6024,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3527,Z7225,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z725 7),Z4988,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1757 114),Z5455,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2658,Z6400,Z2658,Z2658⟩,⟨Z3787,Z7549,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4162 u20 20) u84 84),Z7801,(R u65 Z65 65)⟩,⟨Z1078,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1078,Z1078⟩,⟨(R u7 Z1997 7),(R Z5621 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6767,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4428,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1302 28),(R Z5243 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2224,Z5799,Z2224,Z2224⟩,⟨Z3335,Z6988,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4916 u20 20) u84 84),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1554,Z5368,Z1554,Z1554⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6092,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3591,Z7273,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5047 u117 117),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u36 Z1820 36),Z5476,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u114 Z2703 114),Z6468,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3837,Z7606,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z141,Z4220,Z7835,Z141⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2080 u103 103),Z5710,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6833,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5274,Z1358,Z1358⟩,⟨Z2248,(R Z5843 u117 117),Z2248,Z2248⟩,⟨Z3386,Z7032,Z3386,Z3386⟩⟩,⟨⟨Z621,Z4937,Z621,Z621⟩,⟨Z1606,(R Z5390 u109 109),Z1606,Z1606⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6208,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3649,Z7337,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5070 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1836 36),Z5506,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u62 Z2781 62),Z6525,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3876,Z7639,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,Z7708,(R u65 Z20 65)⟩,⟨(R u114 Z910 114),(R (R Z5095 u20 20) u84 84),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1924,(R (R Z5562 u109 109) u117 117),Z1924,Z1924⟩,⟨Z2884,Z6640,Z2884,Z2884⟩⟩,⟨⟨Z287,Z4313,Z287,Z287⟩,⟨Z1222,Z5201,Z1222,Z1222⟩,⟨Z2163,(R Z5747 u117 117),Z2163,Z2163⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6867,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z473,(R Z4632 u109 109),Z473,Z473⟩,⟨Z1450,Z5314,Z1450,Z1450⟩,⟨(R (R Z2318 u46 46) u61 61),Z5968,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3491,Z7168,Z3491,Z3491⟩⟩,⟨⟨Z687,Z4969,Z687,Z687⟩,⟨(R u65 Z1701 65),Z5428,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6284,Z2632,Z2632⟩,⟨Z3733,Z7394,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4130 u20 20) u84 84),Z7777,(R u1 Z36 1)⟩,⟨Z1034,(R (R Z5118 u20 20) u84 84),Z1034,Z1034⟩,⟨(R Z1974 u118 118),Z5605,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6708,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),Z5226,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z5772,Z2196,Z2196⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6923,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R Z4716 u117 117),Z519,Z519⟩,⟨Z1499,Z5341,Z1499,Z1499⟩,⟨(R u63 Z2417 63),Z6048,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3545,Z7241,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5016,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u36 Z1771 36),(R Z5460 u117 117),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2662,Z6420,Z2662,Z2662⟩,⟨Z3801,Z7569,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7810,(R u65 Z69 65)⟩,⟨Z1086,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1086,Z1086⟩,⟨(R u36 Z2042 36),(R (R Z5628 u109 109) u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2961 121),Z6800,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4440 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5259,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2235,(R Z5812 u117 117),Z2235,Z2235⟩,⟨Z3352,Z7006,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z587 76),Z4921,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 Z1566 63),Z5373,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u80 Z2487 80),Z6120,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3606,Z7279,Z3606,Z3606⟩⟩,⟨⟨(R u80 Z799 80),Z5054,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u36 Z1824 36),(R Z5483 u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2723,Z6480,Z2723,Z2723⟩,⟨Z3858,Z7614,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4240 u117 117),Z7845,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5717 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6849,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4564,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R Z5285 u109 109),Z1384,Z1384⟩,⟨(R u36 Z2256 36),(R Z5848 u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3415,Z7067,Z3415,Z3415⟩⟩,⟨⟨Z628,Z4942,Z628,Z628⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5395 u109 109),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u114 Z2589 114),Z6224,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3663,Z7347,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5075 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1842 36),Z5514,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2825,Z6572,Z2825,Z2825⟩,⟨Z3880,Z7659,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4102,Z7723,(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R Z5100 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1945 u46 46),(R Z5577 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2899 u64 64),Z6656,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z293,Z4328,Z293,Z293⟩,⟨(R (R Z1229 u84 84) u87 87),Z5206,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2173,Z5754,Z2173,Z2173⟩,⟨(R u62 Z3188 62),Z6875,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4644 u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1464,(R Z5319 u109 109),Z1464,Z1464⟩,⟨(R u126 Z2388 126),Z5988,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z7183,Z3501,Z3501⟩⟩,⟨⟨Z696,Z4976,Z696,Z696⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨Z2638,Z6356,Z2638,Z2638⟩,⟨Z3739,Z7516,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4138 u20 20) u84 84),Z7782,(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z5610,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z6742,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4380,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u121 Z1276 121),(R Z5231 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z5783 u117 117),Z2210,Z2210⟩,⟨Z3320,Z6955,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4906 u20 20) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1510 62),Z5345,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2449 u103 103) u109 109),Z6060,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3551,Z7259,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z749 71),Z5027,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1782,(R Z5465 u109 109),Z1782,Z1782⟩,⟨Z2666,Z6432,Z2666,Z2666⟩,⟨Z3823,Z7582,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4182 u20 20) u84 84),Z7824,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1102,(R (R Z5154 u20 20) u84 84),Z1102,Z1102⟩,⟨Z2054,(R Z5634 u117 117),Z2054,Z2054⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6811,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4450,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u28 Z1343 28),(R Z5264 u117 117),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2239,(R Z5820 u109 109),Z2239,Z2239⟩,⟨Z3372,Z7016,Z3372,Z3372⟩⟩,⟨⟨Z602,Z4926,Z602,Z602⟩,⟨Z1582,(R Z5378 u117 117),Z1582,Z1582⟩,⟨(R u80 Z2498 80),Z6160,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3614,Z7314,Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5060 u20 20) u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u36 Z1828 36),Z5489,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2738,Z6497,Z2738,Z2738⟩,⟨Z3862,Z7621,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4254,Z7849,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R Z5725 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6854,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4590 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1390 u92 92),(R Z5290 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2272 76),Z5866,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3427,Z7122,Z3427,Z3427⟩⟩,⟨⟨(R Z649 u109 109),Z4949,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1663 1),Z5401,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6244,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3675,Z7366,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z5519,Z1876,Z1876⟩,⟨(R u63 Z2836 63),Z6584,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3884,Z7674,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4052 u20 20) u84 84),Z7683,(R u1 Z6 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z5086 u20 20) u84 84),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1894,Z5544,Z1894,Z1894⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6604,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z259,Z4278,Z259,Z259⟩,⟨Z1197,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1197,Z1197⟩,⟨(R Z2131 u109 109),Z5733,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u28 Z3080 28),Z6859,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z461 u12 12),Z4603,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1398 28),(R Z5303 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u76 Z2281 76),Z5918,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3446,Z7146,Z3446,Z3446⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4957,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1680,Z5420,Z1680,Z1680⟩,⟨Z2613,Z6264,Z2613,Z2613⟩,⟨Z3710,Z7384,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4121 u20 20) u84 84),Z7729,(R u65 Z29 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5108 u20 20) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1957,Z5584,Z1957,Z1957⟩,⟨Z2911,Z6673,Z2911,Z2911⟩⟩,⟨⟨Z298,(R Z4338 u109 109),Z298,Z298⟩,⟨Z1235,(R Z5214 u109 109),Z1235,Z1235⟩,⟨(R Z2185 u122 122),(R Z5763 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 Z3228 63),Z6881,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z486,Z4666,Z486,Z486⟩,⟨Z1484,Z5327,Z1484,Z1484⟩,⟨(R Z2396 u109 109),Z6012,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3521,Z7221,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),Z4984,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1746 114),Z5440,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2649,Z6377,Z2649,Z2649⟩,⟨Z3762,Z7540,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4154 u20 20) u84 84),Z7796,(R u65 Z62 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z5140 u20 20) u84 84) u109 109),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5617 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z6759,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4408 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z5239 u109 109),Z1288,Z1288⟩,⟨Z2220,(R Z5794 u109 109),Z2220,Z2220⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4912 u20 20) u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u62 Z1519 62),Z5363,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2459,Z6081,Z2459,Z2459⟩,⟨Z3585,Z7264,Z3585,Z3585⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5037,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5471,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u114 Z2693 114),Z6452,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3831,Z7602,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4200,Z7830,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5161 u20 20) u84 84) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5647 u117 117),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3020 57),Z6827,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4536,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1350 28),Z5270,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u36 Z2244 36),(R (R Z5832 u109 109) u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3382,Z7025,Z3382,Z3382⟩⟩,⟨⟨Z615,(R Z4933 u117 117),Z615,Z615⟩,⟨(R (R Z1603 u87 87) u127 127),Z5385,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2524 57),Z6188,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3644,Z7329,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5066 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1833 36),Z5500,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2745 u61 61),Z6516,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3873,Z7628,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4068,Z7705,(R u1 Z17 1)⟩,⟨Z907,(R (R Z5092 u20 20) u84 84),Z907,Z907⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5557,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6628,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z268,(R Z4300 u117 117),Z268,Z268⟩,⟨(R Z1205 u20 20),Z5197,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2159 u46 46),(R Z5743 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3105,Z6864,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z469 76),Z4616,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),(R Z5308 u117 117),(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨Z2310,Z5956,Z2310,Z2310⟩,⟨Z3456,Z7159,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z680 80),Z4963,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1695 65),Z5424,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,Z6276,Z2626,Z2626⟩,⟨Z3716,Z7390,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4126 u20 20) u84 84),Z7772,(R u65 Z33 65)⟩,⟨(R Z969 u87 87),(R (R Z5113 u20 20) u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1968,Z5601,Z1968,Z1968⟩,⟨(R (R Z2926 u118 118) u128 128),Z6688,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1253 57),Z5220,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,Z5769,Z2189,Z2189⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6911,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4700,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1496 u94 94),(R Z5336 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2407 63),Z6028,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3528,Z7229,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4989,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u114 Z1758 114),(R Z5456 u109 109),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2659,Z6404,Z2659,Z2659⟩,⟨Z3789,Z7553,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4164 u20 20) u84 84),Z7802,(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5145 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2030,Z5623,Z2030,Z2030⟩,⟨(R u121 Z2958 121),Z6773,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4432,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1313,Z5244,Z1313,Z1313⟩,⟨Z2226,Z5800,Z2226,Z2226⟩,⟨Z3337,Z7001,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u63 Z1557 63),(R Z5369 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6096,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3594,Z7274,Z3594,Z3594⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5048,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u36 Z1821 36),Z5478,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6469,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3839,Z7608,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4224 u109 109),Z7838,(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5167 u20 20) u84 84) u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5712,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6834,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4554,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z5275,Z1378,Z1378⟩,⟨(R u36 Z2250 36),Z5844,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3388,Z7036,Z3388,Z3388⟩⟩,⟨⟨Z623,Z4938,Z623,Z623⟩,⟨Z1608,(R Z5392 u109 109),Z1608,Z1608⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6212,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3651,Z7339,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5071 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1837 36),Z5511,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u62 Z2786 62),Z6528,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3877,Z7654,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4086,Z7713,(R u65 Z21 65)⟩,⟨(R Z911 u84 84),(R (R Z5097 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1925,(R Z5563 u109 109),Z1925,Z1925⟩,⟨Z2885,Z6644,Z2885,Z2885⟩⟩,⟨⟨Z289,Z4316,Z289,Z289⟩,⟨Z1223,Z5203,Z1223,Z1223⟩,⟨Z2164,(R Z5748 u117 117),Z2164,Z2164⟩,⟨(R (R Z3121 u92 92) u122 122),Z6868,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z476,(R (R Z4636 u109 109) u117 117),Z476,Z476⟩,⟨Z1455,Z5316,Z1455,Z1455⟩,⟨(R (R Z2319 u46 46) u61 61),Z5976,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3495,Z7176,Z3495,Z3495⟩⟩,⟨⟨(R u80 Z689 80),Z4972,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1703 65),Z5429,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6288,Z2634,Z2634⟩,⟨Z3735,Z7495,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4132 u20 20) u84 84),Z7778,(R u1 Z37 1)⟩,⟨Z1044,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1044,Z1044⟩,⟨(R Z1975 u118 118),Z5606,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2935 57),Z6712,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4364,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R Z5227 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z5779 u117 117),Z2198,Z2198⟩,⟨Z3317,Z6926,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z522 76),Z4724,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1504 62),Z5342,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2420 63),Z6052,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3546,Z7242,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),(R Z5021 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1773 36),Z5461,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2663,Z6424,Z2663,Z2663⟩,⟨Z3803,Z7572,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7813,(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5150 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2044,(R Z5629 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z6801,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4441,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5260 u109 109),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2236,Z5814,Z2236,Z2236⟩,⟨Z3353,Z7007,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4922,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u63 Z1569 63),(R Z5374 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u80 Z2489 80),Z6124,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3608,Z7283,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5057 u20 20) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1825 36),(R (R Z5484 u109 109) u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2729,Z6484,Z2729,Z2729⟩,⟨Z3859,Z7615,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4244,Z7846,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z5718,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3034 57),Z6850,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4570,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R Z5287 u109 109),Z1386,Z1386⟩,⟨(R u36 Z2259 36),Z5850,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3422,Z7089,Z3422,Z3422⟩⟩,⟨⟨Z631,Z4945,Z631,Z631⟩,⟨(R u80 Z1640 80),Z5398,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u114 Z2590 114),Z6228,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3666,Z7362,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5077 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5516,Z1871,Z1871⟩,⟨Z2826,Z6576,Z2826,Z2826⟩,⟨Z3881,Z7661,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u117 117),Z7724,(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R (R Z5102 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1949 u46 46),Z5578,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2900 u64 64),Z6660,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z294,Z4330,Z294,Z294⟩,⟨(R (R Z1230 u84 84) u87 87),Z5208,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2175,Z5756,Z2175,Z2175⟩,⟨(R u62 Z3192 62),Z6876,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4654,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1469 u61 61),Z5320,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2390 126),Z5996,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z7185,Z3503,Z3503⟩⟩,⟨⟨(R Z703 u94 94),Z4977,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1717,(R Z5435 u109 109),Z1717,Z1717⟩,⟨Z2643,Z6360,Z2643,Z2643⟩,⟨Z3756,Z7518,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4140 u20 20) u84 84),Z7783,(R u1 Z41 1)⟩,⟨Z1054,(R (R Z5124 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z5612,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6751,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4386,Z334,Z334⟩,⟨(R u121 Z1277 121),Z5232,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R Z5784 u117 117),Z2212,Z2212⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4907 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1513 62),Z5347,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6068,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3566,Z7260,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z751 71),(R Z5029 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,Z5466,Z1791,Z1791⟩,⟨Z2671,Z6436,Z2671,Z2671⟩,⟨Z3826,Z7598,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4184 u20 20) u84 84),Z7825,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5155 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2070,Z5635,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6812,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4453 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1344 28),Z5265,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2240,(R Z5821 u109 109),Z2240,Z2240⟩,⟨Z3373,Z7019,Z3373,Z3373⟩⟩,⟨⟨Z603,Z4927,Z603,Z603⟩,⟨Z1585,Z5379,Z1585,Z1585⟩,⟨(R Z2501 u128 128),Z6168,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3615,Z7320,Z3615,Z3615⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5062 u20 20) u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1829 36),(R Z5490 u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2740 u61 61),Z6500,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3863,Z7622,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4256,Z7851,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z5727 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z6855,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,(R Z4592 u109 109),Z436,Z436⟩,⟨(R Z1391 u92 92),Z5293,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2274,(R Z5869 u117 117),Z2274,Z2274⟩,⟨Z3428,Z7137,Z3428,Z3428⟩⟩,⟨⟨(R Z650 u109 109),Z4950,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1666 1),Z5409,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6245,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3677,Z7367,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5081 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5534 u109 109),Z1879,Z1879⟩,⟨(R u63 Z2839 63),Z6588,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3885,Z7675,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4056,Z7699,(R u1 Z11 1)⟩,⟨Z895,(R (R Z5088 u20 20) u84 84),Z895,Z895⟩,⟨Z1895,Z5546,Z1895,Z1895⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6612,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z261,(R Z4282 u109 109),Z261,Z261⟩,⟨Z1202,(R (R Z5190 u20 20) u84 84),Z1202,Z1202⟩,⟨Z2136,(R Z5734 u117 117),Z2136,Z2136⟩,⟨(R u28 Z3081 28),Z6861,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z462 u12 12),Z4604,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1401 28),Z5304,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u76 Z2284 76),Z5922,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3447,Z7152,Z3447,Z3447⟩⟩,⟨⟨(R Z677 u46 46),Z4959,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1689 65),Z5421,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z6268,Z2619,Z2619⟩,⟨Z3712,Z7385,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4122 u20 20) u84 84),Z7769,(R u65 Z30 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5110 u20 20) u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1961,Z5598,Z1961,Z1961⟩,⟨Z2914,Z6676,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z304 7),(R Z4340 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),Z5215,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2186 u122 122),(R (R Z5764 u109 109) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 Z3229 63),Z6895,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z491,Z4667,Z491,Z491⟩,⟨Z1485,Z5329,Z1485,Z1485⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨Z3522,Z7223,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),Z4986,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1755 114),Z5441,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2655,Z6380,Z2655,Z2655⟩,⟨Z3763,Z7547,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4156 u20 20) u84 84),Z7798,(R u65 Z63 65)⟩,⟨Z1076,(R (R Z5141 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5618,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6760,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4414,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1291 28),Z5240,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2222,Z5797,Z2222,Z2222⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1520 62),(R Z5365 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6084,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3586,Z7266,Z3586,Z3586⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5039,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1817 u103 103),(R Z5473 u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u114 Z2694 114),Z6460,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3833,Z7603,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4204,Z7831,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5162 u20 20) u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5648 u117 117),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 Z3021 57),Z6831,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4540 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1351 28),Z5272,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2245,(R (R Z5833 u109 109) u117 117),Z2245,Z2245⟩,⟨Z3384,Z7029,Z3384,Z3384⟩⟩,⟨⟨Z618,Z4934,Z618,Z618⟩,⟨(R (R Z1604 u87 87) u127 127),Z5387,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2525 57),Z6192,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3645,Z7330,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5068 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1834 36),(R Z5503 u117 117),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u62 Z2774 62),Z6520,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3874,Z7630,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4070,Z7706,(R u1 Z18 1)⟩,⟨(R u114 Z908 114),(R (R Z5093 u20 20) u84 84),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5559 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2878,Z6632,Z2878,Z2878⟩⟩,⟨⟨Z269,Z4306,Z269,Z269⟩,⟨Z1206,Z5198,Z1206,Z1206⟩,⟨(R Z2161 u46 46),Z5744,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6865,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4624 u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),Z5310,(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨Z2313,Z5960,Z2313,Z2313⟩,⟨Z3458,Z7163,Z3458,Z3458⟩⟩,⟨⟨Z683,Z4964,Z683,Z683⟩,⟨(R u65 Z1698 65),Z5426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z6280,Z2629,Z2629⟩,⟨Z3719,Z7392,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4127 u20 20) u84 84),Z7774,(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5116 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z1971 u118 118),Z5603,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6700,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4356 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),Z5222,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2193,(R Z5770 u117 117),Z2193,Z2193⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6914,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4702,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1497 u94 94),Z5337,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2413 63),Z6036,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3531,Z7232,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5007,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1760 u100 100),Z5457,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2660,Z6408,Z2660,Z2660⟩,⟨Z3791,Z7557,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4170 u20 20) u84 84),Z7804,(R u65 Z67 65)⟩,⟨Z1080,(R (R Z5146 u20 20) u84 84),Z1080,Z1080⟩,⟨Z2033,(R Z5625 u109 109),Z2033,Z2033⟩,⟨(R u121 Z2959 121),Z6778,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4434,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,Z5245,Z1322,Z1322⟩,⟨Z2230,Z5808,Z2230,Z2230⟩,⟨Z3341,Z7003,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4918 u20 20) u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u63 Z1560 63),Z5370,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u80 Z2484 80),Z6100,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3595,Z7275,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5049,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u36 Z1822 36),Z5479,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2720,Z6472,Z2720,Z2720⟩,⟨Z3840,Z7612,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4228,Z7843,(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z5713 u117 117),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6837,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4556,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R Z5277 u109 109),Z1379,Z1379⟩,⟨(R u36 Z2253 36),Z5845,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3412,Z7047,Z3412,Z3412⟩⟩,⟨⟨Z624,Z4939,Z624,Z624⟩,⟨(R u28 Z1611 28),(R (R Z5393 u109 109) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2547 121),Z6216,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3653,Z7340,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5073 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1838 36),Z5512,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u62 Z2787 62),Z6529,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3878,Z7656,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,Z7714,(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z5098 u20 20) u84 84) u117 117),Z917,Z917⟩,⟨Z1927,(R Z5564 u109 109),Z1927,Z1927⟩,⟨Z2888,Z6648,Z2888,Z2888⟩⟩,⟨⟨Z290,Z4318,Z290,Z290⟩,⟨Z1224,(R Z5204 u117 117),Z1224,Z1224⟩,⟨Z2167,Z5750,Z2167,Z2167⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6869,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4640 u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1459,Z5317,Z1459,Z1459⟩,⟨(R (R Z2320 u46 46) u61 61),Z5980,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z691 80),Z4974,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1704 65),Z5432,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z6292,Z2635,Z2635⟩,⟨Z3737,Z7506,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4134 u20 20) u84 84),Z7780,(R u1 Z38 1)⟩,⟨Z1046,(R (R Z5120 u20 20) u84 84),Z1046,Z1046⟩,⟨(R Z1976 u118 118),Z5608,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2936 57),Z6725,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4369,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1271 121),Z5228,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,Z5780,Z2204,Z2204⟩,⟨Z3318,Z6931,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4904 u20 20) u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1507 62),Z5343,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2434,Z6056,Z2434,Z2434⟩,⟨Z3547,Z7245,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),Z5022,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1776,Z5462,Z1776,Z1776⟩,⟨Z2664,Z6425,Z2664,Z2664⟩,⟨Z3805,Z7573,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4178 u20 20) u84 84),Z7814,(R u65 Z71 65)⟩,⟨Z1089,(R (R Z5152 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u36 Z2047 36),(R Z5630 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2963 121),Z6802,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4443,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5261,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2237,(R Z5818 u109 109),Z2237,Z2237⟩,⟨Z3355,Z7010,Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4923,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1574,Z5375,Z1574,Z1574⟩,⟨(R u80 Z2493 80),Z6128,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3610,Z7287,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5058 u20 20) u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u36 Z1826 36),(R Z5485 u109 109),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2731,Z6488,Z2731,Z2731⟩,⟨Z3860,Z7618,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4246,Z7847,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5720,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6851,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1388 u92 92),(R (R Z5288 u109 109) u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2269,(R Z5863 u117 117),Z2269,Z2269⟩,⟨Z3424,Z7101,Z3424,Z3424⟩⟩,⟨⟨Z646,Z4947,Z646,Z646⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5399 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2596 114),Z6232,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3668,Z7364,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5078 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,(R Z5517 u117 117),Z1873,Z1873⟩,⟨(R u63 Z2827 63),Z6577,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3882,Z7667,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4112,Z7725,(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R (R Z5105 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1950 u46 46),Z5579,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2902 u64 64),Z6664,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z295,Z4332,Z295,Z295⟩,⟨(R (R Z1231 u84 84) u87 87),Z5209,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2177,(R Z5757 u117 117),Z2177,Z2177⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6878,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z482 76),Z4656,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1470 u61 61),Z5322,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2391 126),Z6000,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z7209,Z3505,Z3505⟩⟩,⟨⟨Z705,Z4980,Z705,Z705⟩,⟨(R u36 Z1723 36),Z5436,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2645,Z6368,Z2645,Z2645⟩,⟨Z3758,Z7531,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4146 u20 20) u84 84),Z7785,(R u1 Z42 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5125 u20 20) u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5613 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6752,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4390 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),Z5233,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,(R Z5791 u109 109),Z2213,Z2213⟩,⟨Z3322,Z6968,Z3322,Z3322⟩⟩,⟨⟨Z535,(R (R Z4908 u20 20) u84 84),Z535,Z535⟩,⟨(R u62 Z1515 62),(R Z5348 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6076,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3570,Z7261,Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5031 u109 109),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1805,Z5468,Z1805,Z1805⟩,⟨(R u36 Z2672 36),Z6440,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3827,Z7599,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4192,Z7827,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1105,Z1105⟩,⟨Z2071,Z5636,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6813,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z387,(R Z4456 u117 117),Z387,Z387⟩,⟨(R u28 Z1346 28),Z5266,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2241,(R (R Z5828 u109 109) u117 117),Z2241,Z2241⟩,⟨Z3375,Z7020,Z3375,Z3375⟩⟩,⟨⟨Z606,Z4928,Z606,Z606⟩,⟨Z1591,Z5380,Z1591,Z1591⟩,⟨Z2507,Z6172,Z2507,Z2507⟩,⟨Z3619,Z7323,Z3619,Z3619⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z5063 u20 20) u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1830 36),Z5491,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2741 u61 61),Z6508,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3864,Z7623,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4258,Z7852,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5184 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z5728 u109 109) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6856,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4594,Z440,Z440⟩,⟨(R Z1392 u92 92),(R Z5294 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2275 76),Z5878,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3441,Z7139,Z3441,Z3441⟩⟩,⟨⟨(R Z651 u109 109),Z4952,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1672 1),(R Z5413 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6248,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3689,Z7371,Z3689,Z3689⟩⟩,⟨⟨Z859,(R (R Z5083 u20 20) u84 84),Z859,Z859⟩,⟨Z1885,Z5537,Z1885,Z1885⟩,⟨(R u63 Z2842 63),Z6592,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3911,Z7680,Z3911,Z3911⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4058,Z7701,(R u1 Z15 1)⟩,⟨(R u114 Z897 114),(R (R Z5089 u20 20) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1897,Z5549,Z1897,Z1897⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6616,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z264,Z4288,Z264,Z264⟩,⟨(R Z1203 u20 20),Z5194,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2151,Z5735,Z2151,Z2151⟩,⟨(R u28 Z3091 28),Z6862,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4608 u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1407 28),Z5305,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u76 Z2287 76),Z5942,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3452,Z7153,Z3452,Z3452⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4961,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u65 Z1692 65),Z5422,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6269,Z2620,Z2620⟩,⟨Z3713,Z7386,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4124 u20 20) u84 84),Z7770,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1963,Z5599,Z1963,Z1963⟩,⟨Z2923,Z6680,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z305 7),Z4342,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),(R Z5218 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u122 122),(R Z5765 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3230 63),Z6901,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z493,Z4668,Z493,Z493⟩,⟨Z1487,Z5333,Z1487,Z1487⟩,⟨Z2402,Z6020,Z2402,Z2402⟩,⟨Z3524,Z7224,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R Z4987 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z5454,Z1756,Z1756⟩,⟨Z2656,Z6392,Z2656,Z2656⟩,⟨Z3786,Z7548,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7799,(R u65 Z64 65)⟩,⟨Z1077,(R (R Z5143 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5620,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6761,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4416,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1300 28),Z5242,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2223,(R Z5798 u117 117),Z2223,Z2223⟩,⟨Z3333,Z6987,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4914 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1553,Z5366,Z1553,Z1553⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6088,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3589,Z7272,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z794 80),Z5040,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u36 Z1819 36),Z5474,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2697,Z6464,Z2697,Z2697⟩,⟨Z3835,Z7604,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4212,Z7832,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5163 u20 20) u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2079 u100 100) u103 103),Z5650,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3022 57),Z6832,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4544,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1352,(R Z5273 u117 117),Z1352,Z1352⟩,⟨(R u36 Z2247 36),(R Z5835 u109 109),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3385,Z7031,Z3385,Z3385⟩⟩,⟨⟨Z620,Z4935,Z620,Z620⟩,⟨(R (R Z1605 u87 87) u127 127),Z5388,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6200,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3647,Z7334,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1835 36),(R Z5504 u117 117),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u62 Z2780 62),Z6524,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3875,Z7637,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4072,Z7707,(R u65 Z19 65)⟩,⟨(R u114 Z909 114),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5561 u109 109),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z2882,Z6636,Z2882,Z2882⟩⟩,⟨⟨Z270,Z4308,Z270,Z270⟩,⟨(R Z1207 u20 20),(R Z5200 u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2162 u46 46),Z5745,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6866,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z472,(R Z4630 u109 109),Z472,Z472⟩,⟨Z1447,Z5313,Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),Z5964,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3489,Z7165,Z3489,Z3489⟩⟩,⟨⟨Z685,Z4966,Z685,Z685⟩,⟨(R u65 Z1700 65),(R Z5427 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2631,Z6281,Z2631,Z2631⟩,⟨Z3722,Z7393,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4128 u20 20) u84 84),Z7775,Z35⟩,⟨Z1032,(R (R Z5117 u20 20) u84 84),Z1032,Z1032⟩,⟨(R Z1973 u118 118),(R Z5604 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2929 u128 128),Z6704,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4360,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),Z5224,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z5771,Z2194,Z2194⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6920,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4712 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1498 u94 94),Z5338,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2415 63),Z6040,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3534,Z7233,Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5010,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨Z2661,Z6416,Z2661,Z2661⟩,⟨Z3792,Z7561,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4172 u20 20) u84 84),Z7808,(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5148 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u36 Z2041 36),(R Z5627 u109 109),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2960 121),Z6799,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4438 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5258,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2233,Z5809,Z2233,Z2233⟩,⟨Z3351,Z7004,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4919 u20 20) u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1565,Z5371,Z1565,Z1565⟩,⟨Z2485,Z6104,Z2485,Z2485⟩,⟨Z3596,Z7278,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z798 80),(R Z5052 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u36 Z1823 36),(R Z5481 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2722,Z6476,Z2722,Z2722⟩,⟨Z3854,Z7613,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z194,Z4236,Z7844,Z194⟩,⟨(R u7 Z1135 7),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6848,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4562,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,Z5283,Z1381,Z1381⟩,⟨Z2254,(R Z5847 u117 117),Z2254,Z2254⟩,⟨Z3413,Z7062,Z3413,Z3413⟩⟩,⟨⟨Z625,Z4941,Z625,Z625⟩,⟨(R u28 Z1617 28),(R Z5394 u109 109),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u121 Z2548 121),Z6220,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,Z7342,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5074 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1839 36),(R Z5513 u109 109),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u62 Z2792 62),Z6532,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3879,Z7658,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,Z7715,(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R (R Z5099 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,Z5570,Z1928,Z1928⟩,⟨Z2897,Z6652,Z2897,Z2897⟩⟩,⟨⟨Z291,Z4320,Z291,Z291⟩,⟨Z1228,Z5205,Z1228,Z1228⟩,⟨Z2171,(R Z5753 u109 109),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6874,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4642 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,Z5318,Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z5984,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z7182,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z693 80),(R Z4975 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1706,Z5433,Z1706,Z1706⟩,⟨Z2637,Z6352,Z2637,Z2637⟩,⟨Z3738,Z7508,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4136 u20 20) u84 84),Z7781,(R u1 Z39 1)⟩,⟨Z1047,(R (R Z5122 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R Z5609 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6729,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4372,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z5230,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z5781,Z2207,Z2207⟩,⟨Z3319,Z6947,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4905 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1509 62),(R Z5344 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6057,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3550,Z7258,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),Z5024,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1777,Z5464,Z1777,Z1777⟩,⟨Z2665,Z6428,Z2665,Z2665⟩,⟨Z3806,Z7576,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4180 u20 20) u84 84),Z7823,Z87⟩,⟨Z1098,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1098,Z1098⟩,⟨(R u36 Z2049 36),Z5633,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6809,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4444,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1341,Z5263,Z1341,Z1341⟩,⟨Z2238,(R (R Z5819 u109 109) u117 117),Z2238,Z2238⟩,⟨Z3357,Z7012,Z3357,Z3357⟩⟩,⟨⟨Z599,Z4924,Z599,Z599⟩,⟨Z1580,Z5377,Z1580,Z1580⟩,⟨(R u80 Z2495 80),Z6136,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3613,Z7288,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5059 u20 20) u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u36 Z1827 36),(R Z5486 u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2735,Z6492,Z2735,Z2735⟩,⟨Z3861,Z7619,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,Z7848,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5175 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z5723,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3047 121),Z6852,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1389 u92 92),(R Z5289 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2271,(R Z5864 u117 117),Z2271,Z2271⟩,⟨Z3425,Z7112,Z3425,Z3425⟩⟩,⟨⟨(R Z647 u109 109),(R Z4948 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1659,Z5400,Z1659,Z1659⟩,⟨(R u114 Z2602 114),Z6240,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3672,Z7365,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5079 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,Z5518,Z1874,Z1874⟩,⟨(R u63 Z2830 63),Z6580,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3883,Z7673,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,Z7727,(R u65 Z27 65)⟩,⟨Z943,(R (R Z5106 u20 20) u84 84),Z943,Z943⟩,⟨Z1951,(R Z5581 u117 117),Z1951,Z1951⟩,⟨(R Z2904 u64 64),Z6668,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z296,Z4334,Z296,Z296⟩,⟨(R Z1232 u87 87),Z5211,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2180,Z5759,Z2180,Z2180⟩,⟨(R u126 Z3198 126),Z6879,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z483,(R Z4660 u117 117),Z483,Z483⟩,⟨(R Z1471 u61 61),Z5324,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2393 126),Z6004,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,Z7218,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),Z4981,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z5438,Z1743,Z1743⟩,⟨Z2646,Z6372,Z2646,Z2646⟩,⟨Z3759,Z7533,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4150 u20 20) u84 84),Z7787,(R u1 Z43 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5138 u20 20) u84 84),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1990 7),Z5614,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6755,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4392 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5236,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2214,(R (R Z5792 u109 109) u117 117),Z2214,Z2214⟩,⟨Z3323,Z6973,Z3323,Z3323⟩⟩,⟨⟨Z538,(R (R Z4910 u20 20) u84 84),Z538,Z538⟩,⟨(R u62 Z1516 62),Z5349,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6077,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3581,Z7262,Z3581,Z3581⟩⟩,⟨⟨(R u80 Z787 80),(R Z5033 u109 109),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5469 u117 117),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u36 Z2674 36),Z6444,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3829,Z7600,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,Z7828,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5158 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2072,(R Z5643 u117 117),Z2072,Z2072⟩,⟨Z3018,Z6814,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1347 28),Z5268,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2242,(R Z5829 u109 109),Z2242,Z2242⟩,⟨Z3376,Z7022,Z3376,Z3376⟩⟩,⟨⟨Z609,Z4930,Z609,Z609⟩,⟨(R Z1600 u87 87),(R Z5382 u109 109),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u57 Z2518 57),Z6180,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z7326,Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z5064 u20 20) u84 84),Z811,Z811⟩,⟨(R u36 Z1831 36),Z5492,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2743 u61 61),Z6512,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3866,Z7624,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4260,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R Z5729 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z6857,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z450,Z4596,Z450,Z450⟩,⟨Z1393,Z5295,Z1393,Z1393⟩,⟨(R u76 Z2278 76),Z5898,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3443,Z7140,Z3443,Z3443⟩⟩,⟨⟨Z652,Z4953,Z652,Z652⟩,⟨(R u1 Z1677 1),Z5415,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6252,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3707,Z7377,Z3707,Z3707⟩⟩,⟨⟨Z864,(R (R (R Z5084 u20 20) u84 84) u117 117),Z864,Z864⟩,⟨Z1888,(R Z5538 u117 117),Z1888,Z1888⟩,⟨(R u63 Z2843 63),Z6596,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3914,Z7681,Z3914,Z3914⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38785 ok38785)
